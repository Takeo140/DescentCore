/-
# DescentOS — a blueprint, in code, for a Linux-like core, the second Linux in seed form

This file is the Lean blueprint of a **DescentOS operating-system core**:
the smallest kernel shape from which a Linux can grow. It is not Linux,
and it is not an implementation. It is the verified seed: processes,
a scheduler, permissions, files, system calls, and a boot that
terminates — stated once, with proofs, so that whoever builds on it
inherits the guarantees instead of rediscovering them.

What is proved here:

* **Fork gives a fresh pid.** A new process takes the kernel's next
  pid, the counter advances, and under the kernel invariant (every
  live pid is below the counter) the new pid collides with no live
  process.
* **The scheduler only runs runnable processes.** If scheduling
  returns a process, that process is in the process table and its
  state is runnable.
* **Permissions guard files.** A read succeeds only when the
  permission check passes: the owner reads by the owner bits, others
  by the other bits, and root reads regardless.
* **System calls dispatch by number.** Each syscall number names
  exactly one operation; unknown numbers are rejected, never guessed.
* **Boot terminates.** Boot is a descent: pending init tasks carry a
  natural-number energy, each step lowers it, and the machine reaches
  the ready state within that many steps.

The form is the point. Linux grew because its core was small, open,
and anyone could build on it. This file fixes that core shape in
proof-verified form, under Apache-2.0, for the same reason.

Core Lean only, no Mathlib, no `sorry`.

Author: Takeo Yamamoto
License: Apache-2.0
-/

namespace DescentOS

/-! ## Processes -/

/-- A process identifier. Pid 1 is init, as in Linux. -/
abbrev Pid := Nat

/-- A user identifier. Uid 0 is root. -/
abbrev Uid := Nat

/-- The state of a process. -/
inductive ProcState where
  | runnable
  | sleeping
  | zombie
  deriving DecidableEq

/-- A process: identity, owner, state, and scheduling priority
(lower number, higher priority, as in nice values). -/
structure Process where
  pid : Pid
  owner : Uid
  state : ProcState
  priority : Nat
  deriving DecidableEq

/-- The kernel state: the process table, the next pid to hand out,
and a clock tick counter. -/
structure Kernel where
  procs : List Process
  nextPid : Pid
  clock : Nat

/-- The kernel invariant: every live pid is below the counter, so the
counter always names a fresh pid. -/
def KernelInvariant (k : Kernel) : Prop :=
  ∀ p ∈ k.procs, p.pid < k.nextPid

/-- The boot kernel: init alone, pid 1, owned by root, runnable. -/
def bootKernel : Kernel where
  procs := [{ pid := 1, owner := 0, state := .runnable, priority := 0 }]
  nextPid := 2
  clock := 0

theorem bootKernel_invariant : KernelInvariant bootKernel := by
  intro p hp
  simp [bootKernel] at hp
  subst hp
  decide

/-! ## Fork: a fresh pid, every time -/

/-- Fork: create a child of the given owner and priority. The child
takes the next pid; the counter advances by one. -/
def fork (k : Kernel) (owner : Uid) (priority : Nat) : Kernel × Process :=
  let child : Process :=
    { pid := k.nextPid, owner := owner, state := .runnable, priority := priority }
  ({ k with procs := child :: k.procs, nextPid := k.nextPid + 1 }, child)

/-- The child's pid is the old counter value. -/
theorem fork_child_pid (k : Kernel) (owner : Uid) (priority : Nat) :
    (fork k owner priority).2.pid = k.nextPid :=
  rfl

/-- Fork advances the counter by exactly one. -/
theorem fork_nextPid (k : Kernel) (owner : Uid) (priority : Nat) :
    (fork k owner priority).1.nextPid = k.nextPid + 1 :=
  rfl

/-- Under the invariant, the child's pid collides with no live process. -/
theorem fork_fresh (k : Kernel) (hk : KernelInvariant k)
    (owner : Uid) (priority : Nat) :
    ∀ p ∈ k.procs, p.pid ≠ (fork k owner priority).2.pid := by
  intro p hp hEq
  have hlt := hk p hp
  rw [fork_child_pid] at hEq
  exact absurd hEq (Nat.ne_of_lt hlt)

/-- Fork preserves the invariant. -/
theorem fork_invariant (k : Kernel) (hk : KernelInvariant k)
    (owner : Uid) (priority : Nat) :
    KernelInvariant (fork k owner priority).1 := by
  intro p hp
  simp [fork] at hp
  rcases hp with rfl | hp
  · simp [fork]
  · have hlt := hk p hp
    show p.pid < k.nextPid + 1
    exact Nat.lt_succ_of_lt hlt

/-! ## The scheduler: only runnable processes run -/

/-- Schedule: pick the first runnable process in the table. -/
def schedule (k : Kernel) : Option Process :=
  k.procs.find? (fun p => p.state == .runnable)

/-- If the scheduler returns a process, it is in the table. -/
theorem schedule_mem {k : Kernel} {p : Process}
    (h : schedule k = some p) : p ∈ k.procs := by
  unfold schedule at h
  exact List.mem_of_find?_eq_some h

/-- If the scheduler returns a process, that process is runnable. -/
theorem schedule_runnable {k : Kernel} {p : Process}
    (h : schedule k = some p) : p.state = .runnable := by
  unfold schedule at h
  have := List.find?_some h
  simpa using this

/-- Init is runnable at boot, so the boot kernel can schedule. -/
theorem bootKernel_schedules : schedule bootKernel ≠ none := by
  decide

/-! ## Permissions and files -/

/-- Permission bits for one class of user. -/
structure Perm where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq

/-- A file: owner, owner permissions, other permissions, contents
as a list of bytes. -/
structure File where
  owner : Uid
  ownerPerm : Perm
  otherPerm : Perm
  data : List Nat

/-- May this user read this file? Root may; the owner by the owner
bits; everyone else by the other bits. -/
def mayRead (uid : Uid) (f : File) : Bool :=
  if uid == 0 then true
  else if uid == f.owner then f.ownerPerm.read
  else f.otherPerm.read

/-- Read a file: contents if permitted, nothing otherwise. -/
def readFile (uid : Uid) (f : File) : Option (List Nat) :=
  if mayRead uid f then some f.data else none

/-- A successful read implies the permission check passed. -/
theorem readFile_perm {uid : Uid} {f : File} {data : List Nat}
    (h : readFile uid f = some data) : mayRead uid f = true := by
  unfold readFile at h
  split at h
  · assumption
  · simp at h

/-- A successful read returns the file's own contents, nothing else. -/
theorem readFile_data {uid : Uid} {f : File} {data : List Nat}
    (h : readFile uid f = some data) : data = f.data := by
  unfold readFile at h
  split at h
  · exact Option.some.inj h.symm
  · simp at h

/-- Root can read any file. -/
theorem root_mayRead (f : File) : mayRead 0 f = true := by
  simp [mayRead]

/-! ## System calls: dispatch by number, reject the unknown -/

/-- The operations user space may ask of the kernel. -/
inductive Syscall where
  | fork
  | read
  | write
  | exit
  deriving DecidableEq

/-- The syscall table: numbers name operations, as in Linux.
Unknown numbers name nothing. -/
def syscallOf : Nat → Option Syscall
  | 57 => some .fork
  | 0 => some .read
  | 1 => some .write
  | 60 => some .exit
  | _ => none

/-- The known numbers dispatch to their operations. -/
theorem syscall_fork : syscallOf 57 = some .fork := rfl
theorem syscall_read : syscallOf 0 = some .read := rfl
theorem syscall_write : syscallOf 1 = some .write := rfl
theorem syscall_exit : syscallOf 60 = some .exit := rfl

/-- An unknown number is rejected, not guessed. -/
theorem syscall_unknown : syscallOf 9999 = none := rfl

/-! ## Boot: a descent to the ready state -/

/-- Boot state: how many init tasks remain. Zero is ready. -/
abbrev BootState := Nat

/-- One boot step completes one init task; ready stays ready. -/
def bootStep : BootState → BootState
  | 0 => 0
  | n + 1 => n

/-- Iterate a step function. -/
def iter {State : Type} (step : State → State) : Nat → State → State
  | 0, s => s
  | n + 1, s => iter step n (step s)

/-- Boot reaches the ready state within as many steps as there are
init tasks. Termination is a property of the design. -/
theorem boot_ready : ∀ n : BootState, iter bootStep n n = 0
  | 0 => rfl
  | n + 1 => by
      show iter bootStep n (bootStep (n + 1)) = 0
      exact boot_ready n

/-- Once ready, boot stays ready. -/
theorem boot_stays_ready : ∀ n, iter bootStep n 0 = 0
  | 0 => rfl
  | n + 1 => boot_stays_ready n

/-! ## A worked example

Boot, fork a shell for user 1000, and schedule: init is picked
first, the shell holds pid 2, and the counter stands at 3. -/

example : (fork bootKernel 1000 10).2.pid = 2 := rfl
example : (fork bootKernel 1000 10).1.nextPid = 3 := rfl
example : schedule bootKernel =
    some { pid := 1, owner := 0, state := .runnable, priority := 0 } := rfl

end DescentOS
