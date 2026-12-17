/-
# DescentOSPriority — the scheduler learns priority

First extension of DescentOS, developed like Linux grows: one small
piece at a time, each with its proofs.

`DescentOS.schedule` picks the first runnable process in the table.
It ignores `Process.priority`, the nice-value field the seed already
carries. This file adds `schedulePriority`: among runnable
processes it picks one of lowest priority number (highest
priority, as in Linux nice values), and proves:

* **It only runs runnable processes.** A returned process is in the
  table and its state is runnable — the seed scheduler's guarantee,
  kept.
* **No runnable process outranks it.** Every runnable process in
  the table has priority greater than or equal to the chosen one.
* **It never idles while work waits.** If some process in the table
  is runnable, scheduling returns a process; it returns `none`
  only when nothing is runnable.
* **Ties keep table order.** Between equal priorities the earlier
  process in the table wins, so the choice is deterministic.

Core Lean only, no Mathlib, no `sorry`.

Author: Takeo Yamamoto
License: Apache-2.0
-/

import DescentOS

namespace DescentOS

/-! ## Choosing the best of a list -/

/-- The better of two processes: lower priority number wins;
on a tie the first argument (earlier in the table) wins. -/
def better (a b : Process) : Process :=
  if a.priority ≤ b.priority then a else b

theorem better_priority_le_left (a b : Process) :
    (better a b).priority ≤ a.priority := by
  unfold better
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.le_of_not_le h

theorem better_priority_le_right (a b : Process) :
    (better a b).priority ≤ b.priority := by
  unfold better
  split
  · assumption
  · exact Nat.le_refl _

theorem better_eq_left_or_right (a b : Process) :
    better a b = a ∨ better a b = b := by
  unfold better
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Fold `better` over a list, starting from a champion. -/
def bestFrom (champion : Process) : List Process → Process
  | [] => champion
  | p :: ps => bestFrom (better champion p) ps

/-- The result's priority is no worse than the champion's. -/
theorem bestFrom_priority_le_champion :
    ∀ (ps : List Process) (champion : Process),
      (bestFrom champion ps).priority ≤ champion.priority
  | [], _ => Nat.le_refl _
  | p :: ps, champion =>
      Nat.le_trans
        (bestFrom_priority_le_champion ps (better champion p))
        (better_priority_le_left champion p)

/-- The result's priority is no worse than any listed process's. -/
theorem bestFrom_priority_le_mem :
    ∀ (ps : List Process) (champion q : Process),
      q ∈ ps → (bestFrom champion ps).priority ≤ q.priority
  | [], _, _, h => by simp at h
  | p :: ps, champion, q, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_trans
          (bestFrom_priority_le_champion ps (better champion q))
          (better_priority_le_right champion q)
      · exact bestFrom_priority_le_mem ps (better champion p) q h

/-- The result is the champion or one of the listed processes. -/
theorem bestFrom_mem :
    ∀ (ps : List Process) (champion : Process),
      bestFrom champion ps = champion ∨ bestFrom champion ps ∈ ps
  | [], _ => Or.inl rfl
  | p :: ps, champion => by
      show bestFrom (better champion p) ps = champion ∨
        bestFrom (better champion p) ps ∈ p :: ps
      rcases bestFrom_mem ps (better champion p) with h | h
      · rw [h]
        rcases better_eq_left_or_right champion p with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by simp [h'])
      · exact Or.inr (List.mem_cons_of_mem p h)

/-! ## The priority scheduler -/

/-- The runnable processes in the table, in table order. -/
def runnableProcs (k : Kernel) : List Process :=
  k.procs.filter (fun p => p.state == .runnable)

theorem mem_runnableProcs {k : Kernel} {p : Process} :
    p ∈ runnableProcs k ↔ p ∈ k.procs ∧ p.state = .runnable := by
  unfold runnableProcs
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hp : p.state <;> simp_all
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simp [h2]⟩

/-- Schedule by priority: among runnable processes, pick one of
lowest priority number; ties keep table order. `none` only when
nothing is runnable. -/
def schedulePriority (k : Kernel) : Option Process :=
  match runnableProcs k with
  | [] => none
  | p :: ps => some (bestFrom p ps)

/-- If the priority scheduler returns a process, it is in the table. -/
theorem schedulePriority_mem {k : Kernel} {p : Process}
    (h : schedulePriority k = some p) : p ∈ k.procs := by
  unfold schedulePriority at h
  match hr : runnableProcs k with
  | [] => simp [hr] at h
  | q :: qs =>
      simp [hr] at h
      subst h
      rcases bestFrom_mem qs q with h' | h'
      · rw [h']
        exact (mem_runnableProcs.mp (by rw [hr]; simp)).1
      · exact (mem_runnableProcs.mp
          (by rw [hr]; exact List.mem_cons_of_mem q h')).1

/-- If the priority scheduler returns a process, it is runnable. -/
theorem schedulePriority_runnable {k : Kernel} {p : Process}
    (h : schedulePriority k = some p) : p.state = .runnable := by
  unfold schedulePriority at h
  match hr : runnableProcs k with
  | [] => simp [hr] at h
  | q :: qs =>
      simp [hr] at h
      subst h
      rcases bestFrom_mem qs q with h' | h'
      · rw [h']
        exact (mem_runnableProcs.mp (by rw [hr]; simp)).2
      · exact (mem_runnableProcs.mp
          (by rw [hr]; exact List.mem_cons_of_mem q h')).2

/-- No runnable process outranks the chosen one: every runnable
process in the table has priority at least the chosen one's. -/
theorem schedulePriority_minimal {k : Kernel} {p q : Process}
    (h : schedulePriority k = some p)
    (hq : q ∈ k.procs) (hqr : q.state = .runnable) :
    p.priority ≤ q.priority := by
  have hq' : q ∈ runnableProcs k := mem_runnableProcs.mpr ⟨hq, hqr⟩
  unfold schedulePriority at h
  match hr : runnableProcs k with
  | [] => rw [hr] at hq'; simp at hq'
  | r :: rs =>
      simp [hr] at h
      subst h
      rw [hr] at hq'
      simp only [List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · exact bestFrom_priority_le_champion rs q
      · exact bestFrom_priority_le_mem rs r q hq'

/-- The scheduler never idles while work waits: if some process in
the table is runnable, scheduling returns a process. -/
theorem schedulePriority_some_of_runnable {k : Kernel} {q : Process}
    (hq : q ∈ k.procs) (hqr : q.state = .runnable) :
    ∃ p, schedulePriority k = some p := by
  have hq' : q ∈ runnableProcs k := mem_runnableProcs.mpr ⟨hq, hqr⟩
  unfold schedulePriority
  match hr : runnableProcs k with
  | [] => rw [hr] at hq'; simp at hq'
  | r :: rs => exact ⟨bestFrom r rs, rfl⟩

/-- `none` means nothing is runnable. -/
theorem schedulePriority_none {k : Kernel}
    (h : schedulePriority k = none) :
    ∀ q ∈ k.procs, q.state ≠ .runnable := by
  intro q hq hqr
  rcases schedulePriority_some_of_runnable hq hqr with ⟨p, hp⟩
  rw [h] at hp
  simp at hp

/-! ## Worked examples

At boot, init (priority 0) is the only process and is chosen.
In a table where a sleeping process holds the best priority and
two runnable processes follow, the runnable one with the lower
priority number wins, even though it stands later in the table —
where the seed scheduler would have taken the first runnable. -/

example : schedulePriority bootKernel =
    some { pid := 1, owner := 0, state := .runnable, priority := 0 } := rfl

example :
    schedulePriority
      { procs :=
          [ { pid := 2, owner := 1000, state := .sleeping, priority := 0 },
            { pid := 3, owner := 1000, state := .runnable, priority := 10 },
            { pid := 4, owner := 1000, state := .runnable, priority := 5 } ],
        nextPid := 5, clock := 0 } =
    some { pid := 4, owner := 1000, state := .runnable, priority := 5 } := rfl

/-- Equal priorities: the earlier process in the table wins. -/
example :
    schedulePriority
      { procs :=
          [ { pid := 2, owner := 1000, state := .runnable, priority := 5 },
            { pid := 3, owner := 1000, state := .runnable, priority := 5 } ],
        nextPid := 4, clock := 0 } =
    some { pid := 2, owner := 1000, state := .runnable, priority := 5 } := rfl

end DescentOS
