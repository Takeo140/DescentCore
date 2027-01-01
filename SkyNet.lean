/-
  SkyNet — Autonomous Global Satellite Mesh Communication Network (`SkyNet`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Models a civilian global low-Earth-orbit (LEO) satellite communication mesh
  using optical inter-satellite links (ISL), Direct-to-Cell (D2C) links, and
  optional ground gateways, with:
    1. Packet framing & XOR parity verification (`BitVec 32` → `BitVec 8`)
    2. Self-healing automatic failover across link-disjoint orbital paths
    3. Bounded multi-hop forwarding (strict TTL decrement)
    4. Hard governance emergency-halt switch (`overrideHalted`)
    5. 4-bit constellation status mask (`BitVec 4`)
-/

namespace SkyNet

/-! ## Constellation Primitives & Status Mask -/

inductive SkyLinkKind where
  | islLaser      -- Optical inter-satellite link (orbit ↔ orbit)
  | d2cRadio      -- Direct-to-Cell RF link (orbit ↔ smartphone)
  | gatewayUplink -- Ground station gateway link
  deriving Repr, DecidableEq, Inhabited

structure SkyLink where
  linkId      : Nat
  src         : Nat
  dst         : Nat
  kind        : SkyLinkKind
  bandwidthMb : Nat
  latencyMs   : Nat
  active      : Bool
  deriving Repr, DecidableEq, Inhabited

abbrev Route := List SkyLink

structure SkyNetState where
  links          : List SkyLink
  overrideHalted : Bool   -- Hard human-governance stop switch
  deriving Repr, DecidableEq, Inhabited

abbrev SkyMask := BitVec 4
def bitPrimaryOK  : SkyMask := 0b0001#4
def bitBackupOK   : SkyMask := 0b0010#4
def bitGovClear   : SkyMask := 0b0100#4
def bitIntegrity  : SkyMask := 0b1000#4

/-! ## Packet Framing & Parity Integrity -/

def computeParity (payload : BitVec 32) : BitVec 8 :=
  let b0 : BitVec 8 := payload.truncate 8
  let b1 : BitVec 8 := (payload >>> 8).truncate 8
  let b2 : BitVec 8 := (payload >>> 16).truncate 8
  let b3 : BitVec 8 := (payload >>> 24).truncate 8
  b0 ^^^ b1 ^^^ b2 ^^^ b3

structure SkyPacket where
  src     : Nat
  dst     : Nat
  ttl     : Nat
  payload : BitVec 32
  parity  : BitVec 8
  deriving Repr, DecidableEq, Inhabited

def makePacket (src dst ttl : Nat) (payload : BitVec 32) : SkyPacket :=
  { src := src, dst := dst, ttl := ttl, payload := payload, parity := computeParity payload }

def verifyPacket (p : SkyPacket) : Bool :=
  computeParity p.payload == p.parity

/-! ## Autonomous Failover & Packet Forwarding -/

def routeAllActive (r : Route) : Bool :=
  r.all (fun l => l.active)

def routeLatencyMs : Route → Nat
  | [] => 0
  | l :: rest => l.latencyMs + routeLatencyMs rest

def hasLinkId (r : Route) (id : Nat) : Bool :=
  r.any (fun l => decide (l.linkId = id))

def disjointRoutes (r1 r2 : Route) : Bool :=
  r1.all (fun l => !hasLinkId r2 l.linkId)

def failLink (l : SkyLink) (failedId : Nat) : SkyLink :=
  if l.linkId = failedId then { l with active := false } else l

def failLinkInRoute (r : Route) (failedId : Nat) : Route :=
  r.map (fun l => failLink l failedId)

/-- Self-healing selector: uses `primary` when fully active, otherwise fails over to `backup`. -/
def selectActiveRoute (st : SkyNetState) (primary backup : Route) : Option Route :=
  if st.overrideHalted then none
  else if routeAllActive primary then some primary
  else if routeAllActive backup then some backup
  else none

/-- Governed single-hop forwarder: enforces emergency halt, parity check, and TTL > 0. -/
def forwardPacket (st : SkyNetState) (p : SkyPacket) : Option SkyPacket :=
  if st.overrideHalted || !verifyPacket p then none
  else
    match p.ttl with
    | 0     => none
    | t + 1 => some { p with ttl := t }

/-- Evaluate the 4-bit live status mask for a packet and route pair. -/
def evaluateSkyMask (st : SkyNetState) (primary backup : Route) (p : SkyPacket) : SkyMask :=
  (if routeAllActive primary then bitPrimaryOK else 0#4) |||
  (if routeAllActive backup  then bitBackupOK  else 0#4) |||
  (if !st.overrideHalted     then bitGovClear  else 0#4) |||
  (if verifyPacket p         then bitIntegrity else 0#4)

/-! ## Core Theorems (Lean 4 Core Only, Zero `sorry`) -/

/-- Emergency halt strictly blocks all packet forwarding. -/
theorem emergency_halt_blocks_forwarding (st : SkyNetState) (p : SkyPacket)
    (hhalt : st.overrideHalted = true) :
    forwardPacket st p = none := by
  simp [forwardPacket, hhalt]

/-- Emergency halt strictly blocks route selection. -/
theorem emergency_halt_blocks_routing (st : SkyNetState) (primary backup : Route)
    (hhalt : st.overrideHalted = true) :
    selectActiveRoute st primary backup = none := by
  simp [selectActiveRoute, hhalt]

/-- Any forwarded packet preserves payload integrity and passes parity check. -/
theorem forwardPacket_preserves_integrity (st : SkyNetState) (p p' : SkyPacket)
    (h : forwardPacket st p = some p') :
    p'.payload = p.payload ∧ verifyPacket p' = true := by
  unfold forwardPacket at h
  by_cases hg : (st.overrideHalted || !verifyPacket p) = true
  · simp [hg] at h
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
    have hv : verifyPacket p = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hg
      exact hg.2
    cases ht : p.ttl with
    | zero => simp [ht] at h
    | succ t =>
        simp only [ht, Option.some.injEq] at h
        subst h
        exact ⟨rfl, hv⟩

/-- Forwarding strictly decrements TTL by 1, guaranteeing bounded hop count. -/
theorem forwardPacket_decrements_ttl (st : SkyNetState) (p p' : SkyPacket)
    (h : forwardPacket st p = some p') :
    p'.ttl + 1 = p.ttl := by
  unfold forwardPacket at h
  by_cases hg : (st.overrideHalted || !verifyPacket p) = true
  · simp [hg] at h
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
    cases ht : p.ttl with
    | zero => simp [ht] at h
    | succ t =>
        simp only [ht, Option.some.injEq] at h
        subst h
        rfl

/-- Whenever `selectActiveRoute` succeeds, the returned route is guaranteed fully active. -/
theorem selectActiveRoute_sound (st : SkyNetState) (primary backup chosen : Route)
    (h : selectActiveRoute st primary backup = some chosen) :
    st.overrideHalted = false ∧ routeAllActive chosen = true := by
  unfold selectActiveRoute at h
  by_cases hh : st.overrideHalted = true
  · simp [hh] at h
  · have hhf : st.overrideHalted = false := by
      cases hs : st.overrideHalted <;> simp_all
    simp only [hhf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hp : routeAllActive primary = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hhf, hp⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb : routeAllActive backup = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hhf, hb⟩
      · simp [hb] at h

/-- Link-disjoint primary/backup routes survive any single link failure. -/
theorem disjoint_failover_survives_single_failure
    (r1 r2 : Route) (failedId : Nat)
    (h1 : routeAllActive r1 = true)
    (h2 : routeAllActive r2 = true)
    (hdisj : disjointRoutes r1 r2 = true) :
    routeAllActive (failLinkInRoute r1 failedId) = true ∨
    routeAllActive (failLinkInRoute r2 failedId) = true := by
  have helper : ∀ (r : Route), routeAllActive r = true →
      hasLinkId r failedId = false →
      routeAllActive (failLinkInRoute r failedId) = true := by
    intro r hr hno
    unfold routeAllActive at hr ⊢
    unfold hasLinkId at hno
    unfold failLinkInRoute
    rw [List.all_eq_true] at hr ⊢
    intro l' hl'
    rw [List.mem_map] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    have hact := hr l hl
    have hneq : l.linkId ≠ failedId := by
      intro heq
      rw [List.any_eq_false] at hno
      have := hno l hl
      simp [heq] at this
    simp [failLink, hneq, hact]
  by_cases ha : hasLinkId r1 failedId = true
  · right
    apply helper r2 h2
    rw [List.any_eq_false]
    intro l2 hl2
    simp only [decide_eq_true_eq, Bool.not_eq_true]
    intro heq
    unfold hasLinkId at ha
    rw [List.any_eq_true] at ha
    obtain ⟨l1, hl1, hid1⟩ := ha
    simp only [decide_eq_true_eq] at hid1
    unfold disjointRoutes at hdisj
    rw [List.all_eq_true] at hdisj
    have hnot := hdisj l1 hl1
    simp only [Bool.not_eq_true'] at hnot
    have hhas : hasLinkId r2 l1.linkId = true := by
      unfold hasLinkId
      rw [List.any_eq_true]
      exact ⟨l2, hl2, by simp [heq, hid1]⟩
    rw [hhas] at hnot
    exact Bool.noConfusion hnot
  · left
    apply helper r1 h1
    cases hs : hasLinkId r1 failedId <;> simp_all

/-! ## Concrete Verified SkyNet Examples -/

def p1 : SkyLink := { linkId := 1, src := 100, dst := 1,   kind := .d2cRadio, bandwidthMb := 150,  latencyMs := 5,  active := true }
def p2 : SkyLink := { linkId := 2, src := 1,   dst := 2,   kind := .islLaser, bandwidthMb := 10000, latencyMs := 14, active := true }
def p3 : SkyLink := { linkId := 3, src := 2,   dst := 200, kind := .d2cRadio, bandwidthMb := 150,  latencyMs := 5,  active := true }

def b1 : SkyLink := { linkId := 11, src := 100, dst := 3,   kind := .d2cRadio, bandwidthMb := 150,  latencyMs := 7,  active := true }
def b2 : SkyLink := { linkId := 12, src := 3,   dst := 4,   kind := .islLaser, bandwidthMb := 10000, latencyMs := 18, active := true }
def b3 : SkyLink := { linkId := 13, src := 4,   dst := 200, kind := .d2cRadio, bandwidthMb := 150,  latencyMs := 7,  active := true }

def primaryPath : Route := [p1, p2, p3]
def backupPath  : Route := [b1, b2, b3]

def normalNet : SkyNetState := { links := primaryPath ++ backupPath, overrideHalted := false }
def haltedNet : SkyNetState := { normalNet with overrideHalted := true }

def testPkt : SkyPacket := makePacket 100 200 6 0xCAFEBABE#32

theorem sample_normal_uses_primary :
    selectActiveRoute normalNet primaryPath backupPath = some primaryPath := by
  decide

theorem sample_failover_switches_to_backup :
    let damagedPrimary := failLinkInRoute primaryPath 2
    selectActiveRoute normalNet damagedPrimary backupPath = some backupPath := by
  decide

theorem sample_emergency_halt_stops_all :
    forwardPacket haltedNet testPkt = none ∧
    selectActiveRoute haltedNet primaryPath backupPath = none := by
  decide

theorem sample_all_mask_bits_set :
    evaluateSkyMask normalNet primaryPath backupPath testPkt =
      (bitPrimaryOK ||| bitBackupOK ||| bitGovClear ||| bitIntegrity) := by
  decide

end SkyNet
