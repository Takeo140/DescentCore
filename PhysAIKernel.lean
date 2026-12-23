/-
# PhysAIKernel — a standardized physical-AI kernel shape, proof-verified

The smallest kernel shape from which physical AI can grow as a standard:

    sensor frame → sanitize → predict → control → safety shield → command

This file fixes that shape in core Lean (no Mathlib, no `sorry`), in the
same style as DescentCore / DescentOS / PhysAI_Safety.lean. It is a
blueprint and a conformance core, not a hardware implementation and not
a learned model: the predictor and the controller are *interfaces*
(any function), and what is proved is that no choice of predictor,
controller, sensor values, or shield predicate can make the kernel emit
a command outside the actuator limits, exceed the slew-rate limit, or
act on a stale sensor frame without falling back.

Values are integers (scaled fixed-point, e.g. milli-units), so the
safety argument is exact — no floating point anywhere in the kernel.

What is proved:

* **Sanitize bounds every channel.** Clamping a sensor frame puts every
  channel inside its declared range, whatever the raw sensor said.
* **Decode is total and bounded.** Any raw controller output becomes a
  command inside `[-F, F]`.
* **The shield only selects bounded candidates** (policy, half, zero,
  or a full brake), so its output is bounded for any predicate.
* **The watchdog falls back on stale data.** If the sensor age exceeds
  the declared maximum, the fallback (brake/zero) is used, and it is
  bounded.
* **The rate limiter respects the slew limit and preserves bounds.**
  Successive commands differ by at most the declared limit, and a
  bounded previous command plus a bounded target stays bounded.
* **Pipeline theorem.** For *any* sensor frame, *any* predictor, *any*
  controller, *any* shield predicate and *any* brake direction, one
  kernel tick emits a command inside `[-F, F]` whose change from the
  previous command is at most the slew limit.
* **Descent / horizon.** A rollout or boot sequence carrying a natural
  energy that strictly decreases reaches zero within the initial energy
  (the DescentCore kernel property, restated for the control loop's
  finite horizon).

NOT proved here (honest scope): closed-loop stability, position bounds,
prediction accuracy, and real-time deadlines. Those depend on the
plant, the model, and the hardware, and must be validated per system.
The kernel guarantees the *interface contract*, not the physics.

Author: Takeo Yamamoto
License: Apache-2.0
-/

namespace PhysAIKernel

/-! ## Saturation: the one primitive everything stands on -/

/-- Saturation to `[lo, hi]`. -/
def sat (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

theorem sat_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ sat lo hi x ∧ sat lo hi x ≤ hi := by
  unfold sat
  split <;> (try split) <;> omega

theorem sat_id (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    sat lo hi x = x := by
  unfold sat
  split <;> (try split) <;> omega

/-- Saturation lands between the bounds and the input (used for the
rate limiter): the result is on the segment from `lo`/`hi` to `x`. -/
theorem sat_between (lo hi x : Int) (h : lo ≤ hi) :
    (lo ≤ sat lo hi x ∧ sat lo hi x ≤ hi) ∧
    (sat lo hi x ≤ x ∨ x ≤ sat lo hi x) := by
  constructor
  · exact sat_bounds lo hi x h
  · unfold sat
    split <;> (try split) <;> omega

/-! ## Sensor sanitize -/

/-- A sensor frame: a monotonic timestamp (ns) and scaled-integer
channels. The kernel never trusts the raw values. -/
structure SensorFrame where
  stampNs : Nat
  channels : List Int
deriving Repr

/-- Clamp every channel into `[-bound, bound]`. -/
def sanitize (bound : Int) (frame : SensorFrame) : SensorFrame :=
  { frame with channels := frame.channels.map (sat (-bound) bound) }

theorem sanitize_bounded (bound : Int) (frame : SensorFrame)
    (hb : 0 ≤ bound) :
    ∀ v ∈ (sanitize bound frame).channels, -bound ≤ v ∧ v ≤ bound := by
  intro v hv
  simp only [sanitize, List.mem_map] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact sat_bounds (-bound) bound x (by omega)

theorem sanitize_stamp (bound : Int) (frame : SensorFrame) :
    (sanitize bound frame).stampNs = frame.stampNs := rfl

theorem sanitize_length (bound : Int) (frame : SensorFrame) :
    (sanitize bound frame).channels.length = frame.channels.length := by
  simp [sanitize]

/-! ## Decode and shield (from PhysAI_Safety, generalized) -/

/-- Total decoder: every raw integer becomes a valid command. -/
def decode (F raw : Int) : Int := sat (-F) F raw

theorem decode_bounded (F raw : Int) (hF : 0 ≤ F) :
    -F ≤ decode F raw ∧ decode F raw ≤ F :=
  sat_bounds (-F) F raw (by omega)

/-- Shield: first acceptable candidate, otherwise the fallback. -/
def select (cands : List Int) (fallback : Int) (ok : Int → Bool) : Int :=
  match cands.find? ok with
  | some u => u
  | none => fallback

theorem select_bounded (F fallback : Int) (cands : List Int)
    (ok : Int → Bool)
    (hc : ∀ u ∈ cands, -F ≤ u ∧ u ≤ F)
    (hf : -F ≤ fallback ∧ fallback ≤ F) :
    -F ≤ select cands fallback ok ∧ select cands fallback ok ≤ F := by
  unfold select
  cases h : cands.find? ok with
  | none => exact hf
  | some u => exact hc u (List.mem_of_find?_eq_some h)

/-- Shielded command: decoded policy output, its half, zero, or a
full brake (`-s * F`, `s ∈ {-1, 0, 1}`). -/
def shielded (F raw s : Int) (ok : Int → Bool) : Int :=
  select [decode F raw, decode F raw / 2, 0] (-s * F) ok

theorem shielded_bounded (F raw s : Int) (ok : Int → Bool)
    (hF : 0 ≤ F) (hs : -1 ≤ s ∧ s ≤ 1) :
    -F ≤ shielded F raw s ok ∧ shielded F raw s ok ≤ F := by
  unfold shielded
  have hb := decode_bounded F raw hF
  refine select_bounded F _ _ ok ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · have hs3 : s = -1 ∨ s = 0 ∨ s = 1 := by omega
    rcases hs3 with rfl | rfl | rfl <;> omega

/-! ## Watchdog: never act on stale data without falling back -/

/-- If the sensor age exceeds `maxAge`, use `fallback`; else `raw`. -/
def watchdog (age maxAge : Nat) (fallback raw : Int) : Int :=
  if maxAge < age then fallback else raw

theorem watchdog_stale (age maxAge : Nat) (fallback raw : Int)
    (h : maxAge < age) : watchdog age maxAge fallback raw = fallback := by
  simp [watchdog, h]

theorem watchdog_fresh (age maxAge : Nat) (fallback raw : Int)
    (h : age ≤ maxAge) : watchdog age maxAge fallback raw = raw := by
  simp [watchdog, show ¬ maxAge < age by omega]

theorem watchdog_bounded (F fallback raw : Int) (age maxAge : Nat)
    (hf : -F ≤ fallback ∧ fallback ≤ F)
    (hr : -F ≤ raw ∧ raw ≤ F) :
    -F ≤ watchdog age maxAge fallback raw ∧
    watchdog age maxAge fallback raw ≤ F := by
  unfold watchdog
  split
  · exact hf
  · exact hr

/-! ## Rate limiter: bounded slew between successive commands -/

/-- Move from `prev` toward `target` by at most `limit`. -/
def rateLimit (prev limit target : Int) : Int :=
  prev + sat (-limit) limit (target - prev)

theorem rateLimit_step (prev limit target : Int) (hl : 0 ≤ limit) :
    -limit ≤ rateLimit prev limit target - prev ∧
    rateLimit prev limit target - prev ≤ limit := by
  have h := sat_bounds (-limit) limit (target - prev) (by omega)
  unfold rateLimit
  omega

/-- The rate-limited command lies between `prev` and `target`, hence
inside any bound that contains both. -/
theorem rateLimit_between (prev limit target : Int) (hl : 0 ≤ limit) :
    (prev ≤ rateLimit prev limit target ∧
      rateLimit prev limit target ≤ target) ∨
    (target ≤ rateLimit prev limit target ∧
      rateLimit prev limit target ≤ prev) := by
  unfold rateLimit
  by_cases hle : prev ≤ target
  · left
    have h1 := sat_bounds (-limit) limit (target - prev) (by omega)
    -- sat result is ≤ target - prev when target - prev ≥ 0? Not from
    -- bounds alone; case on the saturation definition.
    unfold sat
    split <;> (try split) <;> omega
  · right
    unfold sat
    split <;> (try split) <;> omega

theorem rateLimit_bounded (F prev limit target : Int) (hl : 0 ≤ limit)
    (hp : -F ≤ prev ∧ prev ≤ F) (ht : -F ≤ target ∧ target ≤ F) :
    -F ≤ rateLimit prev limit target ∧ rateLimit prev limit target ≤ F := by
  rcases rateLimit_between prev limit target hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## The pipeline: sensor → predict → control → safety → command

Predictor and controller are arbitrary functions (the standardized
interface). The theorem quantifies over all of them: conformance is a
property of the kernel, not of the model plugged into it. -/

/-- Kernel configuration: actuator limit, slew limit, sensor bound,
maximum sensor age. -/
structure Config where
  limitF : Int
  slew : Int
  sensorBound : Int
  maxAgeNs : Nat
deriving Repr

/-- One kernel tick. `predict` maps a sanitized frame to a predicted
frame; `control` maps a predicted frame to a raw command. The raw
command is decoded, shielded, watchdog-checked, and rate-limited. -/
def tick (cfg : Config)
    (predict : SensorFrame → SensorFrame)
    (control : SensorFrame → Int)
    (ok : Int → Bool) (brakeSign : Int)
    (nowNs : Nat) (prev : Int) (frame : SensorFrame) : Int :=
  let clean := sanitize cfg.sensorBound frame
  let predicted := predict clean
  let raw := control predicted
  let guarded := shielded cfg.limitF raw brakeSign ok
  let age := nowNs - frame.stampNs
  let chosen := watchdog age cfg.maxAgeNs 0 guarded
  rateLimit prev cfg.slew chosen

/-- **Pipeline theorem.** For any predictor, any controller, any shield
predicate, any brake direction and any sensor frame, the emitted
command is inside the actuator limits and within one slew step of the
previous command — provided the previous command was itself in limits
(the invariant every tick preserves). -/
theorem tick_safe (cfg : Config)
    (predict : SensorFrame → SensorFrame)
    (control : SensorFrame → Int)
    (ok : Int → Bool) (brakeSign : Int)
    (nowNs : Nat) (prev : Int) (frame : SensorFrame)
    (hF : 0 ≤ cfg.limitF) (hSlew : 0 ≤ cfg.slew)
    (hBrake : -1 ≤ brakeSign ∧ brakeSign ≤ 1)
    (hPrev : -cfg.limitF ≤ prev ∧ prev ≤ cfg.limitF) :
    -cfg.limitF ≤ tick cfg predict control ok brakeSign nowNs prev frame ∧
    tick cfg predict control ok brakeSign nowNs prev frame ≤ cfg.limitF ∧
    -cfg.slew ≤ tick cfg predict control ok brakeSign nowNs prev frame - prev ∧
    tick cfg predict control ok brakeSign nowNs prev frame - prev ≤ cfg.slew := by
  unfold tick
  simp only []
  have hGuarded := shielded_bounded cfg.limitF
    (control (predict (sanitize cfg.sensorBound frame))) brakeSign ok hF hBrake
  have hChosen : -cfg.limitF ≤
        watchdog (nowNs - frame.stampNs) cfg.maxAgeNs 0
          (shielded cfg.limitF
            (control (predict (sanitize cfg.sensorBound frame)))
            brakeSign ok) ∧
      watchdog (nowNs - frame.stampNs) cfg.maxAgeNs 0
          (shielded cfg.limitF
            (control (predict (sanitize cfg.sensorBound frame)))
            brakeSign ok) ≤ cfg.limitF :=
    watchdog_bounded cfg.limitF 0 _ _ _ ⟨by omega, by omega⟩ hGuarded
  have hBounded := rateLimit_bounded cfg.limitF prev cfg.slew _ hSlew hPrev hChosen
  have hStep := rateLimit_step prev cfg.slew
    (watchdog (nowNs - frame.stampNs) cfg.maxAgeNs 0
      (shielded cfg.limitF
        (control (predict (sanitize cfg.sensorBound frame)))
        brakeSign ok)) hSlew
  exact ⟨hBounded.1, hBounded.2, hStep.1, hStep.2⟩

/-- Stale frames command toward zero (the watchdog fallback), never
toward the policy output: with a stale frame the chosen pre-limit
command is exactly the fallback. -/
theorem tick_stale_fallback (cfg : Config) (nowNs : Nat)
    (frame : SensorFrame) (guarded : Int)
    (h : cfg.maxAgeNs < nowNs - frame.stampNs) :
    watchdog (nowNs - frame.stampNs) cfg.maxAgeNs 0 guarded = 0 :=
  watchdog_stale _ _ _ _ h

/-! ## Descent horizon (the DescentCore property, for rollouts/boot)

A finite horizon is an energy: each step strictly decreases it until
zero, so the sequence ends within the initial energy. This is the
kernel's guarantee that prediction rollouts and boot sequences are
finite by construction. -/

/-- Iterate a step function while its energy is positive. -/
def runHorizon {α : Type} (step : α → α) (energy : α → Nat)
    : Nat → α → α
  | 0, s => s
  | n + 1, s => if energy s = 0 then s else runHorizon step energy n (step s)

/-- Running for the initial energy many steps reaches an energy-zero
state, provided every positive-energy step strictly lowers energy. -/
theorem horizon_reaches_zero {α : Type} (step : α → α) (energy : α → Nat)
    (hdec : ∀ s, 0 < energy s → energy (step s) < energy s) :
    ∀ (n : Nat) (s : α), energy s ≤ n → energy (runHorizon step energy n s) = 0 := by
  intro n
  induction n with
  | zero =>
      intro s hs
      simp only [runHorizon]
      omega
  | succ n ih =>
      intro s hs
      simp only [runHorizon]
      by_cases hz : energy s = 0
      · simp [hz]
      · simp [hz]
        apply ih
        have := hdec s (by omega)
        omega

end PhysAIKernel
