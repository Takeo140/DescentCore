# Physical AI Kernel — Interface Specification v0.1

A standard shape for physical AI, small enough to implement anywhere,
with its safety contract proved once (`PhysAIKernel.lean`) instead of
re-argued per system. This is the standardization seed: implementations
conform by satisfying this spec and passing the conformance tests, not
by sharing code.

## 1. Pipeline (normative)

Every tick MUST execute, in order:

```
sensor frame → sanitize → predict → control → decode → shield
             → watchdog → rate-limit → command
```

- **Sanitize**: clamp every sensor channel to `[-sensor_bound, sensor_bound]`.
- **Predict**: pluggable. Input is the sanitized frame; output is a frame.
  Horizon convention is declared by the implementation. The kernel
  re-sanitizes the predicted frame.
- **Control**: pluggable. Input is the predicted frame; output is a raw
  command. Any value is accepted (see §4 totality).
- **Decode**: clamp the raw command to `[-limit_f, limit_f]`.
- **Shield**: select the first acceptable candidate from
  `[decoded, decoded/2, 0]`, else the brake fallback `-brake_sign * limit_f`,
  `brake_sign ∈ {-1, 0, 1}`. The acceptability predicate is pluggable.
- **Watchdog**: if sensor age `now - stamp > max_age`, the chosen command
  is the fallback `0`, never the policy output.
- **Rate-limit**: move from the previous command toward the chosen command
  by at most `slew`.

## 2. Data conventions (normative)

- **Units**: SI. Values cross the kernel boundary as **scaled integers**
  (`value = physical * scale`, default `scale = 1000`, i.e. milli-units),
  so the safety argument is exact integer arithmetic. Floats may be used
  inside predictor/controller; conversion at the boundary MUST be total
  (NaN → 0, ±inf → clamped sentinel).
- **Timestamps**: monotonic clock, nanoseconds (`stamp_ns`). Wall-clock
  time MUST NOT be used for age/watchdog decisions.
- **SensorFrame**: `{ stamp_ns, channels[] }`. Channel meaning/order is
  declared per system (a channel map), fixed for a deployment.
- **Command**: `{ stamp_ns, value, scale, stale, shielded }`.
  `stale` reports watchdog fallback; `shielded` reports shield intervention.

## 3. Configuration (normative)

`Config { limit_f ≥ 0, slew ≥ 0, sensor_bound ≥ 0, max_age_ns ≥ 0, scale > 0 }`,
all in scaled units except `max_age_ns`/`scale`. A deployment MUST declare
its config; changing limits at runtime is out of scope for v0.1.

## 4. Contract (proved, normative)

For any predictor, controller, shield predicate, brake sign and sensor
frame, provided the previous command was in limits (the invariant each
tick preserves, starting from 0):

1. `|command| ≤ limit_f`
2. `|command - previous| ≤ slew`
3. A stale frame's pre-limit command is exactly the fallback `0`.
4. Every sanitized channel lies in `[-sensor_bound, sensor_bound]`,
   with stamp and channel count preserved.
5. Totality: hostile inputs (huge values, NaN, inf, exceptions in
   predictor/controller) still produce a command satisfying 1–2.
6. Finite horizon: a rollout/boot sequence whose natural energy strictly
   decreases reaches zero within the initial energy (descent property).

Proof: `PhysAIKernel.lean`, core Lean 4, no Mathlib, no `sorry`;
`tick_safe` depends only on `[propext, Classical.choice, Quot.sound]`.

## 5. Explicitly NOT guaranteed

Closed-loop stability, position/state bounds, prediction accuracy,
control performance, real-time deadlines, sensor correctness. These are
properties of the plant + model + hardware and MUST be validated per
system. Conformance to this spec is a safety-interface claim, never a
performance or stability claim.

## 6. Conformance

An implementation conforms to v0.1 if it implements §1–§3 and passes
tests equivalent to `tests/test_physai_kernel.py` (bounds, slew,
watchdog, sanitize, hostile-input totality, fuzz contract). The Python
reference (`physai_kernel.py`, no dependencies) is the executable
reading of this spec; the Lean file is the proof of §4.

## 7. Versioning

Spec version is declared by implementations (`SPEC_VERSION`). Breaking
changes to §1–§4 require a new major spec version. Extensions (multi-
actuator commands, runtime config, learned-shield predicates) belong in
later versions, added only with their proofs/tests.
