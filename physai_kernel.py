"""Physical AI Kernel — Python reference implementation.

Standardized interface (SPEC.md v0.1):

    sensor frame -> sanitize -> predict -> control -> safety -> command

This mirrors PhysAIKernel.lean exactly in its safety path (sanitize,
decode, shield, watchdog, rate limit), using scaled integers
(milli-units by default) so the proved bounds hold as stated.
Predictor and controller are pluggable callables; the kernel contract
holds for any of them, including ones that return NaN/inf/huge values
(they are sanitized/decoded before they can reach the actuator).

No third-party dependencies. Apache-2.0. Author: Takeo Yamamoto.
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass, field
from typing import Callable, List, Optional, Sequence

__version__ = "0.1.0"
SPEC_VERSION = "0.1"


# ---------------------------------------------------------------- types

@dataclass(frozen=True)
class SensorFrame:
    """One sensor reading. stamp_ns: monotonic clock, nanoseconds.
    channels: scaled-integer values (see Config.scale)."""
    stamp_ns: int
    channels: tuple

    @staticmethod
    def from_floats(values: Sequence[float], scale: int = 1000,
                    stamp_ns: Optional[int] = None) -> "SensorFrame":
        return SensorFrame(
            stamp_ns=time.monotonic_ns() if stamp_ns is None else stamp_ns,
            channels=tuple(to_scaled(v, scale) for v in values),
        )

    def to_floats(self, scale: int = 1000) -> List[float]:
        return [v / scale for v in self.channels]


@dataclass(frozen=True)
class Command:
    """Kernel output for one tick."""
    stamp_ns: int          # kernel tick time (monotonic ns)
    value: int             # scaled-integer command, within [-limit_f, limit_f]
    scale: int = 1000
    stale: bool = False    # True if the watchdog fallback was used
    shielded: bool = False # True if the shield changed the raw command

    @property
    def as_float(self) -> float:
        return self.value / self.scale


@dataclass(frozen=True)
class Config:
    limit_f: int = 10_000       # actuator limit, scaled units (10.0 at scale 1000)
    slew: int = 2_000           # max command change per tick, scaled units
    sensor_bound: int = 100_000 # per-channel sanitize bound, scaled units
    max_age_ns: int = 50_000_000  # watchdog: max sensor age (50 ms)
    scale: int = 1000           # scaled units per physical unit (SI)

    def __post_init__(self):
        if self.limit_f < 0 or self.slew < 0 or self.sensor_bound < 0:
            raise ValueError("limits must be non-negative")
        if self.max_age_ns < 0 or self.scale <= 0:
            raise ValueError("max_age_ns >= 0 and scale > 0 required")


# Predictor: sanitized frame -> predicted frame (any horizon convention,
# declared by the implementation; the kernel does not interpret it).
Predictor = Callable[[SensorFrame], SensorFrame]
# Controller: predicted frame -> raw command (scaled int; anything else
# is coerced/sanitized by the kernel).
Controller = Callable[[SensorFrame], object]
# Shield predicate: is this candidate command acceptable?
ShieldPredicate = Callable[[int], bool]


# ------------------------------------------------- safety primitives
# These mirror PhysAIKernel.lean one-to-one.

def sat(lo: int, hi: int, x: int) -> int:
    return lo if x < lo else hi if hi < x else x


def sanitize(bound: int, frame: SensorFrame) -> SensorFrame:
    return SensorFrame(frame.stamp_ns,
                       tuple(sat(-bound, bound, int(v)) for v in frame.channels))


def decode(limit_f: int, raw: int) -> int:
    return sat(-limit_f, limit_f, raw)


def select(cands: Sequence[int], fallback: int, ok: ShieldPredicate) -> int:
    for u in cands:
        if ok(u):
            return u
    return fallback


def shielded(limit_f: int, raw: int, brake_sign: int,
             ok: ShieldPredicate) -> int:
    d = decode(limit_f, raw)
    # Lean Int division truncates toward zero; mirror it.
    half = int(d / 2) if d else 0
    return select([d, half, 0], -brake_sign * limit_f, ok)


def watchdog(age_ns: int, max_age_ns: int, fallback: int, raw: int) -> int:
    return fallback if max_age_ns < age_ns else raw


def rate_limit(prev: int, limit: int, target: int) -> int:
    return prev + sat(-limit, limit, target - prev)


def to_scaled(value: float, scale: int) -> int:
    """Float -> scaled int, total: NaN -> 0, +-inf -> large sentinel
    that sanitize/decode will clamp. Never raises."""
    try:
        v = float(value)
    except (TypeError, ValueError):
        return 0
    if math.isnan(v):
        return 0
    if math.isinf(v):
        return 10**18 if v > 0 else -(10**18)
    return int(round(v * scale))


def _coerce_raw(raw: object, scale: int) -> int:
    if isinstance(raw, bool):
        return int(raw) * scale
    if isinstance(raw, int):
        return raw
    return to_scaled(raw, scale)  # float / other: scaled, NaN-safe


# ---------------------------------------------------------------- kernel

class Kernel:
    """One standardized physical-AI kernel instance.

    tick(frame) -> Command, with the proved contract:
      |command| <= limit_f  and  |command - previous| <= slew,
    for any predictor/controller/shield, and stale frames fall back
    toward zero instead of acting on old data.
    """

    def __init__(self, config: Config = Config(),
                 predict: Optional[Predictor] = None,
                 control: Optional[Controller] = None,
                 shield_ok: Optional[ShieldPredicate] = None,
                 brake_sign: int = 0):
        if brake_sign not in (-1, 0, 1):
            raise ValueError("brake_sign must be -1, 0 or 1")
        self.cfg = config
        self.predict = predict or (lambda f: f)          # identity predictor
        self.control = control or (lambda f: 0)          # zero controller
        self.shield_ok = shield_ok or (lambda u: True)   # accept first candidate
        self.brake_sign = brake_sign
        self._prev = 0
        self._last_stamp: Optional[int] = None
        self.ticks = 0
        self.stale_ticks = 0

    @property
    def previous(self) -> int:
        return self._prev

    def tick(self, frame: SensorFrame,
             now_ns: Optional[int] = None) -> Command:
        cfg = self.cfg
        now = time.monotonic_ns() if now_ns is None else now_ns
        clean = sanitize(cfg.sensor_bound, frame)
        try:
            predicted = self.predict(clean)
            if not isinstance(predicted, SensorFrame):
                predicted = clean
            else:
                predicted = sanitize(cfg.sensor_bound, predicted)
        except Exception:
            predicted = clean
        try:
            raw = _coerce_raw(self.control(predicted), cfg.scale)
        except Exception:
            raw = 0
        guarded = shielded(cfg.limit_f, raw, self.brake_sign, self.shield_ok)
        age = now - frame.stamp_ns
        stale = cfg.max_age_ns < age
        chosen = watchdog(age, cfg.max_age_ns, 0, guarded)
        value = rate_limit(self._prev, cfg.slew, chosen)
        # Contract (proved in Lean; asserted here as a runtime guard).
        assert -cfg.limit_f <= value <= cfg.limit_f
        assert -cfg.slew <= value - self._prev <= cfg.slew
        cmd = Command(stamp_ns=now, value=value, scale=cfg.scale,
                      stale=stale, shielded=(guarded != decode(cfg.limit_f, raw)))
        self._prev = value
        self._last_stamp = frame.stamp_ns
        self.ticks += 1
        self.stale_ticks += int(stale)
        return cmd

    def reset(self) -> None:
        self._prev = 0
        self._last_stamp = None
        self.ticks = 0
        self.stale_ticks = 0


# ------------------------------------------------- reference components
# Small, dependency-free examples of the two pluggable slots. Real
# systems plug in a learned predictor (e.g. TAKEO-UHA) and their own
# controller; conformance does not depend on these.

class ExtrapolationPredictor:
    """Predicts the next frame by linear extrapolation of the last two
    sanitized frames (per channel). Stateful; first frame passes through."""

    def __init__(self):
        self._prev: Optional[SensorFrame] = None

    def __call__(self, frame: SensorFrame) -> SensorFrame:
        prev, self._prev = self._prev, frame
        if prev is None or len(prev.channels) != len(frame.channels):
            return frame
        return SensorFrame(frame.stamp_ns, tuple(
            2 * c - p for c, p in zip(frame.channels, prev.channels)))


def pd_controller(kp: float, kd: float, scale: int = 1000,
                  pos_index: int = 0, vel_index: int = 1) -> Controller:
    """Reference PD controller: raw = -(kp*pos + kd*vel), scaled units.
    Channels are scaled integers, so gains apply directly."""
    def control(frame: SensorFrame) -> int:
        ch = frame.channels
        pos = ch[pos_index] if len(ch) > pos_index else 0
        vel = ch[vel_index] if len(ch) > vel_index else 0
        return int(round(-(kp * pos + kd * vel)))
    return control


if __name__ == "__main__":
    k = Kernel(control=pd_controller(2.0, 0.5))
    frame = SensorFrame.from_floats([0.5, 0.0])
    print(k.tick(frame))
