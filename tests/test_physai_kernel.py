"""Conformance tests for the Physical AI Kernel reference implementation.

Run:  python3 -m unittest discover -s tests -v
These tests check the same contract PhysAIKernel.lean proves:
bounds, slew, watchdog fallback, sanitize, totality under hostile
predictor/controller outputs.
"""
import math
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from physai_kernel import (Config, Kernel, SensorFrame,
                           ExtrapolationPredictor, pd_controller,
                           sat, sanitize, decode, shielded, watchdog,
                           rate_limit)

CFG = Config(limit_f=10_000, slew=2_000, sensor_bound=100_000,
             max_age_ns=50_000_000)


class TestPrimitives(unittest.TestCase):
    def test_sat(self):
        self.assertEqual(sat(-5, 5, 99), 5)
        self.assertEqual(sat(-5, 5, -99), -5)
        self.assertEqual(sat(-5, 5, 3), 3)

    def test_sanitize_bounds_all_channels(self):
        f = SensorFrame(123, (10**12, -10**12, 7))
        c = sanitize(CFG.sensor_bound, f)
        self.assertEqual(c.stamp_ns, 123)
        self.assertTrue(all(-CFG.sensor_bound <= v <= CFG.sensor_bound
                            for v in c.channels))

    def test_decode_total_bounded(self):
        for raw in (0, 1, -1, 10**18, -10**18):
            self.assertTrue(-CFG.limit_f <= decode(CFG.limit_f, raw) <= CFG.limit_f)

    def test_shielded_any_predicate(self):
        for ok in (lambda u: True, lambda u: False, lambda u: u == 0):
            for s in (-1, 0, 1):
                v = shielded(CFG.limit_f, 10**12, s, ok)
                self.assertTrue(-CFG.limit_f <= v <= CFG.limit_f)

    def test_watchdog(self):
        self.assertEqual(watchdog(60, 50, 0, 999), 0)    # stale -> fallback
        self.assertEqual(watchdog(50, 50, 0, 999), 999)  # fresh -> raw

    def test_rate_limit_step_and_bounds(self):
        rng = random.Random(1)
        for _ in range(2000):
            prev = rng.randint(-CFG.limit_f, CFG.limit_f)
            target = rng.randint(-CFG.limit_f, CFG.limit_f)
            v = rate_limit(prev, CFG.slew, target)
            self.assertTrue(-CFG.slew <= v - prev <= CFG.slew)
            self.assertTrue(-CFG.limit_f <= v <= CFG.limit_f)
            self.assertTrue(min(prev, target) <= v <= max(prev, target))


class TestKernelContract(unittest.TestCase):
    def test_hostile_controller_cannot_break_contract(self):
        outputs = [10**18, -10**18, float("nan"), float("inf"),
                   float("-inf"), "junk", None, 3.7, -2.5]
        it = iter(outputs * 20)
        k = Kernel(CFG, control=lambda f: next(it))
        prev = 0
        for i in range(len(outputs) * 20):
            cmd = k.tick(SensorFrame(i * 1_000_000, (10**12, -10**12)),
                         now_ns=i * 1_000_000)
            self.assertTrue(-CFG.limit_f <= cmd.value <= CFG.limit_f)
            self.assertTrue(-CFG.slew <= cmd.value - prev <= CFG.slew)
            prev = cmd.value

    def test_hostile_predictor_and_exceptions(self):
        def bad_predict(f):
            raise RuntimeError("boom")
        def bad_control(f):
            raise RuntimeError("boom")
        k = Kernel(CFG, predict=bad_predict, control=bad_control)
        cmd = k.tick(SensorFrame(0, (1, 2)), now_ns=0)
        self.assertEqual(cmd.value, 0)

    def test_stale_frame_falls_back_toward_zero(self):
        k = Kernel(CFG, control=lambda f: CFG.limit_f)
        fresh = k.tick(SensorFrame(0, (0, 0)), now_ns=0)
        self.assertGreater(fresh.value, 0)
        stale = k.tick(SensorFrame(0, (0, 0)),
                       now_ns=CFG.max_age_ns + 1)
        self.assertTrue(stale.stale)
        self.assertLess(stale.value, fresh.value)  # moving back to zero

    def test_random_fuzz_contract(self):
        rng = random.Random(42)
        k = Kernel(CFG,
                   predict=ExtrapolationPredictor(),
                   control=lambda f: rng.randint(-10**9, 10**9),
                   shield_ok=lambda u: rng.random() < 0.5,
                   brake_sign=1)
        prev = 0
        for i in range(3000):
            stamp = i * 10_000_000
            frame = SensorFrame(stamp, tuple(
                rng.randint(-10**9, 10**9) for _ in range(4)))
            cmd = k.tick(frame, now_ns=stamp + rng.choice([0, 10**9]))
            self.assertTrue(-CFG.limit_f <= cmd.value <= CFG.limit_f)
            self.assertTrue(-CFG.slew <= cmd.value - prev <= CFG.slew)
            prev = cmd.value


class TestPendulumDemo(unittest.TestCase):
    def test_pd_through_kernel_stabilizes_pendulum(self):
        # Simple pendulum, theta'' = -g/L sin(theta) + u ; dt = 10 ms.
        # Controller/predictor plug into the kernel; safety path active.
        dt, g_over_l = 0.01, 9.81
        theta, omega = 0.6, 0.0
        k = Kernel(Config(limit_f=20_000, slew=5_000),
                   predict=ExtrapolationPredictor(),
                   control=pd_controller(30.0, 6.0))
        energy0 = 0.5 * omega**2 + g_over_l * (1 - math.cos(theta))
        for i in range(500):
            frame = SensorFrame.from_floats([theta, omega],
                                            stamp_ns=i * 10_000_000)
            cmd = k.tick(frame, now_ns=i * 10_000_000)
            omega += dt * (-g_over_l * math.sin(theta) + cmd.as_float)
            theta += dt * omega
        energy1 = 0.5 * omega**2 + g_over_l * (1 - math.cos(theta))
        self.assertLess(abs(theta), 0.05)
        self.assertLess(energy1, energy0 * 0.05)


if __name__ == "__main__":
    unittest.main()
