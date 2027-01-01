#!/usr/bin/env python3
"""
GlobalSatUni AI — Complete All-Satellite Communication × All-Finance × Open-Weight AI
License: Apache-2.0 (zero external dependencies, Python 3 stdlib only)

Implements the exact 64-bit wire frame & verified ledger invariants of
`GlobalSatUniDigital.lean` paired with an open-weight neural risk/anomaly gate
(`RiskMLP`) that screens every transaction and satellite-link snapshot BEFORE
it reaches the conservation-enforcing kernel.

64-bit Wire Frame Layout (`TxFrame64`):
  [63:60] gates    (4 bits: allSat, parity, auth, liveTTL)
  [59:58] opcode   (2 bits: 00=mint, 01=burn, 10=pay, 11=settle)
  [57:54] src      (4 bits: account 0..15)
  [53:50] dst      (4 bits: account 0..15)
  [49:34] amount   (16 bits: cash amount or asset qty)
  [33:18] extra    (16 bits: fee for pay, clearPrice for settle)
  [17:2]  nonce    (16 bits: sender nonce)
  [1:0]   reserved (2 bits)

Usage:
  python3 global_sat_finance_ai.py train --out global_sat_finance_ai_weights.json
  python3 global_sat_finance_ai.py demo --weights global_sat_finance_ai_weights.json
  python3 global_sat_finance_ai.py verify --weights global_sat_finance_ai_weights.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import sys
from dataclasses import dataclass
from typing import Any, Dict, List, Sequence, Tuple

SCHEMA_VERSION = "globalsat-uni-ai-v1"
LICENSE = "Apache-2.0"

# 4-bit communication gate mask (matches GlobalSatUniDigital.lean)
BIT_ALL_SAT = 0b0001
BIT_PARITY = 0b0010
BIT_AUTH = 0b0100
BIT_LIVE_TTL = 0b1000
ALL_GATES_MASK = BIT_ALL_SAT | BIT_PARITY | BIT_AUTH | BIT_LIVE_TTL

# 2-bit opcodes
OP_MINT = 0b00
OP_BURN = 0b01
OP_PAY = 0b10
OP_SETTLE = 0b11


def gates_ok(mask: int) -> bool:
    return (mask & ALL_GATES_MASK) == ALL_GATES_MASK


@dataclass(frozen=True)
class DecodedFrame:
    gates: int
    opcode: int
    src: int
    dst: int
    amount: int
    extra: int
    nonce: int


def pack_frame(f: DecodedFrame) -> int:
    return (
        ((f.gates & 0xF) << 60)
        | ((f.opcode & 0x3) << 58)
        | ((f.src & 0xF) << 54)
        | ((f.dst & 0xF) << 50)
        | ((f.amount & 0xFFFF) << 34)
        | ((f.extra & 0xFFFF) << 18)
        | ((f.nonce & 0xFFFF) << 2)
    )


def unpack_frame(w: int) -> DecodedFrame:
    return DecodedFrame(
        gates=(w >> 60) & 0xF,
        opcode=(w >> 58) & 0x3,
        src=(w >> 54) & 0xF,
        dst=(w >> 50) & 0xF,
        amount=(w >> 34) & 0xFFFF,
        extra=(w >> 18) & 0xFFFF,
        nonce=(w >> 2) & 0xFFFF,
    )


@dataclass
class LinkTelemetry:
    elev_deg: float       # Satellite elevation (0..90)
    doppler_khz: float    # |Doppler shift| in kHz
    snr_db: float         # SNR margin in dB


class UniLedger:
    """Verified accounting kernel enforcing exact monetary & asset conservation."""

    def __init__(self, n: int = 16, issuer: int = 0, treasury: int = 3, tx_limit: int = 1000) -> None:
        self.n = n
        self.cash = [0] * n
        self.asset = [0] * n
        self.nonces = [0] * n
        self.issuer = issuer
        self.treasury = treasury
        self.total_issued = 0
        self.total_burned = 0
        self.tx_limit = tx_limit

    def total_cash(self) -> int:
        return sum(self.cash)

    def total_asset(self) -> int:
        return sum(self.asset)

    def check_monetary_invariant(self) -> bool:
        return self.total_cash() + self.total_burned == self.total_issued

    def execute_frame(self, w: int) -> Tuple[bool, str]:
        f = unpack_frame(w)
        if not gates_ok(f.gates):
            return False, "rejected:comm_gate"
        src, dst, amt, ext, nnc = f.src, f.dst, f.amount, f.extra, f.nonce
        if src >= self.n or dst >= self.n:
            return False, "rejected:account_oob"

        if f.opcode == OP_MINT:
            if src == self.issuer and nnc == self.nonces[src]:
                self.cash[self.issuer] += amt
                self.nonces[src] += 1
                self.total_issued += amt
                return True, "accepted:mint"
            return False, "rejected:mint_auth_or_nonce"

        if f.opcode == OP_BURN:
            if src == self.issuer and nnc == self.nonces[src] and amt <= self.cash[self.issuer]:
                self.cash[self.issuer] -= amt
                self.nonces[src] += 1
                self.total_burned += amt
                return True, "accepted:burn"
            return False, "rejected:burn_rule"

        if f.opcode == OP_PAY:
            if (
                src != dst
                and ext <= amt
                and amt <= self.tx_limit
                and nnc == self.nonces[src]
                and amt <= self.cash[src]
            ):
                self.cash[src] -= amt
                self.cash[dst] += amt - ext
                self.cash[self.treasury] += ext
                self.nonces[src] += 1
                return True, "accepted:pay"
            return False, "rejected:pay_rule"

        # OP_SETTLE (DvP: buyer=src pays amt*ext cash, seller=dst transfers amt asset)
        cost = amt * ext
        if (
            src != dst
            and amt > 0
            and nnc == self.nonces[src]
            and cost <= self.cash[src]
            and amt <= self.asset[dst]
        ):
            self.cash[src] -= cost
            self.cash[dst] += cost
            self.asset[dst] -= amt
            self.asset[src] += amt
            self.nonces[src] += 1
            return True, "accepted:settle"
        return False, "rejected:settle_rule"


def _sigmoid(x: float) -> float:
    if x >= 0:
        z = math.exp(-min(x, 60.0))
        return 1.0 / (1.0 + z)
    z = math.exp(max(x, -60.0))
    return z / (1.0 + z)


def _canonical_hash(payload: Dict[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


class RiskMLP:
    """Open-weight neural risk & anomaly classifier (pure Python + Adam)."""

    def __init__(self, layers: Sequence[int] = (6, 12, 8, 1), seed: int = 42) -> None:
        self.layers = list(layers)
        rng = random.Random(seed)
        self.weights: List[List[List[float]]] = []
        self.biases: List[List[float]] = []
        for d_in, d_out in zip(self.layers[:-1], self.layers[1:]):
            scale = math.sqrt(2.0 / (d_in + d_out))
            self.weights.append(
                [[rng.uniform(-scale, scale) for _ in range(d_in)] for _ in range(d_out)]
            )
            self.biases.append([0.0 for _ in range(d_out)])

    def forward(self, x: Sequence[float]) -> List[List[float]]:
        acts: List[List[float]] = [list(x)]
        a = list(x)
        last = len(self.weights) - 1
        for idx, (W, b) in enumerate(zip(self.weights, self.biases)):
            z = [sum(W[i][j] * a[j] for j in range(len(a))) + b[i] for i in range(len(W))]
            a = [_sigmoid(v) for v in z] if idx == last else [math.tanh(v) for v in z]
            acts.append(a)
        return acts

    def risk_score(self, x: Sequence[float]) -> float:
        return self.forward(x)[-1][0]

    def fit(self, xs: Sequence[Sequence[float]], ys: Sequence[float], epochs: int = 350, lr: float = 0.03) -> float:
        mW = [[[0.0] * len(r) for r in W] for W in self.weights]
        vW = [[[0.0] * len(r) for r in W] for W in self.weights]
        mb = [[0.0] * len(b) for b in self.biases]
        vb = [[0.0] * len(b) for b in self.biases]
        n = len(xs)
        final_loss = 0.0

        for ep in range(1, epochs + 1):
            gW = [[[0.0] * len(r) for r in W] for W in self.weights]
            gb = [[0.0] * len(b) for b in self.biases]
            loss_sum = 0.0

            for x, y in zip(xs, ys):
                acts = self.forward(x)
                p = min(max(acts[-1][0], 1e-7), 1.0 - 1e-7)
                loss_sum += -(y * math.log(p) + (1.0 - y) * math.log(1.0 - p)) / n
                # BCE + sigmoid derivative simplifies to (p - y) / n
                delta = [(p - y) / n]

                for l in range(len(self.weights) - 1, -1, -1):
                    W = self.weights[l]
                    a_prev = acts[l]
                    for i in range(len(W)):
                        gb[l][i] += delta[i]
                        for j in range(len(a_prev)):
                            gW[l][i][j] += delta[i] * a_prev[j]
                    if l > 0:
                        a_h = acts[l]
                        new_delta = [0.0] * len(a_prev)
                        for j in range(len(a_prev)):
                            s = sum(W[i][j] * delta[i] for i in range(len(W)))
                            new_delta[j] = s * (1.0 - a_h[j] * a_h[j])
                        delta = new_delta

            final_loss = loss_sum
            b1c, b2c = 1.0 - 0.9 ** ep, 1.0 - 0.999 ** ep
            for l in range(len(self.weights)):
                for i in range(len(self.weights[l])):
                    mb[l][i] = 0.9 * mb[l][i] + 0.1 * gb[l][i]
                    vb[l][i] = 0.999 * vb[l][i] + 0.001 * gb[l][i] ** 2
                    self.biases[l][i] -= lr * (mb[l][i] / b1c) / (math.sqrt(vb[l][i] / b2c) + 1e-8)
                    for j in range(len(self.weights[l][i])):
                        mW[l][i][j] = 0.9 * mW[l][i][j] + 0.1 * gW[l][i][j]
                        vW[l][i][j] = 0.999 * vW[l][i][j] + 0.001 * gW[l][i][j] ** 2
                        self.weights[l][i][j] -= lr * (mW[l][i][j] / b1c) / (math.sqrt(vW[l][i][j] / b2c) + 1e-8)
        return final_loss

    def to_dict(self) -> Dict[str, Any]:
        return {"layers": self.layers, "weights": self.weights, "biases": self.biases}

    @classmethod
    def from_dict(cls, d: Dict[str, Any]) -> "RiskMLP":
        net = cls(d["layers"], seed=0)
        net.weights = d["weights"]
        net.biases = d["biases"]
        return net


def extract_features(f: DecodedFrame, tel: LinkTelemetry, tx_limit: int = 1000) -> List[float]:
    amt_ratio = min(f.amount / max(1.0, float(tx_limit)), 2.0)
    fee_ratio = (f.extra / max(1.0, float(f.amount))) if f.opcode == OP_PAY else 0.0
    gate_frac = bin(f.gates & ALL_GATES_MASK).count("1") / 4.0
    elev_norm = min(max(tel.elev_deg / 90.0, 0.0), 1.0)
    dopp_norm = min(abs(tel.doppler_khz) / 50.0, 1.5)
    snr_norm = min(max((tel.snr_db + 5.0) / 25.0, 0.0), 1.5)
    return [amt_ratio, fee_ratio, gate_frac, elev_norm, dopp_norm, snr_norm]


def train_checkpoint(samples: int = 240, epochs: int = 350, seed: int = 42) -> Dict[str, Any]:
    rng = random.Random(seed)
    xs: List[List[float]] = []
    ys: List[float] = []
    for _ in range(samples):
        risky = rng.random() < 0.45
        if risky:
            amt = rng.randint(850, 1500)
            fee = rng.randint(0, max(1, int(amt * 0.4)))
            gates = ALL_GATES_MASK if rng.random() < 0.4 else (ALL_GATES_MASK & ~(1 << rng.randint(0, 3)))
            elev = rng.uniform(2.0, 22.0)
            dopp = rng.uniform(25.0, 60.0)
            snr = rng.uniform(-3.0, 6.0)
            label = 1.0
        else:
            amt = rng.randint(10, 600)
            fee = rng.randint(0, max(1, int(amt * 0.03)))
            gates = ALL_GATES_MASK
            elev = rng.uniform(28.0, 88.0)
            dopp = rng.uniform(0.0, 20.0)
            snr = rng.uniform(8.0, 22.0)
            label = 0.0
        f = DecodedFrame(gates, OP_PAY, 1, 2, amt, fee, 0)
        xs.append(extract_features(f, LinkTelemetry(elev, dopp, snr)))
        ys.append(label)

    model = RiskMLP((6, 12, 8, 1), seed=seed)
    loss = model.fit(xs, ys, epochs=epochs, lr=0.03)
    correct = sum(1 for x, y in zip(xs, ys) if (model.risk_score(x) >= 0.5) == (y >= 0.5))
    acc = correct / len(xs)

    ckpt: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "model_id": "globalsat-uni-risk-ai",
        "license": LICENSE,
        "kernel_spec": "GlobalSatUniDigital.lean (TxFrame64, GateMask, conservation invariant)",
        "risk_threshold": 0.65,
        "weights": model.to_dict(),
        "metrics": {
            "train_samples": samples,
            "train_bce_loss": loss,
            "train_accuracy": acc,
        },
    }
    ckpt["sha256"] = _canonical_hash(ckpt)
    return ckpt


def load_checkpoint(path: str) -> Dict[str, Any]:
    with open(path, encoding="utf-8") as f:
        ckpt = json.load(f)
    if ckpt.get("sha256") != _canonical_hash(ckpt):
        raise ValueError("SHA-256 チェックサム不一致")
    return ckpt


def run_guarded(
    led: UniLedger,
    model: RiskMLP,
    w: int,
    tel: LinkTelemetry,
    threshold: float = 0.65,
) -> Dict[str, Any]:
    f = unpack_frame(w)
    score = model.risk_score(extract_features(f, tel, led.tx_limit))
    if score >= threshold:
        return {"accepted": False, "reason": "quarantined:ai_risk", "risk_score": score}
    ok, reason = led.execute_frame(w)
    return {"accepted": ok, "reason": reason, "risk_score": score}


def run_demo(ckpt: Dict[str, Any]) -> Dict[str, Any]:
    model = RiskMLP.from_dict(ckpt["weights"])
    thr = float(ckpt["risk_threshold"])
    led = UniLedger(n=16, issuer=0, treasury=3, tx_limit=1000)
    led.asset[2] = 10
    initial_asset = led.total_asset()

    good_tel = LinkTelemetry(elev_deg=52.0, doppler_khz=9.0, snr_db=15.0)
    bad_tel = LinkTelemetry(elev_deg=6.0, doppler_khz=44.0, snr_db=1.0)

    steps = [
        ("mint_1000", pack_frame(DecodedFrame(ALL_GATES_MASK, OP_MINT, 0, 0, 1000, 0, 0)), good_tel, True),
        ("pay_alice_800", pack_frame(DecodedFrame(ALL_GATES_MASK, OP_PAY, 0, 1, 800, 10, 1)), good_tel, False),
        ("settle_dvp_5x100", pack_frame(DecodedFrame(ALL_GATES_MASK, OP_SETTLE, 1, 2, 5, 100, 0)), good_tel, False),
        ("suspicious_high_fee_low_elev", pack_frame(DecodedFrame(ALL_GATES_MASK, OP_PAY, 1, 2, 950, 350, 1)), bad_tel, False),
        ("legacy_cable_blocked", pack_frame(DecodedFrame(ALL_GATES_MASK & ~BIT_ALL_SAT, OP_PAY, 1, 2, 50, 1, 1)), good_tel, False),
        ("burn_50", pack_frame(DecodedFrame(ALL_GATES_MASK, OP_BURN, 0, 0, 50, 0, 2)), good_tel, True),
    ]

    log = []
    for name, frame, tel, trusted_issuer_op in steps:
        if trusted_issuer_op:
            ok, reason = led.execute_frame(frame)
            log.append({"step": name, "accepted": ok, "reason": reason, "risk_score": 0.0})
        else:
            res = run_guarded(led, model, frame, tel, thr)
            log.append({"step": name, **res})

    return {
        "log": log,
        "final_cash": {"issuer": led.cash[0], "alice": led.cash[1], "bob": led.cash[2], "treasury": led.cash[3]},
        "final_asset": {"alice": led.asset[1], "bob": led.asset[2]},
        "monetary_invariant_ok": led.check_monetary_invariant(),
        "asset_invariant_ok": led.total_asset() == initial_asset,
        "total_issued": led.total_issued,
        "total_burned": led.total_burned,
        "total_cash": led.total_cash(),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="GlobalSatUni AI (All-Satellite × All-Finance × Open-Weight AI)")
    sub = parser.add_subparsers(dest="cmd")

    tr = sub.add_parser("train", help="AIリスクモデルを学習して保存")
    tr.add_argument("--out", default="global_sat_finance_ai_weights.json")
    tr.add_argument("--epochs", type=int, default=350)
    tr.add_argument("--seed", type=int, default=42)

    dm = sub.add_parser("demo", help="全衛星×全金融×AIのエンドツーエンド実演")
    dm.add_argument("--weights", default="global_sat_finance_ai_weights.json")

    vf = sub.add_parser("verify", help="フレーム往復・不変条件・SHA-256検証")
    vf.add_argument("--weights", default="global_sat_finance_ai_weights.json")

    args = parser.parse_args(argv)
    if args.cmd in (None, "train"):
        out = args.out if args.cmd else "global_sat_finance_ai_weights.json"
        epochs = args.epochs if args.cmd else 350
        seed = args.seed if args.cmd else 42
        ckpt = train_checkpoint(epochs=epochs, seed=seed)
        with open(out, "w", encoding="utf-8") as f:
            json.dump(ckpt, f, ensure_ascii=False, indent=2)
        print(json.dumps({"saved": out, "sha256": ckpt["sha256"], "metrics": ckpt["metrics"]}, ensure_ascii=False, indent=2))
        return 0

    ckpt = load_checkpoint(args.weights)
    if args.cmd == "demo":
        print(json.dumps(run_demo(ckpt), ensure_ascii=False, indent=2))
        return 0

    # verify
    rng = random.Random(7)
    roundtrip_ok = True
    for _ in range(500):
        f = DecodedFrame(
            rng.randint(0, 15), rng.randint(0, 3), rng.randint(0, 15),
            rng.randint(0, 15), rng.randint(0, 65535), rng.randint(0, 65535), rng.randint(0, 65535)
        )
        if unpack_frame(pack_frame(f)) != f:
            roundtrip_ok = False
            break
    demo_res = run_demo(ckpt)
    ok = roundtrip_ok and demo_res["monetary_invariant_ok"] and demo_res["asset_invariant_ok"]
    print(json.dumps({
        "checksum_valid": True,
        "wire_frame_roundtrip_500": roundtrip_ok,
        "monetary_invariant_ok": demo_res["monetary_invariant_ok"],
        "asset_invariant_ok": demo_res["asset_invariant_ok"],
        "pass": ok,
    }, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())