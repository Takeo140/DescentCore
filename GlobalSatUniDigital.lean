/-
  Global All-Satellite Communication × All-Finance — Digital Wire Version
  (`GlobalSatUniDigital`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Packs every unified communication + finance transaction into a fixed-width
  64-bit digital wire frame (`BitVec 64`), executes directly from raw bits,
  and tracks live system health via a 4-bit status mask (`BitVec 4`).

  64-bit Wire Frame Layout (`TxFrame64`):
    [63:60] gates    (4 bits: allSat, parity, auth, liveTTL)
    [59:58] opcode   (2 bits: 00=mint, 01=burn, 10=pay, 11=settle)
    [57:54] src      (4 bits: account id 0..15)
    [53:50] dst      (4 bits: account id 0..15)
    [49:34] amount   (16 bits: cash amount or asset qty)
    [33:18] extra    (16 bits: fee for pay, clearPrice for settle)
    [17:2]  nonce    (16 bits: sender nonce)
    [1:0]   reserved (2 bits)
-/

namespace GlobalSatUniDigital

/-! ## Wire Frame & Opcode Encoding -/

abbrev GateMask := BitVec 4
def bitAllSat  : GateMask := 0b0001#4
def bitParity  : GateMask := 0b0010#4
def bitAuth    : GateMask := 0b0100#4
def bitLiveTTL : GateMask := 0b1000#4
def allGatesMask : GateMask := bitAllSat ||| bitParity ||| bitAuth ||| bitLiveTTL

def gatesOK (g : GateMask) : Bool :=
  (g &&& allGatesMask) == allGatesMask

abbrev OpCode := BitVec 2
def opMint   : OpCode := 0b00#2
def opBurn   : OpCode := 0b01#2
def opPay    : OpCode := 0b10#2
def opSettle : OpCode := 0b11#2

abbrev TxFrame64 := BitVec 64

structure DecodedFrame where
  gates  : GateMask
  opcode : OpCode
  src    : BitVec 4
  dst    : BitVec 4
  amount : BitVec 16
  extra  : BitVec 16
  nonce  : BitVec 16
  deriving Repr, DecidableEq, Inhabited

def packFrame (f : DecodedFrame) : TxFrame64 :=
  (f.gates.zeroExtend 64  <<< 60) |||
  (f.opcode.zeroExtend 64 <<< 58) |||
  (f.src.zeroExtend 64    <<< 54) |||
  (f.dst.zeroExtend 64    <<< 50) |||
  (f.amount.zeroExtend 64 <<< 34) |||
  (f.extra.zeroExtend 64  <<< 18) |||
  (f.nonce.zeroExtend 64  <<< 2)

def unpackFrame (w : TxFrame64) : DecodedFrame :=
  { gates  := (w >>> 60).truncate 4
    opcode := (w >>> 58).truncate 2
    src    := (w >>> 54).truncate 4
    dst    := (w >>> 50).truncate 4
    amount := (w >>> 34).truncate 16
    extra  := (w >>> 18).truncate 16
    nonce  := (w >>> 2).truncate 16 }

/-- 4-bit live health status mask. -/
abbrev StatusMask := BitVec 4
def bitMonetaryOK : StatusMask := 0b0001#4
def bitAssetOK    : StatusMask := 0b0010#4
def bitSatGateOK  : StatusMask := 0b0100#4
def bitLastTxOK   : StatusMask := 0b1000#4
def healthyMask   : StatusMask := bitMonetaryOK ||| bitAssetOK ||| bitSatGateOK ||| bitLastTxOK

/-! ## Digital Ledger (16 Accounts: `Fin 16`) -/

abbrev Acct := Fin 16

structure DigitalState where
  cash        : Acct → Nat
  asset       : Acct → Nat
  nonces      : Acct → Nat
  issuer      : Acct
  treasury    : Acct
  totalIssued : Nat
  totalBurned : Nat
  txLimit     : Nat
  lastMask    : StatusMask

def sumList (xs : List Acct) (f : Acct → Nat) : Nat :=
  match xs with
  | [] => 0
  | i :: rest => f i + sumList rest f

def totalSupply (f : Acct → Nat) : Nat :=
  sumList (List.finRange 16) f

def updateAdd (f : Acct → Nat) (k : Acct) (amt : Nat) : Acct → Nat :=
  fun i => if i = k then f i + amt else f i

def updateSub (f : Acct → Nat) (k : Acct) (amt : Nat) : Acct → Nat :=
  fun i => if i = k then f i - amt else f i

def transferQty (f : Acct → Nat) (src dst : Acct) (amt : Nat) : Acct → Nat :=
  updateAdd (updateSub f src amt) dst amt

def bv4ToAcct (b : BitVec 4) : Acct :=
  ⟨b.toNat, b.isLt⟩

def computeStatus (st : DigitalState) (expectedAsset : Nat)
    (gateOK lastOK : Bool) : StatusMask :=
  (if decide (totalSupply st.cash + st.totalBurned = st.totalIssued) then bitMonetaryOK else 0#4) |||
  (if decide (totalSupply st.asset = expectedAsset)                  then bitAssetOK    else 0#4) |||
  (if gateOK                                                         then bitSatGateOK  else 0#4) |||
  (if lastOK                                                         then bitLastTxOK   else 0#4)

/-- Execute a raw 64-bit wire frame directly against the digital ledger. -/
def executeFrame (st : DigitalState) (w : TxFrame64) : DigitalState × Bool :=
  let f := unpackFrame w
  if !gatesOK f.gates then
    (st, false)
  else
    let src := bv4ToAcct f.src
    let dst := bv4ToAcct f.dst
    let amt := f.amount.toNat
    let ext := f.extra.toNat
    let nnc := f.nonce.toNat
    if f.opcode == opMint then
      if src = st.issuer && decide (nnc = st.nonces src) then
        ({ st with
           cash        := updateAdd st.cash st.issuer amt
           nonces      := updateAdd st.nonces src 1
           totalIssued := st.totalIssued + amt }, true)
      else (st, false)
    else if f.opcode == opBurn then
      if src = st.issuer && decide (nnc = st.nonces src) && decide (amt ≤ st.cash st.issuer) then
        ({ st with
           cash        := updateSub st.cash st.issuer amt
           nonces      := updateAdd st.nonces src 1
           totalBurned := st.totalBurned + amt }, true)
      else (st, false)
    else if f.opcode == opPay then
      if decide (src ≠ dst) && decide (ext ≤ amt) && decide (amt ≤ st.txLimit) &&
         decide (nnc = st.nonces src) && decide (amt ≤ st.cash src) then
        let c1 := updateSub st.cash src amt
        let c2 := updateAdd c1 dst (amt - ext)
        let c3 := updateAdd c2 st.treasury ext
        ({ st with
           cash   := c3
           nonces := updateAdd st.nonces src 1 }, true)
      else (st, false)
    else
      -- opSettle (DvP: buyer=src pays amt*ext cash, seller=dst transfers amt asset)
      let cost := amt * ext
      if decide (src ≠ dst) && decide (0 < amt) &&
         decide (nnc = st.nonces src) &&
         decide (cost ≤ st.cash src) &&
         decide (amt ≤ st.asset dst) then
        ({ st with
           cash   := transferQty st.cash src dst cost
           asset  := transferQty st.asset dst src amt
           nonces := updateAdd st.nonces src 1 }, true)
      else (st, false)

/-! ## Core Theorems (Lean 4 Core Only, Zero `sorry`) -/

/-- Exact 64-bit wire-frame roundtrip: `unpackFrame (packFrame f) = f`. -/
theorem pack_unpack_frame (f : DecodedFrame) :
    unpackFrame (packFrame f) = f := by
  cases f
  simp only [unpackFrame, packFrame]
  congr 1 <;> bv_decide

/-- Any raw 64-bit frame failing the satellite communication gates is strictly rejected. -/
theorem bad_gate_frame_rejected (st : DigitalState) (w : TxFrame64)
    (hbad : gatesOK (unpackFrame w).gates = false) :
    executeFrame st w = (st, false) := by
  unfold executeFrame
  simp [hbad]

lemma sumList_update_eq (xs : List Acct) (f : Acct → Nat)
    (k : Acct) (v : Nat) (hnd : xs.Nodup) (hk : k ∈ xs) :
    sumList xs (fun i => if i = k then v else f i) + f k = sumList xs f + v := by
  induction xs with
  | nil => cases hk
  | cons x rest ih =>
      simp only [List.nodup_cons] at hnd
      obtain ⟨hxnot, hrest_nd⟩ := hnd
      simp only [sumList]
      by_cases hxk : x = k
      · subst hxk
        have hsame : sumList rest (fun i => if i = x then v else f i) = sumList rest f := by
          clear ih hk hrest_nd
          induction rest with
          | nil => rfl
          | cons y ys ihy =>
              have hxy : x ≠ y := fun h => hxnot (by simp [h])
              have hrest_not : x ∉ ys := fun h => hxnot (List.mem_cons_of_mem _ h)
              simp [sumList, Ne.symm hxy, ihy hrest_not]
        simp only [↓reduceIte, hsame]
        omega
      · have hkin : k ∈ rest := by
          cases List.mem_cons.mp hk with
          | inl h => exact absurd h.symm hxk
          | inr h => exact h
        have hih := ih hrest_nd hkin
        simp only [hxk, ↓reduceIte]
        omega

theorem totalSupply_updateAdd (f : Acct → Nat) (k : Acct) (amt : Nat) :
    totalSupply (updateAdd f k amt) = totalSupply f + amt := by
  unfold totalSupply updateAdd
  have h := sumList_update_eq (List.finRange 16) f k (f k + amt)
    (List.nodup_finRange 16) (List.mem_finRange k)
  omega

theorem totalSupply_updateSub (f : Acct → Nat) (k : Acct) (amt : Nat) (hle : amt ≤ f k) :
    totalSupply (updateSub f k amt) + amt = totalSupply f := by
  unfold totalSupply updateSub
  have h := sumList_update_eq (List.finRange 16) f k (f k - amt)
    (List.nodup_finRange 16) (List.mem_finRange k)
  omega

theorem totalSupply_transferQty (f : Acct → Nat) (src dst : Acct) (amt : Nat)
    (hle : amt ≤ f src) :
    totalSupply (transferQty f src dst amt) = totalSupply f := by
  unfold transferQty
  have h1 := totalSupply_updateAdd (updateSub f src amt) dst amt
  have h2 := totalSupply_updateSub f src amt hle
  omega

/-- **Master Monetary Invariant** for raw 64-bit wire-frame execution. -/
theorem executeFrame_monetary_invariant (st : DigitalState) (w : TxFrame64)
    (hinv : totalSupply st.cash + st.totalBurned = st.totalIssued) :
    let st' := (executeFrame st w).1
    totalSupply st'.cash + st'.totalBurned = st'.totalIssued := by
  unfold executeFrame
  dsimp only
  split
  · exact hinv
  · split
    · split
      · simp only [totalSupply_updateAdd]; omega
      · exact hinv
    · split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hs := totalSupply_updateSub st.cash st.issuer _ h.2
        omega
      · exact hinv
    · split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hfee := h.1.1.1.2
        have hbal := h.2
        have hs1 := totalSupply_updateSub st.cash _ _ hbal
        have hs2 := totalSupply_updateAdd _ _ _
        have hs3 := totalSupply_updateAdd _ _ _
        omega
      · exact hinv
    · split
      · next h =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have htr := totalSupply_transferQty st.cash _ _ _ h.1.2
        omega
      · exact hinv

/-! ## Concrete Verified 64-Bit Frame Execution -/

def issuerId   : Acct := ⟨0, by decide⟩
def alice      : Acct := ⟨1, by decide⟩
def bob        : Acct := ⟨2, by decide⟩
def treasuryId : Acct := ⟨3, by decide⟩

def genesis : DigitalState :=
  { cash        := fun _ => 0
    asset       := fun i => if i.val = 2 then 10 else 0
    nonces      := fun _ => 0
    issuer      := issuerId
    treasury    := treasuryId
    totalIssued := 0
    totalBurned := 0
    txLimit     := 1000
    lastMask    := bitMonetaryOK ||| bitAssetOK }

def fMint : TxFrame64 :=
  packFrame { gates := allGatesMask, opcode := opMint, src := 0#4, dst := 0#4,
              amount := 1000#16, extra := 0#16, nonce := 0#16 }

def fPay : TxFrame64 :=
  packFrame { gates := allGatesMask, opcode := opPay, src := 0#4, dst := 1#4,
              amount := 800#16, extra := 10#16, nonce := 1#16 }

def fSettle : TxFrame64 :=
  packFrame { gates := allGatesMask, opcode := opSettle, src := 1#4, dst := 2#4,
              amount := 5#16, extra := 100#16, nonce := 0#16 }

def fBurn : TxFrame64 :=
  packFrame { gates := allGatesMask, opcode := opBurn, src := 0#4, dst := 0#4,
              amount := 50#16, extra := 0#16, nonce := 2#16 }

def runFrames (st : DigitalState) (ws : List TxFrame64) : DigitalState :=
  ws.foldl (fun s w => (executeFrame s w).1) st

theorem sample_wire_lifecycle_verified :
    let s := runFrames genesis [fMint, fPay, fSettle, fBurn]
    s.cash issuerId = 150 ∧
    s.cash alice = 290 ∧
    s.cash bob = 500 ∧
    s.cash treasuryId = 10 ∧
    s.asset alice = 5 ∧
    s.asset bob = 5 ∧
    totalSupply s.cash + s.totalBurned = s.totalIssued ∧
    totalSupply s.asset = 10 := by
  decide

end GlobalSatUniDigital
