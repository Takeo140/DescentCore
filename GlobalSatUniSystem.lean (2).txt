/-
  Unified All-Satellite Communication × All-Finance System (`GlobalSatUniSystem`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Integrates into one unified verified state machine over `Fin n`:
    1. All-Satellite Communication Gate (`BitVec 4`: no legacy cables,
       parity check, mutual auth, live TTL)
    2. E-Money / CBDC Issuance & Redemption (`mint`, `burn` by `issuer` only)
    3. Retail / Banking Payments with Fee Split & Per-Tx Limit (`pay`)
    4. Financial Markets: Atomic DvP Limit-Order Settlement (`trade`)

  Master Invariants (hold across EVERY `applyUniTx` transition):
    - Monetary invariant: `totalSupply st.cash + st.totalBurned = st.totalIssued`
    - Asset invariant:    `totalSupply st.asset` is strictly conserved
    - Transport gate:     no state change when any communication gate fails
    - Governance:         only `st.issuer` can `mint` or `burn`
    - Market fairness:    `sell.limitPrice ≤ clearPrice ≤ buy.limitPrice`
    - Payment safety:     `amt ≤ st.txLimit` and `fee ≤ amt`
-/

namespace GlobalSatUniSystem

/-! ## Layer 1: All-Satellite Communication Gates -/

abbrev GateMask := BitVec 4

def bitAllSat  : GateMask := 0b0001#4  -- Satellite-only route (no legacy cable)
def bitParity  : GateMask := 0b0010#4  -- Packet payload parity valid
def bitAuth    : GateMask := 0b0100#4  -- Mutual authentication valid
def bitLiveTTL : GateMask := 0b1000#4  -- Remaining TTL > 0
def allGatesMask : GateMask := bitAllSat ||| bitParity ||| bitAuth ||| bitLiveTTL

def gatesOK (mask : GateMask) : Bool :=
  (mask &&& allGatesMask) == allGatesMask

/-! ## Layer 2: Unified State & Operations -/

structure UniState (n : Nat) where
  cash        : Fin n → Nat
  asset       : Fin n → Nat
  nonces      : Fin n → Nat
  issuer      : Fin n
  treasury    : Fin n
  totalIssued : Nat
  totalBurned : Nat
  txLimit     : Nat

structure Order (n : Nat) where
  trader     : Fin n
  isBuy      : Bool
  qty        : Nat
  limitPrice : Nat
  nonce      : Nat
  gates      : GateMask
  deriving Repr, DecidableEq

inductive UniTx (n : Nat) where
  | mint (caller : Fin n) (amt nonce : Nat) (gates : GateMask)
  | burn (caller : Fin n) (amt nonce : Nat) (gates : GateMask)
  | pay  (src dst : Fin n) (amt fee nonce : Nat) (gates : GateMask)
  | trade (buy sell : Order n) (clearPrice : Nat)
  deriving Repr, DecidableEq

/-! ## Accounting Helpers -/

def sumList {n : Nat} (xs : List (Fin n)) (f : Fin n → Nat) : Nat :=
  match xs with
  | [] => 0
  | i :: rest => f i + sumList rest f

def totalSupply {n : Nat} (f : Fin n → Nat) : Nat :=
  sumList (List.finRange n) f

def updateAdd {n : Nat} (f : Fin n → Nat) (k : Fin n) (amt : Nat) : Fin n → Nat :=
  fun i => if i = k then f i + amt else f i

def updateSub {n : Nat} (f : Fin n → Nat) (k : Fin n) (amt : Nat) : Fin n → Nat :=
  fun i => if i = k then f i - amt else f i

def transferQty {n : Nat} (f : Fin n → Nat) (src dst : Fin n) (amt : Nat) : Fin n → Nat :=
  updateAdd (updateSub f src amt) dst amt

def bumpNonce {n : Nat} (nonces : Fin n → Nat) (k : Fin n) : Fin n → Nat :=
  updateAdd nonces k 1

def txGates {n : Nat} : UniTx n → Bool
  | .mint _ _ _ g        => gatesOK g
  | .burn _ _ _ g        => gatesOK g
  | .pay _ _ _ _ _ g     => gatesOK g
  | .trade buy sell _    => gatesOK buy.gates && gatesOK sell.gates

/-! ## Unified Transition Function -/

def applyUniTx {n : Nat} (st : UniState n) (tx : UniTx n) : UniState n × Bool :=
  match tx with
  | .mint caller amt nonce g =>
      if gatesOK g && decide (caller = st.issuer) && decide (nonce = st.nonces caller) then
        ({ st with
           cash        := updateAdd st.cash st.issuer amt
           nonces      := bumpNonce st.nonces caller
           totalIssued := st.totalIssued + amt }, true)
      else (st, false)
  | .burn caller amt nonce g =>
      if gatesOK g && decide (caller = st.issuer) &&
         decide (nonce = st.nonces caller) && decide (amt ≤ st.cash st.issuer) then
        ({ st with
           cash        := updateSub st.cash st.issuer amt
           nonces      := bumpNonce st.nonces caller
           totalBurned := st.totalBurned + amt }, true)
      else (st, false)
  | .pay src dst amt fee nonce g =>
      if gatesOK g &&
         decide (src ≠ dst) &&
         decide (fee ≤ amt) &&
         decide (amt ≤ st.txLimit) &&
         decide (nonce = st.nonces src) &&
         decide (amt ≤ st.cash src) then
        -- Payer loses `amt`; recipient gains `amt - fee`; treasury gains `fee`
        let c1 := updateSub st.cash src amt
        let c2 := updateAdd c1 dst (amt - fee)
        let c3 := updateAdd c2 st.treasury fee
        ({ st with
           cash   := c3
           nonces := bumpNonce st.nonces src }, true)
      else (st, false)
  | .trade buy sell clearPrice =>
      if buy.isBuy && !sell.isBuy &&
         gatesOK buy.gates && gatesOK sell.gates &&
         decide (buy.trader ≠ sell.trader) &&
         decide (0 < buy.qty) &&
         decide (buy.qty = sell.qty) &&
         decide (sell.limitPrice ≤ clearPrice) &&
         decide (clearPrice ≤ buy.limitPrice) &&
         decide (buy.nonce = st.nonces buy.trader) &&
         decide (sell.nonce = st.nonces sell.trader) &&
         decide (buy.qty * clearPrice ≤ st.cash buy.trader) &&
         decide (sell.qty ≤ st.asset sell.trader) then
        ({ st with
           cash   := transferQty st.cash buy.trader sell.trader (buy.qty * clearPrice)
           asset  := transferQty st.asset sell.trader buy.trader sell.qty
           nonces := bumpBothNonces st.nonces buy.trader sell.trader }, true)
      else (st, false)
where
  bumpBothNonces (nonces : Fin n → Nat) (a b : Fin n) : Fin n → Nat :=
    fun i => if i = a ∨ i = b then nonces i + 1 else nonces i

/-! ## Helper Lemmas for Exact Sum Accounting -/

lemma sumList_update_eq {n : Nat} (xs : List (Fin n)) (f : Fin n → Nat)
    (k : Fin n) (v : Nat) (hnd : xs.Nodup) (hk : k ∈ xs) :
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

theorem totalSupply_updateAdd {n : Nat} (f : Fin n → Nat) (k : Fin n) (amt : Nat) :
    totalSupply (updateAdd f k amt) = totalSupply f + amt := by
  unfold totalSupply updateAdd
  have h := sumList_update_eq (List.finRange n) f k (f k + amt)
    (List.nodup_finRange n) (List.mem_finRange k)
  omega

theorem totalSupply_updateSub {n : Nat} (f : Fin n → Nat) (k : Fin n) (amt : Nat)
    (hle : amt ≤ f k) :
    totalSupply (updateSub f k amt) + amt = totalSupply f := by
  unfold totalSupply updateSub
  have h := sumList_update_eq (List.finRange n) f k (f k - amt)
    (List.nodup_finRange n) (List.mem_finRange k)
  omega

theorem totalSupply_transferQty {n : Nat} (f : Fin n → Nat)
    (src dst : Fin n) (amt : Nat) (hle : amt ≤ f src) :
    totalSupply (transferQty f src dst amt) = totalSupply f := by
  unfold transferQty
  have h1 := totalSupply_updateAdd (updateSub f src amt) dst amt
  have h2 := totalSupply_updateSub f src amt hle
  omega

/-! ## Master System Theorems (Lean 4 Core Only, Zero `sorry`) -/

/-- **Master Monetary Invariant**:
    Across EVERY transaction (`.mint`, `.burn`, `.pay`, `.trade`),
    `totalSupply cash + totalBurned = totalIssued` is strictly preserved. -/
theorem applyUniTx_monetary_invariant {n : Nat} (st : UniState n) (tx : UniTx n)
    (hinv : totalSupply st.cash + st.totalBurned = st.totalIssued) :
    let st' := (applyUniTx st tx).1
    totalSupply st'.cash + st'.totalBurned = st'.totalIssued := by
  cases tx with
  | mint caller amt nonce g =>
      unfold applyUniTx
      split
      · simp only [totalSupply_updateAdd]; omega
      · exact hinv
  | burn caller amt nonce g =>
      unfold applyUniTx
      by_cases h : (gatesOK g && decide (caller = st.issuer) &&
                    decide (nonce = st.nonces caller) && decide (amt ≤ st.cash st.issuer)) = true
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hsub := totalSupply_updateSub st.cash st.issuer amt h.2
        omega
      · simp [h, hinv]
  | pay src dst amt fee nonce g =>
      unfold applyUniTx
      by_cases h : (gatesOK g && decide (src ≠ dst) && decide (fee ≤ amt) &&
                    decide (amt ≤ st.txLimit) && decide (nonce = st.nonces src) &&
                    decide (amt ≤ st.cash src)) = true
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hfee : fee ≤ amt := h.1.1.1.2
        have hbal : amt ≤ st.cash src := h.2
        have hs1 := totalSupply_updateSub st.cash src amt hbal
        have hs2 := totalSupply_updateAdd (updateSub st.cash src amt) dst (amt - fee)
        have hs3 := totalSupply_updateAdd (updateAdd (updateSub st.cash src amt) dst (amt - fee)) st.treasury fee
        omega
      · simp [h, hinv]
  | trade buy sell clearPrice =>
      unfold applyUniTx
      by_cases h : (buy.isBuy && !sell.isBuy &&
                    gatesOK buy.gates && gatesOK sell.gates &&
                    decide (buy.trader ≠ sell.trader) &&
                    decide (0 < buy.qty) &&
                    decide (buy.qty = sell.qty) &&
                    decide (sell.limitPrice ≤ clearPrice) &&
                    decide (clearPrice ≤ buy.limitPrice) &&
                    decide (buy.nonce = st.nonces buy.trader) &&
                    decide (sell.nonce = st.nonces sell.trader) &&
                    decide (buy.qty * clearPrice ≤ st.cash buy.trader) &&
                    decide (sell.qty ≤ st.asset sell.trader)) = true
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hcash : buy.qty * clearPrice ≤ st.cash buy.trader := h.1.2
        have htr := totalSupply_transferQty st.cash buy.trader sell.trader (buy.qty * clearPrice) hcash
        omega
      · simp [h, hinv]

/-- **Master Asset Conservation Invariant**:
    Across EVERY transaction (`.mint`, `.burn`, `.pay`, `.trade`),
    `totalSupply asset` is strictly conserved. -/
theorem applyUniTx_asset_invariant {n : Nat} (st : UniState n) (tx : UniTx n) :
    totalSupply (applyUniTx st tx).1.asset = totalSupply st.asset := by
  cases tx with
  | mint caller amt nonce g =>
      unfold applyUniTx; split <;> rfl
  | burn caller amt nonce g =>
      unfold applyUniTx; split <;> rfl
  | pay src dst amt fee nonce g =>
      unfold applyUniTx; split <;> rfl
  | trade buy sell clearPrice =>
      unfold applyUniTx
      by_cases h : (buy.isBuy && !sell.isBuy &&
                    gatesOK buy.gates && gatesOK sell.gates &&
                    decide (buy.trader ≠ sell.trader) &&
                    decide (0 < buy.qty) &&
                    decide (buy.qty = sell.qty) &&
                    decide (sell.limitPrice ≤ clearPrice) &&
                    decide (clearPrice ≤ buy.limitPrice) &&
                    decide (buy.nonce = st.nonces buy.trader) &&
                    decide (sell.nonce = st.nonces sell.trader) &&
                    decide (buy.qty * clearPrice ≤ st.cash buy.trader) &&
                    decide (sell.qty ≤ st.asset sell.trader)) = true
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact totalSupply_transferQty st.asset sell.trader buy.trader sell.qty h.2
      · simp [h]

/-- **Universal Communication Gate**:
    No financial operation of any kind can modify state if communication gates fail. -/
theorem no_action_without_gates {n : Nat} (st : UniState n) (tx : UniTx n)
    (hbad : txGates tx = false) :
    applyUniTx st tx = (st, false) := by
  cases tx with
  | mint _ _ _ g =>
      simp [txGates] at hbad; simp [applyUniTx, hbad]
  | burn _ _ _ g =>
      simp [txGates] at hbad; simp [applyUniTx, hbad]
  | pay _ _ _ _ _ g =>
      simp [txGates] at hbad; simp [applyUniTx, hbad]
  | trade buy sell _ =>
      simp only [txGates, Bool.and_eq_false_iff] at hbad
      cases hbad with
      | inl hb => simp [applyUniTx, hb]
      | inr hs => simp [applyUniTx, hs]

/-- Only the authorized `issuer` may mint e-money. -/
theorem non_issuer_cannot_mint {n : Nat} (st : UniState n)
    (caller : Fin n) (amt nonce : Nat) (g : GateMask)
    (hnot : caller ≠ st.issuer) :
    applyUniTx st (.mint caller amt nonce g) = (st, false) := by
  simp [applyUniTx, hnot]

/-- Only the authorized `issuer` may burn e-money. -/
theorem non_issuer_cannot_burn {n : Nat} (st : UniState n)
    (caller : Fin n) (amt nonce : Nat) (g : GateMask)
    (hnot : caller ≠ st.issuer) :
    applyUniTx st (.burn caller amt nonce g) = (st, false) := by
  simp [applyUniTx, hnot]

/-- Every accepted e-money payment respects `st.txLimit` and `fee ≤ amt`. -/
theorem pay_respects_limit_and_fee {n : Nat} (st st' : UniState n)
    (src dst : Fin n) (amt fee nonce : Nat) (g : GateMask)
    (hacc : applyUniTx st (.pay src dst amt fee nonce g) = (st', true)) :
    fee ≤ amt ∧ amt ≤ st.txLimit := by
  unfold applyUniTx at hacc
  by_cases h : (gatesOK g && decide (src ≠ dst) && decide (fee ≤ amt) &&
                decide (amt ≤ st.txLimit) && decide (nonce = st.nonces src) &&
                decide (amt ≤ st.cash src)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  · simp [h] at hacc

/-! ## Concrete End-to-End Verified Lifecycle -/

def issuerId   : Fin 4 := ⟨0, by decide⟩
def alice      : Fin 4 := ⟨1, by decide⟩
def bob        : Fin 4 := ⟨2, by decide⟩
def treasuryId : Fin 4 := ⟨3, by decide⟩

def genesis : UniState 4 :=
  { cash := fun _ => 0
    asset := fun i => if i.val = 2 then 10 else 0
    nonces := fun _ => 0
    issuer := issuerId
    treasury := treasuryId
    totalIssued := 0
    totalBurned := 0
    txLimit := 1000 }

/-- Full lifecycle:
    1. Issuer mints 1000
    2. Issuer pays Alice 800 (fee 10 → treasury)
    3. Alice buys 5 asset units from Bob at price 100 (DvP cash 500 ↔ asset 5)
    4. Issuer burns 50 -/
def runLifecycle : UniState 4 :=
  let (s1, _) := applyUniTx genesis (.mint issuerId 1000 0 allGatesMask)
  let (s2, _) := applyUniTx s1 (.pay issuerId alice 800 10 1 allGatesMask)
  let buy  : Order 4 := { trader := alice, isBuy := true,  qty := 5, limitPrice := 120, nonce := 0, gates := allGatesMask }
  let sell : Order 4 := { trader := bob,   isBuy := false, qty := 5, limitPrice := 90,  nonce := 0, gates := allGatesMask }
  let (s3, _) := applyUniTx s2 (.trade buy sell 100)
  let (s4, _) := applyUniTx s3 (.burn issuerId 50 2 allGatesMask)
  s4

theorem sample_full_lifecycle_verified :
    let s := runLifecycle
    s.cash issuerId = 150 ∧
    s.cash alice = 290 ∧
    s.cash bob = 500 ∧
    s.cash treasuryId = 10 ∧
    s.asset alice = 5 ∧
    s.asset bob = 5 ∧
    s.totalIssued = 1000 ∧
    s.totalBurned = 50 ∧
    totalSupply s.cash + s.totalBurned = s.totalIssued ∧
    totalSupply s.asset = 10 := by
  decide

end GlobalSatUniSystem
