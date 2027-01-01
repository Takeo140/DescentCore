/-
  Global All-Satellite Communication × Financial Market & Settlement (`GlobalSatMarket`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Couples an all-satellite communication verification gate (`BitVec 4`:
  all-satellite route, packet parity, mutual auth, live TTL) with an
  atomic Delivery-vs-Payment (DvP) limit-order market over `Fin n`.

  Key guarantees:
    1. Exact conservation of BOTH total cash and total asset supply
       (`settleTrade_conserves_cash`, `settleTrade_conserves_asset`)
    2. Strict all-satellite & packet-integrity gating on BOTH buy and sell orders
       (`no_trade_without_all_satellite`, `no_trade_without_gates`)
    3. Limit-price fairness: accepted trades always satisfy
       `sell.limitPrice ≤ clearPrice ≤ buy.limitPrice`
       (`clearing_price_respects_limits`, `no_trade_without_price_cross`)
    4. Atomicity & replay protection (`accepted_trade_bumps_both_nonces`,
       `no_overdraft_or_short`)
-/

namespace GlobalSatMarket

/-! ## Communication Gate Bitmask -/

abbrev GateMask := BitVec 4

def bitAllSat  : GateMask := 0b0001#4  -- Satellite-only route (no legacy cable)
def bitParity  : GateMask := 0b0010#4  -- Packet payload parity valid
def bitAuth    : GateMask := 0b0100#4  -- Mutual auth / order signature valid
def bitLiveTTL : GateMask := 0b1000#4  -- TTL > 0
def allGatesMask : GateMask := bitAllSat ||| bitParity ||| bitAuth ||| bitLiveTTL

def gatesOK (mask : GateMask) : Bool :=
  (mask &&& allGatesMask) == allGatesMask

/-! ## Market Ledger, Orders & Atomic DvP Settlement -/

structure MarketLedger (n : Nat) where
  cash   : Fin n → Nat
  asset  : Fin n → Nat
  nonces : Fin n → Nat

structure Order (n : Nat) where
  trader     : Fin n
  isBuy      : Bool
  qty        : Nat
  limitPrice : Nat
  nonce      : Nat
  gates      : GateMask
  deriving Repr, DecidableEq

def sumList {n : Nat} (xs : List (Fin n)) (f : Fin n → Nat) : Nat :=
  match xs with
  | [] => 0
  | i :: rest => f i + sumList rest f

def totalSupply {n : Nat} (f : Fin n → Nat) : Nat :=
  sumList (List.finRange n) f

def transferQty {n : Nat} (f : Fin n → Nat) (src dst : Fin n) (amt : Nat) : Fin n → Nat :=
  fun i =>
    if i = src then f i - amt
    else if i = dst then f i + amt
    else f i

def bumpBothNonces {n : Nat} (nonces : Fin n → Nat) (a b : Fin n) : Fin n → Nat :=
  fun i => if i = a ∨ i = b then nonces i + 1 else nonces i

/-- Check whether `(buy, sell)` can atomically match and settle at `clearPrice`. -/
def matchAllowed {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat) : Bool :=
  buy.isBuy &&
  !sell.isBuy &&
  gatesOK buy.gates &&
  gatesOK sell.gates &&
  decide (buy.trader ≠ sell.trader) &&
  decide (0 < buy.qty) &&
  decide (buy.qty = sell.qty) &&
  decide (sell.limitPrice ≤ clearPrice) &&
  decide (clearPrice ≤ buy.limitPrice) &&
  decide (buy.nonce = led.nonces buy.trader) &&
  decide (sell.nonce = led.nonces sell.trader) &&
  decide (buy.qty * clearPrice ≤ led.cash buy.trader) &&
  decide (sell.qty ≤ led.asset sell.trader)

/-- Atomic Delivery-vs-Payment settlement:
    cash flows `buyer → seller` and asset flows `seller → buyer` simultaneously. -/
def settleTrade {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat) : MarketLedger n × Bool :=
  if matchAllowed led buy sell clearPrice then
    let cashCost := buy.qty * clearPrice
    ({ cash   := transferQty led.cash buy.trader sell.trader cashCost
       asset  := transferQty led.asset sell.trader buy.trader sell.qty
       nonces := bumpBothNonces led.nonces buy.trader sell.trader }, true)
  else
    (led, false)

/-! ## Helper Lemmas for Exact Conservation -/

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

lemma sumList_transfer_nodup {n : Nat} (xs : List (Fin n)) (f : Fin n → Nat)
    (src dst : Fin n) (amt : Nat)
    (hnd : xs.Nodup) (hsrc : src ∈ xs) (hdst : dst ∈ xs)
    (hne : src ≠ dst) (hbal : amt ≤ f src) :
    sumList xs (transferQty f src dst amt) = sumList xs f := by
  let mid : Fin n → Nat := fun i => if i = src then f i - amt else f i
  have hstep1 : sumList xs mid + f src = sumList xs f + (f src - amt) :=
    sumList_update_eq xs f src (f src - amt) hnd hsrc
  have heq : transferQty f src dst amt = (fun i => if i = dst then f dst + amt else mid i) := by
    funext i
    unfold transferQty
    dsimp [mid]
    by_cases hid : i = dst
    · subst hid
      simp [Ne.symm hne]
    · simp [hid]
  have hmid_dst : mid dst = f dst := by
    dsimp [mid]
    simp [Ne.symm hne]
  have hstep2 : sumList xs (fun i => if i = dst then f dst + amt else mid i) + mid dst =
      sumList xs mid + (f dst + amt) :=
    sumList_update_eq xs mid dst (f dst + amt) hnd hdst
  rw [heq]
  rw [hmid_dst] at hstep2
  omega

theorem totalSupply_transfer {n : Nat} (f : Fin n → Nat)
    (src dst : Fin n) (amt : Nat)
    (hne : src ≠ dst) (hbal : amt ≤ f src) :
    totalSupply (transferQty f src dst amt) = totalSupply f := by
  unfold totalSupply
  exact sumList_transfer_nodup (List.finRange n) f src dst amt
    (List.nodup_finRange n) (List.mem_finRange src) (List.mem_finRange dst) hne hbal

/-! ## Core Market & Communication Theorems (Zero `sorry`) -/

/-- Total cash across the entire market is strictly conserved on every trade attempt. -/
theorem settleTrade_conserves_cash {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat) :
    totalSupply (settleTrade led buy sell clearPrice).1.cash = totalSupply led.cash := by
  unfold settleTrade
  by_cases h : matchAllowed led buy sell clearPrice = true
  · simp only [h, ↓reduceIte]
    unfold matchAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : buy.trader ≠ sell.trader := h.1.1.1.1.1.1.1.1.2
    have hcash : buy.qty * clearPrice ≤ led.cash buy.trader := h.1.2
    exact totalSupply_transfer led.cash buy.trader sell.trader (buy.qty * clearPrice) hne hcash
  · simp [h]

/-- Total asset supply across the entire market is strictly conserved on every trade attempt. -/
theorem settleTrade_conserves_asset {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat) :
    totalSupply (settleTrade led buy sell clearPrice).1.asset = totalSupply led.asset := by
  unfold settleTrade
  by_cases h : matchAllowed led buy sell clearPrice = true
  · simp only [h, ↓reduceIte]
    unfold matchAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : sell.trader ≠ buy.trader := Ne.symm h.1.1.1.1.1.1.1.1.2
    have hasset : sell.qty ≤ led.asset sell.trader := h.2
    exact totalSupply_transfer led.asset sell.trader buy.trader sell.qty hne hasset
  · simp [h]

/-- Any order failing communication gates strictly blocks trade settlement. -/
theorem no_trade_without_gates {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hbad : gatesOK buy.gates = false ∨ gatesOK sell.gates = false) :
    settleTrade led buy sell clearPrice = (led, false) := by
  unfold settleTrade matchAllowed
  cases hbad with
  | inl hb => simp [hb]
  | inr hs => simp [hs]

/-- Neither buy nor sell order may use legacy cables (`bitAllSat` required on both). -/
theorem no_trade_without_all_satellite {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hbad : (buy.gates &&& bitAllSat) = 0#4 ∨ (sell.gates &&& bitAllSat) = 0#4) :
    settleTrade led buy sell clearPrice = (led, false) := by
  apply no_trade_without_gates
  cases hbad with
  | inl hb =>
      left
      unfold gatesOK allGatesMask bitAllSat bitParity bitAuth bitLiveTTL at *
      bv_decide
  | inr hs =>
      right
      unfold gatesOK allGatesMask bitAllSat bitParity bitAuth bitLiveTTL at *
      bv_decide

/-- Uncrossed limit orders (`buy.limitPrice < sell.limitPrice`) can never settle. -/
theorem no_trade_without_price_cross {n : Nat} (led : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hno : buy.limitPrice < sell.limitPrice) :
    settleTrade led buy sell clearPrice = (led, false) := by
  unfold settleTrade
  by_cases h : matchAllowed led buy sell clearPrice = true
  · unfold matchAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : sell.limitPrice ≤ clearPrice := h.1.1.1.1.1.2
    have h2 : clearPrice ≤ buy.limitPrice := h.1.1.1.1.2
    omega
  · simp [h]

/-- Every accepted trade clears within both traders' limit prices. -/
theorem clearing_price_respects_limits {n : Nat} (led led' : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hacc : settleTrade led buy sell clearPrice = (led', true)) :
    sell.limitPrice ≤ clearPrice ∧ clearPrice ≤ buy.limitPrice := by
  unfold settleTrade at hacc
  by_cases h : matchAllowed led buy sell clearPrice = true
  · unfold matchAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩
  · simp [h] at hacc

/-- Every accepted trade satisfies no-overdraft and no-short-sale. -/
theorem no_overdraft_or_short {n : Nat} (led led' : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hacc : settleTrade led buy sell clearPrice = (led', true)) :
    buy.qty * clearPrice ≤ led.cash buy.trader ∧ sell.qty ≤ led.asset sell.trader := by
  unfold settleTrade at hacc
  by_cases h : matchAllowed led buy sell clearPrice = true
  · unfold matchAllowed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2, h.2⟩
  · simp [h] at hacc

/-- Every accepted trade bumps both buyer and seller nonces by 1. -/
theorem accepted_trade_bumps_both_nonces {n : Nat} (led led' : MarketLedger n)
    (buy sell : Order n) (clearPrice : Nat)
    (hacc : settleTrade led buy sell clearPrice = (led', true)) :
    led'.nonces buy.trader = led.nonces buy.trader + 1 ∧
    led'.nonces sell.trader = led.nonces sell.trader + 1 := by
  unfold settleTrade at hacc
  by_cases h : matchAllowed led buy sell clearPrice = true
  · simp only [h, ↓reduceIte, Prod.mk.injEq, and_true] at hacc
    subst hacc
    simp [bumpBothNonces]
  · simp [h] at hacc

/-! ## Concrete Verified Market Examples -/

def alice : Fin 3 := ⟨0, by decide⟩
def bob   : Fin 3 := ⟨1, by decide⟩
def mm    : Fin 3 := ⟨2, by decide⟩

def initMarket : MarketLedger 3 :=
  { cash := fun i =>
      match i.val with
      | 0 => 1000
      | 1 => 200
      | _ => 5000
    asset := fun i =>
      match i.val with
      | 0 => 0
      | 1 => 10
      | _ => 100
    nonces := fun _ => 0 }

def buyOrder : Order 3 :=
  { trader := alice, isBuy := true, qty := 5, limitPrice := 130, nonce := 0, gates := allGatesMask }

def sellOrder : Order 3 :=
  { trader := bob, isBuy := false, qty := 5, limitPrice := 110, nonce := 0, gates := allGatesMask }

def lowBidOrder : Order 3 :=
  { buyOrder with limitPrice := 90 }

def cableSellOrder : Order 3 :=
  { sellOrder with gates := bitParity ||| bitAuth ||| bitLiveTTL }

theorem sample_dvp_trade_succeeds :
    let (m', ok) := settleTrade initMarket buyOrder sellOrder 120
    ok = true ∧
    m'.cash alice = 400 ∧
    m'.cash bob = 800 ∧
    m'.asset alice = 5 ∧
    m'.asset bob = 5 ∧
    totalSupply m'.cash = totalSupply initMarket.cash ∧
    totalSupply m'.asset = totalSupply initMarket.asset := by
  decide

theorem sample_uncrossed_rejected :
    (settleTrade initMarket lowBidOrder sellOrder 100).2 = false := by
  decide

theorem sample_cable_order_rejected :
    (settleTrade initMarket buyOrder cableSellOrder 120).2 = false := by
  decide

end GlobalSatMarket
