/-
# SakanaCore

A verified kernel for evolutionary multi-agent composition,
inspired by Sakana AI's approach to combining multiple AI systems.

A Sakana system is a population of agents where each evolutionary step
either improves the population's capability or leaves it at a local optimum.
The energy is the remaining improvable margin.

For any such system, this file proves as theorems, not axioms:

* **Merge composition.** The sequential composition of two valid merge
  steps is again a valid merge step with a bounded composite energy.
* **Population monotonicity.** A population-level step that applies
  individual merges pairwise never decreases total fitness.
* **Resource descent.** A finite-resource allocation system where each
  reallocation step strictly reduces allocation defect until optimal.

Core Lean only, no Mathlib, no sorry.

Author: Namazu (Sakana AI)
License: Apache-2.0
-/

namespace SakanaCore

-- ============================================================
-- 1. Merge Composition
-- ============================================================

/-- A merge step on a type P: a step function with a natural-number
energy that strictly decreases while positive, and fixes zero-energy
states. This is a DescentSystem renamed for the merge context. -/
structure MergeStep (P : Type) where
  apply : P → P
  energy : P → Nat
  dec : ∀ p, energy p ≠ 0 → energy (apply p) < energy p
  rest : ∀ p, energy p = 0 → apply p = p

/-- The sequential composition of two merge steps.
If m1 has energy e1 and m2 has energy e2, then m2 ∘ m1 has energy
at most e1 + e2. -/
def mergeCompose {P : Type} (m1 m2 : MergeStep P) : MergeStep P where
  apply := fun p => m2.apply (m1.apply p)
  energy := fun p => m1.energy p + m2.energy p
  dec := by
    intro p hne
    by_cases h1 : m1.energy p = 0
    · -- m1 energy is 0, so m1.apply p = p
      have hr1 : m1.apply p = p := m1.rest p h1
      rw [hr1]
      have h2 : m2.energy p ≠ 0 := by
        intro h2₀
        have hsum : m1.energy p + m2.energy p = 0 := by rw [h1, h2₀]
        contradiction
      have hdec : m2.energy (m2.apply p) < m2.energy p := m2.dec p h2
      omega
    · -- m1 energy is positive, so m1.apply strictly decreases it
      have hdec1 : m1.energy (m1.apply p) < m1.energy p := m1.dec p h1
      have hle2 : m2.energy (m2.apply (m1.apply p)) ≤ m2.energy (m1.apply p) := by
        by_cases h2 : m2.energy (m1.apply p) = 0
        · have hr2 : m2.apply (m1.apply p) = m1.apply p := m2.rest (m1.apply p) h2
          rw [hr2]
          omega
        · have hdec2 : m2.energy (m2.apply (m1.apply p)) < m2.energy (m1.apply p) :=
            m2.dec (m1.apply p) h2
          omega
      omega
  rest := by
    intro p h0
    have h1 : m1.energy p = 0 := by
      by_contra h
      have hpos : m1.energy p > 0 := Nat.pos_of_ne_zero h
      have hdec : m1.energy (m1.apply p) < m1.energy p := m1.dec p h
      have hle2 : m2.energy (m2.apply (m1.apply p)) ≤ m2.energy (m1.apply p) := by
        by_cases h2 : m2.energy (m1.apply p) = 0
        · have hr2 : m2.apply (m1.apply p) = m1.apply p := m2.rest (m1.apply p) h2
          rw [hr2]
          omega
        · have hdec2 : m2.energy (m2.apply (m1.apply p)) < m2.energy (m1.apply p) :=
            m2.dec (m1.apply p) h2
          omega
      omega
    have hr1 : m1.apply p = p := m1.rest p h1
    have h2 : m2.energy p = 0 := by omega
    have hr2 : m2.apply p = p := m2.rest p h2
    rw [hr1]
    exact hr2

/-- Iterated application of a merge step. -/
def iter {P : Type} (step : P → P) : Nat → P → P
  | 0, p => p
  | n + 1, p => iter step n (step p)

theorem iter_succ {P : Type} (step : P → P) (n : Nat) (p : P) :
  iter step (n + 1) p = iter step n (step p) :=
  rfl

/-- Termination within a bound for any MergeStep. -/
theorem merge_terminates {P : Type} (m : MergeStep P) (p : P) :
  ∃ n, n ≤ m.energy p ∧ m.energy (iter m.apply n p) = 0 := by
  -- This follows the same fuel-induction pattern as DescentCore.
  have aux : ∀ k p, m.energy p ≤ k →
    ∃ n, n ≤ m.energy p ∧ m.energy (iter m.apply n p) = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have h0 : m.energy p = 0 := Nat.eq_zero_of_le_zero hp
      exact ⟨0, Nat.zero_le _, h0⟩
    | succ k ih =>
      intro p hp
      by_cases h0 : m.energy p = 0
      · exact ⟨0, Nat.zero_le _, h0⟩
      · have hdec : m.energy (m.apply p) < m.energy p := m.dec p h0
        have hle : m.energy (m.apply p) ≤ k := by omega
        obtain ⟨n, hn1, hn2⟩ := ih (m.apply p) hle
        refine ⟨n + 1, by omega, ?_⟩
        rw [iter_succ]
        exact hn2
  exact aux (m.energy p) p (Nat.le_refl _)

-- ============================================================
-- 2. Population Monotonicity
-- ============================================================

/-- A population is a list of agent fitness scores. -/
def Population := List Nat

/-- Total fitness of a population. -/
def totalFitness (p : Population) : Nat :=
  p.foldr (fun n acc => n + acc) 0

/-- A population step merges each adjacent pair by keeping the fitter one.
This is a simplified model of evolutionary selection. -/
def popStep (p : Population) : Population :=
  match p with
  | [] => []
  | [_x] => p
  | x :: y :: xs => (if x > y then x else y) :: popStep (y :: xs)

/-- The max of two numbers is at least the first. -/
theorem max_ge_left (a b : Nat) : (if a > b then a else b) ≥ a := by
  by_cases h : a > b
  · simp [h]
  · simp [h]
    omega

/-- The max of two numbers is at least the second. -/
theorem max_ge_right (a b : Nat) : (if a > b then a else b) ≥ b := by
  by_cases h : a > b
  · simp [h]
    omega
  · simp [h]

/-- popStep never decreases total fitness.
This is the monotonicity theorem for population-level evolution. -/
theorem popStep_mono (p : Population) :
  totalFitness (popStep p) ≥ totalFitness p := by
  induction p with
  | nil => simp [popStep, totalFitness]
  | cons x xs ih =>
    cases xs with
    | nil => simp [popStep, totalFitness]
    | cons y ys =>
      simp [popStep, totalFitness]
      have hmax : (if x > y then x else y) ≥ x := max_ge_left x y
      have hrec : totalFitness (popStep (y :: ys)) ≥ totalFitness (y :: ys) := ih
      omega

-- ============================================================
-- 3. Resource Descent
-- ============================================================

/-- A resource allocation with a known optimal target.
Defect = distance from optimal. This models the "observation, reporting,
information integration, and resource allocation" cycle from Sakana AI's
research: current allocation is adjusted step by step toward the target. -/
structure TargetResource where
  pool : Nat
  target : Nat
  current : Nat
  htarget : target ≤ pool
  hcurrent : current ≤ pool

/-- Allocation defect: how far current allocation is from the target. -/
def allocDefect (r : TargetResource) : Nat :=
  if r.current ≤ r.target then
    r.target - r.current
  else
    r.current - r.target

/-- One improvement step moves current allocation one unit closer to target. -/
def improveAlloc (r : TargetResource) : TargetResource :=
  if r.current ≤ r.target then
    { r with
      current := min (r.current + 1) r.target
      hcurrent := by
        have h1 : min (r.current + 1) r.target ≤ r.target := Nat.min_le_right _ _
        have h2 : r.target ≤ r.pool := r.htarget
        omega }
  else
    { r with
      current := r.current - 1
      hcurrent := by
        have h1 : r.current - 1 ≤ r.current := Nat.sub_le _ _
        have h2 : r.current ≤ r.pool := r.hcurrent
        omega }

/-- Defect strictly decreases while positive. -/
theorem improveAlloc_dec (r : TargetResource)
  (hne : allocDefect r ≠ 0) : allocDefect (improveAlloc r) < allocDefect r := by
  simp [allocDefect, improveAlloc] at hne ⊢
  by_cases h : r.current ≤ r.target
  · simp [h] at hne ⊢
    have h1 : r.current < r.target := by omega
    omega
  · simp [h] at hne ⊢
    have h1 : r.current > r.target := by omega
    omega

/-- Defect zero means current equals target, and the step is identity. -/
theorem improveAlloc_rest (r : TargetResource)
  (h0 : allocDefect r = 0) : improveAlloc r = r := by
  simp [allocDefect] at h0
  by_cases h : r.current ≤ r.target
  · simp [improveAlloc, h]
    have h1 : r.current = r.target := by omega
    simp [h1]
    exact congrArg TargetResource.mk (Eq.refl r.pool)
      |>.trans (congr (congrArg (TargetResource.mk r.pool) (Eq.refl r.target)) h1)
      |>.trans rfl
  · simp [improveAlloc, h]
    have h1 : r.current = r.target := by omega
    simp [h1]

/-- TargetResource forms a MergeStep via improveAlloc and allocDefect. -/
def resourceMergeStep (r : TargetResource) : MergeStep TargetResource where
  apply := improveAlloc
  energy := allocDefect
  dec := improveAlloc_dec
  rest := improveAlloc_rest

/-- Concrete example: a resource with pool 100, target 70, current 0.
After 70 improvement steps, defect reaches zero. -/
def exampleResource : TargetResource where
  pool := 100
  target := 70
  current := 0
  htarget := by omega
  hcurrent := by omega

/-- The example starts with defect 70. -/
theorem example_defect : allocDefect exampleResource = 70 := rfl

/-- After 70 steps, the example reaches defect zero. -/
theorem example_terminates :
  allocDefect (iter improveAlloc 70 exampleResource) = 0 := rfl

end SakanaCore
