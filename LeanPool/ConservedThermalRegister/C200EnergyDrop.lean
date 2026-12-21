/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ReadContraction

/-! # Energy Drop -/

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*}

/-- Expectation distributes over countable nonnegative sums in particular over addition. -/
theorem E_add (q a b : X → ℝ≥0∞) : eavg q (fun x => a x + b x) = eavg q a + eavg q b := by
  simp only [eavg, mul_add, tsum_add]
/-- Scalars pull through a nonnegative expectation. -/
theorem E_smul (q a : X → ℝ≥0∞) (c : ℝ≥0∞) : eavg q (fun x => c * a x) = c * eavg q a := by
  simp [eavg, mul_left_comm, ENNReal.tsum_mul_left]
/-- Expectation of a constant under a probability law. -/
theorem E_const (q : X → ℝ≥0∞) (nq : ∑' x, q x = 1) (c : ℝ≥0∞) : eavg q (fun _ => c) = c := by
  simp only [eavg, ENNReal.tsum_mul_right, nq, one_mul]
/-- Applying a stationary transition in equilibrium preserves nonnegative test expectations.
-/
theorem E_stationary (q : X → ℝ≥0∞) (K : X → PMF X) (sta : ∀ y, (∑' x, q x * K x y) = q y)
    (a : X → ℝ≥0∞) : eavg q (fun x => eavg (K x) a) = eavg q a :=
  by
  unfold eavg; simp only [← ENNReal.tsum_mul_left]; rw [tsum_comm]; apply tsum_congr; intro y
  simp_rw [← mul_assoc, ENNReal.tsum_mul_right, sta]

/-- Squared distance, written without a signed sum, obeys the exact covariance identity. -/
theorem sq_pair {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal ((b.toReal - a.toReal) ^ 2) + 2 * (a * b) = a ^ 2 + b ^ 2 :=
  by
  conv_lhs => rhs; rhs; rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  conv_rhs => rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  simp only [← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ←
    ENNReal.ofReal_add (sq_nonneg _) (by positivity), ←
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1; ring

/-- Ordered stationary one-step energy equals twice the drop of the lag-one
covariance from the diagonal variance; even the state space can be infinite. -/
theorem jump_lag (q : X → ℝ≥0∞) (K : X → PMF X) (sta : ∀ y, (∑' x, q x * K x y) = q y)
    (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    jumpEnergy q K (fun x => (h x).toReal) + 2 * eavg q (fun x => h x * eavg (K x) h) =
      2 * eavg q (fun x => h x ^ 2) :=
  by
  let g (x y : X) := Patch.grad (fun z => (h z).toReal) x y
  have hn (x : X) := ne_top_of_le_ne_top ENNReal.one_ne_top (hb x)
  have id (x : X) :
    eavg (K x) (g x) + 2 * (h x * eavg (K x) h) = h x ^ 2 + eavg (K x) (fun y => h y ^ 2) :=
    by
    rw [← mul_assoc, ← E_smul, ← E_add, ← E_const (K x) (K x).tsum_coe (h x ^ 2), ← E_add]
    apply tsum_congr; intro y
    dsimp only
    rw [mul_assoc 2,
      show g x y + 2 * (h x * h y) = h x ^ 2 + h y ^ 2 from sq_pair (hn x) (hn y)]
  have left : jumpEnergy q K (fun x => (h x).toReal) = eavg q (fun x => eavg (K x) (g x)) :=
    by unfold jumpEnergy eavg; simp only [← ENNReal.tsum_mul_left, mul_assoc, g]
  rw [left, ← E_smul, ← E_add]
  simp_rw [id]
  rw [E_add, E_stationary q K sta, two_mul]

/-- Two-copy native spread is exactly twice the Gibbs variance, in a form
that does not subtract infinite quantities even before boundedness is used. -/
theorem spread_variance (p : PMF X) (h : X → ℝ≥0∞) (hb : ∀ x, h x ≤ 1) :
    Patch.spread p (fun x => (h x).toReal) + 2 * (eavg p h) ^ 2 =
      2 * eavg p (fun x => h x ^ 2) :=
  by
  let K (_ : X) := p
  have js :=
    jump_lag (p : X → ℝ≥0∞) K (fun y => by simp [K, ENNReal.tsum_mul_right, p.tsum_coe]) h hb
  have same :
    Patch.spread p (fun x => (h x).toReal) = jumpEnergy p K (fun x => (h x).toReal) :=
    by
    unfold Patch.spread eavg jumpEnergy;
    simp only [← ENNReal.tsum_mul_left, mul_assoc, Patch.grad, K]
    apply tsum_congr; intro x; apply tsum_congr; intro y; rw [sub_sq_comm]
  rw [same]
  have ee : eavg p (fun x => h x * eavg p h) = (eavg p h) ^ 2 := by
    simp_rw [mul_comm (h _) (eavg p h)]; rw [E_smul, sq]
  simpa only [K, ee] using js

end C200.Physical.Jump
