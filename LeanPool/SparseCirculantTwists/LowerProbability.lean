/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerMass

/-!
# Unnormalized tail bounds for a product of triangular kernels

These estimates hold with no independence or injectivity assumption.
The sampling measure is the product weight divided by its positive mass.
-/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {n : ℕ} [NeZero n] {P ι : Type*} [AddCommGroup P] [Fintype P]
variable (φ : ι → P →+ ZMod n) {t : ℝ}

omit [NeZero n] [Fintype P] in
theorem weight_nonneg (t : ℝ) (s : Finset ι) (p : P) : 0 ≤ weight φ t s p :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

omit [NeZero n] [Fintype P] in
@[simp] theorem weight_zero (t : ℝ) (s : Finset ι) : weight φ t s 0 = 1 := by
  simp [weight, tent, rho]

omit [NeZero n] [Fintype P] in
theorem rho_lt_of_weight_pos (ht : 0 < t) {s : Finset ι} {p : P}
    (hp : 0 < weight φ t s p) {i : ι} (hi : i ∈ s) : rho (φ i p) < t := by
  by_contra! h
  have hz : tent t (φ i p) = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr h))
  exact hp.ne' (Finset.prod_eq_zero hi hz)

omit [NeZero n] [Fintype P] in
theorem tent_on_support (ht : 0 < t) {s : Finset ι} {p : P}
    (hp : 0 < weight φ t s p) {i : ι} (hi : i ∈ s) :
    t * tent t (φ i p) = t - rho (φ i p) := by
  have h := rho_lt_of_weight_pos φ ht hp hi
  rw [tent, max_eq_left (sub_nonneg.mpr ((div_le_one ht).mpr h.le)), mul_sub,
    mul_one, mul_div_cancel₀ _ ht.ne']

theorem mass_pos (ht : 0 < t) (ht' : t < 1 / 2) (s : Finset ι) :
    0 < ∑ p, weight φ t s p := by
  apply lt_of_lt_of_le _ (mass_lower φ ht ht' s)
  exact mul_pos (by exact_mod_cast (Fintype.card_pos (α := P))) (pow_pos ht _)

/-- A specified collection of factors is simultaneously small only on a
set of controlled mass. -/
theorem mass_small (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2) {s I : Finset ι}
    (hi : I ⊆ s) {u : ℝ} (hu : 0 ≤ u) :
    (∑ p with weight φ t I p ≤ u, weight φ t s p) ≤
      4 ^ I.card * u * ∑ p, weight φ t s p := by
  classical
  have ht0 : 0 < t := by linarith
  have h := mass_extend φ ht0 ht' (s \ I) I Finset.disjoint_sdiff
  rw [Finset.union_comm, Finset.sdiff_union_of_subset hi] at h
  have hm : (∑ p, weight φ t (s \ I) p) ≤ 4 ^ I.card * ∑ p, weight φ t s p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4 : ℝ) ^ I.card))
    rw [← mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun p _ => weight_nonneg φ _ _ _)
      (one_le_pow₀ (by linarith))
  rw [mul_comm ((4 : ℝ) ^ I.card) u, mul_assoc, Finset.sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hu)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hp
  · unfold weight
    rw [← Finset.prod_sdiff hi, mul_comm]
    exact mul_le_mul_of_nonneg_right hp (weight_nonneg φ _ _ _)
  · exact mul_nonneg hu (weight_nonneg φ _ _ _)

/-- Number of selected coordinates at or below a given kernel threshold. -/
def smallCount (t u : ℝ) (s : Finset ι) (p : P) : ℕ :=
  (s.filter (fun i => tent t (φ i p) ≤ u)).card

theorem smallCount_sum (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2)
    (s : Finset ι) {u : ℝ} (hu : 0 ≤ u) :
    (∑ p, (smallCount φ t u s p : ℝ) * weight φ t s p) ≤
      s.card * (4 * u) * ∑ p, weight φ t s p := by
  classical
  have he (p : P) :
      (smallCount φ t u s p : ℝ) * weight φ t s p =
        ∑ i ∈ s, if tent t (φ i p) ≤ u then weight φ t s p else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mass_small φ ht ht' (Finset.singleton_subset_iff.mpr hi) hu
  simpa only [Finset.sum_filter, weight, Finset.prod_singleton, Finset.card_singleton,
    pow_one] using h

/-- Markov's inequality, without divisions or a normalized probability space. -/
theorem smallCount_markov (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2)
    (s : Finset ι) {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    m * (∑ p with m < (smallCount φ t u s p : ℝ), weight φ t s p) ≤
      s.card * (4 * u) * ∑ p, weight φ t s p := by
  apply le_trans _ (smallCount_sum φ ht ht' s hu)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right h.le (weight_nonneg φ _ _ _)
  · exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg φ _ _ _)

/-- With probability at least 3/4 at most 640 C coordinates have kernel
factor at most 40 ε, for C = ε times the number of coordinates. -/
theorem mass_many_small (ht : 1 / 4 ≤ t) (ht' : t < 1 / 2)
    (s : Finset ι) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C) (h : ε * s.card = C) :
    (∑ p with 640 * C < (smallCount φ t (40 * ε) s p : ℝ), weight φ t s p)
      ≤ (∑ p, weight φ t s p) / 4 := by
  have hm := smallCount_markov φ ht ht' s (u := 40 * ε) (by positivity) (640 * C)
  rw [show (s.card : ℝ) * (4 * (40 * ε)) = 160 * C by rw [← h]; ring] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 640 * C)
  linarith only [hm]

end Twist.Lower
