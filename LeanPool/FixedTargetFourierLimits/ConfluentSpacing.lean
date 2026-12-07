/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Reciprocal coefficients for a confluent interpolation product -/

@[expose] public section

open scoped BigOperators PowerSeries
open PowerSeries

namespace C153.ConfluentSpacing

noncomputable section

private def geometric {K : Type*} [CommRing K] (a : K) : K⟦X⟧ :=
  rescale a (mk 1)

private theorem coeff_geometric {K : Type*} [CommRing K] (a : K) (n : ℕ) :
    coeff n (geometric a) = a ^ n := by
  simp [geometric, coeff_rescale]

private theorem geometric_mul_sub {K : Type*} [CommRing K] (a : K) :
    geometric a * (1 - C a * X) = 1 := by
  simpa [geometric, PowerSeries.rescale_X, mul_comm] using
    congrArg (rescale a) (mk_one_mul_one_sub_eq_one K)

private def linearFactors {ι : Type*} (s : Finset ι) (g : ι → ℂ) (μ : ι → ℕ) : ℂ⟦X⟧ :=
  ∏ i ∈ s, (1 - C (g i) * X) ^ μ i

private theorem constantCoeff_linearFactors {ι : Type*}
    (s : Finset ι) (g : ι → ℂ) (μ : ι → ℕ) :
    constantCoeff (linearFactors s g μ) = 1 := by
  simp [linearFactors, map_prod]

private theorem inverse_linearFactors {ι : Type*}
    (s : Finset ι) (g : ι → ℂ) (μ : ι → ℕ) :
    (linearFactors s g μ)⁻¹ = ∏ i ∈ s, geometric (g i) ^ μ i := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp [constantCoeff_linearFactors])).2
  rw [linearFactors, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [← mul_pow, geometric_mul_sub, one_pow]

private def Dominates (F : ℂ⟦X⟧) (P : ℝ⟦X⟧) : Prop :=
  ∀ n, ‖coeff n F‖ ≤ coeff n P

private theorem Dominates.one : Dominates 1 1 := by
  intro n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]

private theorem Dominates.mul {F G : ℂ⟦X⟧} {P Q : ℝ⟦X⟧}
    (hF : Dominates F P) (hG : Dominates G Q) : Dominates (F * G) (P * Q) := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hF _) (hG _) (norm_nonneg _) ((norm_nonneg _).trans (hF _))

private theorem Dominates.pow {F : ℂ⟦X⟧} {P : ℝ⟦X⟧}
    (h : Dominates F P) (n : ℕ) : Dominates (F ^ n) (P ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Dominates.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem Dominates.geometric {a : ℂ} {d : ℝ} (h : ‖a‖ ≤ d) :
    Dominates (geometric a) (geometric d) := by
  intro n
  simp only [coeff_geometric, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private theorem dominates_prod {ι : Type*}
    (s : Finset ι) (g : ι → ℂ) (μ : ι → ℕ) (d : ℝ)
    (h : ∀ i ∈ s, ‖g i‖ ≤ d) :
    Dominates (∏ i ∈ s, geometric (g i) ^ μ i) (geometric d ^ ∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty, pow_zero] using Dominates.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact ((Dominates.geometric (h i (Finset.mem_insert_self _ _))).pow (μ i)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem coeff_geometric_pow (d : ℝ) {A : ℕ} (hA : 0 < A) (k : ℕ) :
    coeff k (geometric d ^ A) = d ^ k * ((A + k - 1).choose k : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  rw [geometric, ← map_pow, Nat.succ_eq_add_one, mk_one_pow_eq_mk_choose_add,
    coeff_rescale, coeff_mk]
  congr 2
  rw [show n + 1 + k - 1 = n + k by omega, Nat.choose_symm_add]

/-- The exact reciprocal coefficient bound used in C153 Appendix A.3. The `μ i` are the
multiplicities of the other interpolation nodes, and `d` is a common lower bound for their
complex distances from the selected node. The inverse is taken after translating that node to zero.
-/
theorem norm_coeff_inverse_translated_product_le {ι : Type*}
    (s : Finset ι) (gap : ι → ℂ) (μ : ι → ℕ) (d : ℝ)
    (hd : 0 < d) (hgap : ∀ i ∈ s, d ≤ ‖gap i‖)
    (A : ℕ) (hA : (∑ i ∈ s, μ i) = A) (hpos : 0 < A) (k : ℕ) :
    ‖coeff k ((∏ i ∈ s, (1 + C ((gap i)⁻¹) * X) ^ μ i : ℂ⟦X⟧)⁻¹)‖ ≤
      d⁻¹ ^ k * ((A + k - 1).choose k : ℝ) := by
  have hf : (∏ i ∈ s, (1 + C ((gap i)⁻¹) * X) ^ μ i : ℂ⟦X⟧) =
      linearFactors s (fun i => -(gap i)⁻¹) μ := by
    simp [linearFactors, map_neg, neg_mul, sub_neg_eq_add]
  rw [hf, inverse_linearFactors, ← coeff_geometric_pow d⁻¹ hpos, ← hA]
  apply dominates_prod s (fun i => -(gap i)⁻¹) μ d⁻¹ _ k
  intro i hi
  rw [norm_neg, norm_inv]
  exact inv_anti₀ hd (hgap i hi)

end

end C153.ConfluentSpacing
