/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Boxes
import Mathlib.Algebra.Order.Chebyshev

/-! Finite incidence estimates and the second moment of an orthogonal sum. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem reg_integral_sq_sum_of_orthogonal {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (E : Finset κ) (X : κ → Ω → ℝ)
    (hi : ∀ e ∈ E, ∀ f ∈ E, Integrable (fun ω => X e ω * X f ω) P)
    (hz : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (∫ ω, X e ω * X f ω ∂P) = 0) :
    (∫ ω, (∑ e ∈ E, X e ω) ^ 2 ∂P) = ∑ e ∈ E, ∫ ω, X e ω ^ 2 ∂P := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum E (fun e he => integrable_finsetSum E (fun f hf => hi e he f hf))]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [integral_finsetSum E (fun f hf => hi e he f hf)]
  exact Finset.sum_eq_single_of_mem e he (fun f hf hfe => hz e he f hf hfe.symm)

open Classical in
/-- The union of the test boxes for a column and a finite set of centers. -/
@[expose] noncomputable def regFreshUnion (Y : Finset ℤ) (i : ℤ) (b : ℕ) : Finset (Edge 1) :=
  Y.biUnion fun y => regVarianceFinset i y b

open Classical in
/-- The total coefficient of an edge after collecting its appearances in the boxes. -/
@[expose] noncomputable def regFreshCoeff (Y : Finset ℤ) (i : ℤ) (b : ℕ) (p : ℤ → ℝ)
    (e : Edge 1) : ℝ :=
  ∑ y ∈ Y.filter (fun y => e ∈ regVarianceFinset i y b), p y

open Classical in
private theorem reg_freshUnion_filter (Y : Finset ℤ) (i : ℤ) (b : ℕ) {y : ℤ}
    (hy : y ∈ Y) :
    (regFreshUnion Y i b).filter (fun e => e ∈ regVarianceFinset i y b) =
      regVarianceFinset i y b := by
  classical
  ext e
  rw [Finset.mem_filter]
  exact ⟨And.right, fun he => ⟨Finset.mem_biUnion.mpr ⟨y, hy, he⟩, he⟩⟩

theorem reg_sum_boxes_eq_sum_freshUnion (Y : Finset ℤ) (i : ℤ) (b : ℕ) (p : ℤ → ℝ)
    (B : Edge 1 → ℝ) :
    ∑ y ∈ Y, p y * ∑ e ∈ regVarianceFinset i y b, B e =
      ∑ e ∈ regFreshUnion Y i b, regFreshCoeff Y i b p e * B e := by
  classical
  symm
  simp only [regFreshCoeff, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mul_sum]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, reg_freshUnion_filter Y i b hy]

theorem reg_sum_freshCoeff_sq_le (Y : Finset ℤ) (i : ℤ) (b : ℕ) (hb : 1 ≤ b) (p : ℤ → ℝ) :
    ∑ e ∈ regFreshUnion Y i b, regFreshCoeff Y i b p e ^ 2 ≤
      (1764 : ℝ) * (b : ℝ) ^ 3 * ∑ y ∈ Y, p y ^ 2 := by
  classical
  let E := regFreshUnion Y i b
  let Yₑ := fun e => Y.filter (fun y => e ∈ regVarianceFinset i y b)
  calc
    ∑ e ∈ E, regFreshCoeff Y i b p e ^ 2 ≤
        ∑ e ∈ E, (21 * (b : ℝ)) * ∑ y ∈ Yₑ e, p y ^ 2 := by
      refine Finset.sum_le_sum fun e _ =>
        (sq_sum_le_card_mul_sum_sq (s := Yₑ e) (f := p)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact_mod_cast reg_card_variance_centers_le Y i b hb e
    _ = (21 * (b : ℝ)) * ∑ y ∈ Y, ((regVarianceFinset i y b).card : ℝ) * p y ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Yₑ, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_filter, show E = regFreshUnion Y i b from rfl,
        reg_freshUnion_filter Y i b hy, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (21 * (b : ℝ)) * ∑ y ∈ Y, (84 * (b : ℝ) ^ 2) * p y ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
      exact_mod_cast reg_card_varianceFinset_le i y b hb
    _ = _ := by rw [← Finset.mul_sum]; ring

end FPPLattice
