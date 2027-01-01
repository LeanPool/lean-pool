/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Mass

/-! # Unfolding the page sum into reflected full-space integrals -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem row_sum (i : Fin N) : ∑ j, R i j = 1 := by
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  simp [R,Finset.sum_sub_distrib]
  field_simp
  ring

theorem pages_int {E : Type*} [NormedAddCommGroup E] {F : Point N d → E}
    (m : AEStronglyMeasurable F (μ N d)) (h : ∀ i, Integrable (F ∘ fold i) (half d)) :
    Integrable F (μ N d) := by
  refine integrable_sum_measure (fun i => ?_) ((hasSum_fintype _).summable)
  exact (integrable_map_measure (m.mono_measure (sheet_le d i))
    (fold_cont i).measurable.aemeasurable).mpr (h i)

theorem pages_mem {E : Type*} [NormedAddCommGroup E] {F : Point N d → E}
    (m : AEStronglyMeasurable F (μ N d)) (h : ∀ i, MemLp (F ∘ fold i) 2 (half d)) :
    MemLp F 2 (μ N d) := by
  apply (memLp_two_iff_integrable_sq_norm m).mpr
  exact pages_int (m.norm.pow 2) fun i => (h i).norm.integrable_sq

theorem pages_integral (h : Integrable f (μ N d)) :
    (∫ x, f x ∂μ N d) = ∑ i : Fin N, ∫ u, f (fold i u) ∂half d := by
  rw [μ,integral_sum_measure h,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => integral_map (fold_cont i).measurable.aemeasurable
    (h.aestronglyMeasurable.mono_measure (sheet_le d i))

theorem halves {F : Flat d → ℝ} (h : Integrable F) :
    (∫ v, F v) = (∫ v, F v ∂half d) + ∫ v, F (mirror v) ∂half d := by
  have m : Integrable F ((half d).map mirror) := h.mono_measure
    (by conv_rhs => rw [split_volume d]
        exact Measure.le_iff.mpr fun S _ => by rw [add_apply];exact le_add_self)
  conv_lhs => rw [split_volume d]
  rw [integral_add_measure h.integrableOn m,
    integral_map mirror_preserves.measurable.aemeasurable m.aestronglyMeasurable]

theorem unfold_integral (i : Fin N) {B : Flat d → ℝ} {F : Fin N → Flat d → ℝ}
    (a : Integrable f (μ N d)) (b : Integrable B (half d)) (c : ∀ j, Integrable (F j))
    (p : ∀ j, F j =ᵐ[half d] B)
    (q : ∀ j, ∀ᵐ v ∂half d, f (fold j v) =
      (if i = j then B v else 0) + R i j * F j (mirror v)) :
    (∫ x, f x ∂μ N d) = ∑ j, R i j * ∫ v, F j v := by
  let C (j) := ∫ v, F j (mirror v) ∂half d
  let D := ∫ v, B v ∂half d
  have e (j) : (∫ v, F j v) = D + C j := by rw [halves (c j),integral_congr_ae (p j)]
  have l (j) : (∫ v, f (fold j v) ∂half d) =
      (if i = j then D else 0) + R i j * C j := by
    have r : Integrable (fun v => F j (mirror v)) (half d) :=
      (mirror_preserves.integrable_comp_of_integrable (c j)).restrict
    rw [integral_congr_ae (q j),integral_add _ (r.const_mul _),integral_const_mul]
    · by_cases s : i = j <;> simp [s,D,C]
    by_cases s : i = j <;> simp [s,b]
  rw [pages_integral a]
  simp_rw [l,e,mul_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,row_sum]
  simp

end
end LiYau.Book
