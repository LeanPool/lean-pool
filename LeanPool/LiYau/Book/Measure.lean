/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Reflection

/-! # Lebesgue measure on the glued space and pagewise null sets -/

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

/-- The pushforward of positive half-space volume into one book page. -/
def sheet (d : ℕ) (i : Fin N) := (half d).map (fold i)
/-- The book reference measure obtained by summing the measures of its pages. -/
def μ (N d : ℕ) : Measure (Point N d) := Measure.sum (sheet d)

theorem fold_cont (i : Fin N) : Continuous (fold (d := d) i) := (pair_lip i i).continuous

theorem fold_volume (i : Fin N) (d : ℕ) :
    (volume : Measure (Flat d)).map (fold i) = sheet d i + sheet d i := by
  rw [split_volume d,Measure.map_add _ _ (fold_cont i).measurable,
    Measure.map_map (fold_cont i).measurable mirror_preserves.measurable,
    show fold (d := d) i ∘ mirror = fold i from funext (pair_flip i i)]
  rfl

theorem sheet_le (d : ℕ) (i : Fin N) : sheet d i ≤ μ N d := by
  apply Measure.le_iff.mpr
  intro S h
  rw [μ,Measure.sum_apply _ h]
  exact le_tsum (fun j : Fin N => sheet d j S) i

theorem flat_preserving (d : ℕ) (i : Fin N) :
    MeasurePreserving Point.flat (sheet d i) (half d) := by
  refine ⟨flat_lip.continuous.measurable,?_⟩
  rw [sheet,Measure.map_map flat_lip.continuous.measurable (fold_cont i).measurable]
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with z h
  exact fold_mem _ (show 0 < z.snd from h).le

theorem sheet_ae (i : Fin N) {p : Point N d → Prop} :
    (∀ᵐ x ∂sheet d i, p x) ↔ ∀ᵐ u ∂half d, p (fold i u) := by
  refine ⟨ae_of_ae_map (fold_cont i).measurable.aemeasurable,fun l => ?_⟩
  have b : ∀ᵐ x ∂sheet d i, fold i x.flat = x := by
    rw [sheet,ae_map_iff (p := fun x : Point N d => fold i x.flat =
      x) (fold_cont i).measurable.aemeasurable (measurableSet_eq_fun
      ((fold_cont i).comp flat_lip.continuous).measurable measurable_id)]
    filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with z h
    rw [fold_mem _ (show 0 < z.snd from h).le]
  filter_upwards [b,(flat_preserving d i).quasiMeasurePreserving.ae l] with x e j
  rwa [e] at j

theorem pages_ae {p : Point N d → Prop} :
    (∀ᵐ x ∂μ N d, p x) ↔ ∀ i : Fin N, ∀ᵐ u ∂half d, p (fold i u) := by
  simp only [μ,Measure.ae_sum_iff,sheet_ae]

theorem off_spine (N d : ℕ) : ∀ᵐ x ∂μ N d, 0 < x.flat.snd := by
  refine pages_ae.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with z h
  rw [fold_mem _ (show 0 < z.snd from h).le]
  exact h

end
end LiYau.Book
