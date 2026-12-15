/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FixedBody
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! In dimension two there is a single whole-plane section. Its direction and
offset integrals recover the exact excess for every finite rectifiable
competitor, with factor one. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal

/-- Planar coarea in identity coordinates, including all competitors
measurable in the completed Hausdorff measure. -/
theorem planar_fixedBodyCoarea {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K B : Set (Space 2)} (hK : FullBody K)
    (hrect : Rectifiable 1 B) (hfin : hmeasure 1 B ≠ ∞) :
    Nonempty (FixedBodyCoarea (m := 0) μ (fun _ _ => AffineIsometry.id) K B) := by
  have hvol : (volume : Measure (Space 0)) = Measure.dirac 0 :=
    volume_euclideanSpace_eq_dirac (Fin 0)
  have : IsProbabilityMeasure (volume : Measure (Space 0)) := by
    rw [hvol]
    infer_instance
  obtain ⟨c, r, R, hr, _, hin, _⟩ := fullBody_ball_radii hK
  have hdiam := Metric.diam_mono hin hK.1.isBounded
  rw [Metric.diam_closedBall_eq c hr.le] at hdiam
  let x := (hmeasure 1).real B - (hmeasure 1).real (frontier K) / 2
  refine ⟨{ factor := 1, pos := zero_lt_one, le_one := le_rfl,
            regular := ?_, inner_integrable := ?_, outer_integrable := ?_, coarea := ?_ }⟩
  · apply ae_of_all
    intro ω
    apply ae_of_all
    intro y
    exact Or.inr ⟨hK, hrect, hfin, lt_of_lt_of_le (by positivity) hdiam⟩
  · apply ae_of_all
    intro ω
    change Integrable (fun _ : Space 0 => x)
    exact integrable_const x
  · change Integrable (fun _ : Ω => ∫ _y : Space 0, x) μ
    exact integrable_const _
  · change (∫ _ω : Ω, (∫ _y : Space 0, x) ∂μ) = 1 * x
    simp

end OpaqueSets
