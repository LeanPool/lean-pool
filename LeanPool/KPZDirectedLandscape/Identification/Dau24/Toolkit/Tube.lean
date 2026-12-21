/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHUniformChordTube
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability

/-!
# Dau24 toolkit: the chord tube of a Brownian bridge (DAU-TUBE)

Plan node DAU-TUBE (DAU24-PLAN §4.1; Dau24 page 17, the bound `P(sup |B| ≤ 1/2) ≥ e^{-ct}` and
its use for `μ_B(A_{2M+3})`). For a variance-`v` Brownian bridge on `[a, b]` and a radius
`ρ > 0`, the probability that the bridge stays within `ρ` of its chord is a positive number
`p` that does not depend on the endpoints.

The endpoint independence is pathwise (`dau24_brownianBridgePath_eq_add_chord`); positivity is
the package's `ch_bridge_chord_tube_uniform_lower` after the spatial scaling by `sqrt v`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

private theorem measurableSet_ball_chord {a b : ℝ} (hab : a < b) (x y ρ : ℝ) :
    MeasurableSet {X : C(Set.Icc a b, ℝ) | ‖X - brownianBridgePath hab x y 0‖ < ρ} :=
  measurableSet_lt (by fun_prop) measurable_const

/-- **DAU-TUBE.** The variance-`v` bridge on `[a, b]` stays within `ρ` of its chord with a
positive probability `p`, the same for all endpoints. -/
theorem dau24_bridge_chord_tube_eq (v : ℝ≥0) (hv : 0 < v) {a b : ℝ} (hab : a < b)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ p : ℝ≥0∞, 0 < p ∧ ∀ x y : ℝ,
      (brownianBridgeLaw hab x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc a b, ℝ)) {X | ‖X - brownianBridgePath hab x y 0‖ < ρ} = p := by
  have hsv : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  set W := standardWienerPathLaw
  refine ⟨(brownianBridgeLaw hab 0 0 W : Measure C(Set.Icc a b, ℝ))
    {X | ‖X - brownianBridgePath hab 0 0 0‖ < ρ / Real.sqrt (v : ℝ)}, ?_, ?_⟩
  · -- Positivity is the package's uniform chord tube bound at endpoints zero.
    obtain ⟨q, hq, -, hqle⟩ := ch_bridge_chord_tube_uniform_lower (b - a)
      (ρ / Real.sqrt (v : ℝ)) (sub_pos.2 hab) (div_pos hρ hsv)
    exact hq.trans_le (hqle hab le_rfl 0 0)
  · intro x y
    have hW0 : (brownianBridgeLaw hab 0 0 W : Measure C(Set.Icc a b, ℝ)) =
        (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hab 0 0) := rfl
    rw [dau24_brownianBridgeLaw_scaled_eq_map, hW0,
      Measure.map_apply (dau24_measurable_brownianBridgePath_smul hab x y _)
        (measurableSet_ball_chord hab x y ρ),
      Measure.map_apply (measurable_brownianBridgePath hab 0 0)
        (measurableSet_ball_chord hab 0 0 _)]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [dau24_brownianBridgePath_eq_add_chord hab x y, add_sub_cancel_right,
      dau24_brownianBridgePath_eq_add_chord hab 0 0 w, add_sub_cancel_right,
      dau24_brownianBridgePath_zero_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hsv,
      lt_div_iff₀ hsv, mul_comm]

end KPZIdentification.Dau24.Toolkit
