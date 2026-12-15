/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualNativeBoostAxial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Boost Product Local Chart. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane Topology
noncomputable section

/-- The three entries used as coordinates near the identity Lorentz matrix. -/
def c179LorentzChartProjection : CoverMatrix →ₗ[ℝ] CoverVector where
  toFun X := ![X 1 2, X 0 2, -X 0 1]
  map_add' X Y := by
    funext i
    fin_cases i <;> norm_num [Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' a X := by
    funext i
    fin_cases i <;> norm_num [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]

theorem c179_chart_projection_axial (w : CoverVector) :
    c179LorentzChartProjection (c179LorentzAxial w) = w := by
  funext i
  fin_cases i <;> norm_num [c179LorentzChartProjection, c179LorentzAxial]

/-- The ordered product of three conjugated native boosts with independent parameters. -/
def c179ActualThreeBoostProduct (p : Fin 3 → PGL(2, ℝ)) (a : Fin 3 → ℝ) : CoverMatrix :=
  c179NativeConjBoostPath (p 0) (a 0) * c179NativeConjBoostPath (p 1) (a 1) *
    c179NativeConjBoostPath (p 2) (a 2)

/-- The three Lorentz chart coordinates of the native boost product. -/
def c179ActualThreeBoostChart (p : Fin 3 → PGL(2, ℝ)) (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  c179LorentzChartProjection (c179ActualThreeBoostProduct p a)

theorem c179_conj_boost_at_one (p : PGL(2, ℝ)) :
    c179NativeConjBoostPath p 1 = 1 := by
  simpa only [Units.val_one, map_one, mul_one, mul_inv_cancel, actual_deck_one] using
    c179_native_conj_boost_path_at_unit p (1 : ℝˣ)

theorem c179_actual_three_boost_chart_center (p : Fin 3 → PGL(2, ℝ)) :
    c179ActualThreeBoostChart p (fun _ => 1) = 0 := by
  change c179LorentzChartProjection
    (c179NativeConjBoostPath (p 0) 1 * c179NativeConjBoostPath (p 1) 1 *
      c179NativeConjBoostPath (p 2) 1) = 0
  simp only [c179_conj_boost_at_one, mul_one]
  funext i
  fin_cases i <;> norm_num [c179LorentzChartProjection, Matrix.one_apply]

/-- The derivative at the identity parameters, formed from the three projected boost tangents. -/
def c179ActualThreeBoostChartDerivative (p : Fin 3 → PGL(2, ℝ)) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (Fintype.linearCombination ℝ (fun i : Fin 3 =>
      c179LorentzChartProjection (c179ActualBoostTangent (p i))))

theorem c179_original_boost_chart_has_surjective_candidate_derivative
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) :
    ∃ g : Fin 3 → Λ,
      Function.Surjective (c179ActualThreeBoostChartDerivative
        (fun i => (g i : PGL(2, ℝ)) * q)) := by
  obtain ⟨B, g, hg⟩ := c179_original_guest_three_conjugate_boost_axes Λ hD q
  let p (i : Fin 3) := (g i : PGL(2, ℝ)) * q
  let c (i : Fin 3) : ℝˣ := Units.mk0 (2 * ((actualDeckMatrix (p i)).det)⁻¹)
    (mul_ne_zero two_ne_zero (inv_ne_zero (c179_actual_deck_det_ne_zero (p i))))
  have hCols : (fun i => c179LorentzChartProjection (c179ActualBoostTangent (p i))) = c • ⇑B := by
    funext i
    change c179LorentzChartProjection (c179ActualBoostTangent (p i)) =
      (2 * ((actualDeckMatrix (p i)).det)⁻¹ : ℝ) • B i
    have hAxis : c179NativeBoostAxis (p i) = B i := hg i
    rw [c179_actual_boost_tangent_axial, map_smul, c179_chart_projection_axial, hAxis]
  refine ⟨g, ?_⟩
  change Function.Surjective (Fintype.linearCombination ℝ
    (fun i => c179LorentzChartProjection (c179ActualBoostTangent (p i))))
  rw [hCols]
  exact LinearMap.injective_iff_surjective.mp
    ((B.linearIndependent.units_smul c).fintypeLinearCombination_injective)

theorem c179_native_boost_chart_positive_local_onto
    (p : Fin 3 → PGL(2, ℝ))
    (hStrict : HasStrictFDerivAt (c179ActualThreeBoostChart p)
      (c179ActualThreeBoostChartDerivative p) (fun _ => 1))
    (hSurj : Function.Surjective (c179ActualThreeBoostChartDerivative p)) :
    c179ActualThreeBoostChart p '' {a : Fin 3 → ℝ | ∀ i, 0 < a i} ∈
      𝓝 (0 : Fin 3 → ℝ) := by
  let A : Set (Fin 3 → ℝ) := {a | ∀ i, 0 < a i}
  have hA : IsOpen A := by
    rw [show A = ⋂ i : Fin 3, {a : Fin 3 → ℝ | 0 < a i} by ext a; simp [A]]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hPos : A ∈ 𝓝 (fun _ : Fin 3 => (1 : ℝ)) := hA.mem_nhds (fun _ => zero_lt_one)
  have hr : (c179ActualThreeBoostChartDerivative p).range = ⊤ := by
    exact LinearMap.range_eq_top.2 hSurj
  have hImage : c179ActualThreeBoostChart p '' A ∈
      Filter.map (c179ActualThreeBoostChart p) (𝓝 (fun _ : Fin 3 => (1 : ℝ))) :=
    Filter.image_mem_map hPos
  rw [hStrict.map_nhds_eq_of_surj hr, c179_actual_three_boost_chart_center] at hImage
  exact hImage

end
end C179Cover
