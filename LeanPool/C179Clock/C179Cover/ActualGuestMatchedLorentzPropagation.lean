/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestMonomial55
public import LeanPool.C179Clock.C179Cover.ActualIndividualLorentz

/-! Appendix E: Actual Guest Matched Lorentz Propagation. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private def c179PhysicalComparisonCoord (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (z : CoverVector) (i : Fin 3) : (Fin 9 → ℝ) →ₗ[ℝ] ℝ where
  toFun s := ((T (c179CoverMatUnflat s)).mulVec z) i
  map_add' a b := by
    change ((T (c179CoverMatUnflat (a + b))).mulVec z) i =
      ((T (c179CoverMatUnflat a)).mulVec z) i + ((T (c179CoverMatUnflat b)).mulVec z) i
    rw [c179CoverMatUnflat.map_add, T.map_add, Matrix.add_mulVec]
    rfl
  map_smul' r a := by
    change ((T (c179CoverMatUnflat (r • a))).mulVec z) i =
      r • ((T (c179CoverMatUnflat a)).mulVec z) i
    rw [c179CoverMatUnflat.map_smul, T.map_smul, Matrix.smul_mulVec]
    rfl

theorem c179_original_matched_comparison_lorentz_all_guest
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ)))
    (g : Λ) (x y : CoverVector) :
    lorentzPair ((T (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec x)
      ((T (actualDeckMatrix (g : PGL(2, ℝ)))).mulVec y) = lorentzPair x y := by
  let C := c179PhysicalComparisonCoord T
  let L : (CoverFeatureIndex → ℝ) →ₗ[ℝ] ℝ :=
    c179CoverFeatureProduct (C x 0) (C y 0) -
      c179CoverFeatureProduct (C x 1) (C y 1) -
      c179CoverFeatureProduct (C x 2) (C y 2) -
      lorentzPair x y • LinearMap.proj (Sum.inl ())
  have hCoord (X : CoverMatrix) (z : CoverVector) (i : Fin 3) :
      C z i (c179CoverMatFlat X) = ((T X).mulVec z) i := by
    change ((T (c179CoverMatUnflat (c179CoverMatFlat X))).mulVec z) i =
      ((T X).mulVec z) i
    rw [c179_cover_unflat_flat]
  have hDefect (X : CoverMatrix) :
      L (c179CoverFeature (c179CoverMatFlat X)) =
        lorentzPair ((T X).mulVec x) ((T X).mulVec y) - lorentzPair x y := by
    simp only [L, LinearMap.sub_apply, c179_cover_feature_product_read,
      LinearMap.smul_apply, LinearMap.proj_apply, c179CoverFeature, smul_eq_mul,
      mul_one, hCoord, lorentzPair]
  have h85 (a : Λ) (ha : a ∈ wordBall (alphabet Λ v₀ D) 85) :
      L (c179NativeGuestFeature Λ a) = 0 := by
    obtain ⟨b, _, hb⟩ := hMatch a ha
    change L (c179CoverFeature (c179CoverMatFlat (actualDeckMatrix (a : PGL(2, ℝ))))) = 0
    rw [hDefect, hb, c179_actual_individual_deck_lorentz (b : PGL(2, ℝ)) x y, sub_self]
  have hAll := c179_native_feature_vanishes_all_of_depth85 Λ v₀ hΛ h0 L h85 g
  change L (c179CoverFeature (c179CoverMatFlat (actualDeckMatrix (g : PGL(2, ℝ))))) = 0 at hAll
  exact sub_eq_zero.mp ((hDefect (actualDeckMatrix (g : PGL(2, ℝ)))).symm.trans hAll)

end
end C179Cover
