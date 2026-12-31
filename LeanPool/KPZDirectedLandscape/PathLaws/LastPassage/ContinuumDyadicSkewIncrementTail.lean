/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicStationarySymmetries
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetSpatialIncrements
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicZeroEndpointTimeTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeExistence

/-! # Continuum dyadic skew increment tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL

/-- The whole-field symmetries in `dyadicStationary_laws` transfer a strict
zero-endpoint event to the two points of an affine line (DOV `L:mod-sk`). -/
theorem dyadic_affine_time_event
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (hc : IsDyadicSheetCompositionLaw σ)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (I J : DyadicInterval) (a c u : ℝ) :
    P.toMeasure.real {f | u < |dyadicStationary f I
      (a + c * I.val.1.val, a + c * I.val.2.val) - dyadicStationary f J
      (a + c * J.val.1.val, a + c * J.val.2.val)|} =
    P.toMeasure.real {f | u < |f I (0, 0) - f J (0, 0)|} := by
  obtain ⟨Q, hQ, hunique⟩ := existsUnique_dyadicLandscapeLaw σ hc
  have huniq : ∀ R : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ R → R = P := by
    intro R hR
    exact (hunique R hR).trans (hunique P hP).symm
  have hlaws := dyadicStationary_laws σ P hP huniq hdiag hterm hreflect
  let M := P.map dyadicStationary
  let A : Set DyadicLandscape := {f | u < |f I (0, 0) - f J (0, 0)|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval (0, 0)).comp (measurable_pi_apply I)).sub
      ((ContinuousMap.measurable_eval (0, 0)).comp (measurable_pi_apply J))).abs
  -- The two forward maps carry the origin to the required affine coordinates.
  have hshift : (M.toMeasure.map (dyadicSpatialShift a)).map (dyadicStationaryShear c) =
      M.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hlaws.2.1 a,
      ← ProbabilityMeasure.toMeasure_map, hlaws.2.2.2 c]
  have hmap := congrArg (fun μ : Measure DyadicLandscape => μ.real A) hshift
  rw [map_measureReal_apply (measurable_dyadicStationaryShear c) hA,
    map_measureReal_apply (measurable_dyadicSpatialShift a)
      ((measurable_dyadicStationaryShear c) hA)] at hmap
  have hraw : M.toMeasure.real A = P.toMeasure.real
      {f | u < |f I (0, 0) - f J (0, 0)|} := by
    change (P.toMeasure.map dyadicStationary).real A = _
    rw [map_measureReal_apply measurable_dyadicStationary hA]
    congr 1
    ext f
    simp [A, dyadicStationary]
  rw [hraw] at hmap
  change (P.toMeasure.map dyadicStationary).real _ = _ at hmap
  rw [map_measureReal_apply measurable_dyadicStationary
    ((measurable_dyadicSpatialShift a) ((measurable_dyadicStationaryShear c) hA))] at hmap
  convert hmap using 1; congr 1; ext f;
    simp [A, dyadicSpatialShift, dyadicStationaryShear, airySheetDiagonalShift, add_comm]

/-- DOV `L:mod-sk`: the Gaussian spatial estimate and the zero-endpoint
estimate combine along the affine line through the second pair of endpoints.
The sheet composition and symmetry inputs are those of
`existsUnique_dyadicLandscapeLaw` and `preliminaryAirySheet_limit_symmetries`. -/
theorem dyadicLandscape_skew_increment_tail
    (L : ProbabilityMeasure LineEnsemble) (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hσ : IsAirySheetLaw L σ) (hc : IsDyadicSheetCompositionLaw σ)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (hGaussian : ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ (t s m : ℝ), 0 < s → 0 < m →
      L.toMeasure.real {F | m * Real.sqrt s <
        |(F 0 t + t^2) - (F 0 (t+s) + (t+s)^2)|} ≤ c * Real.exp (-a*m^2))
    (hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (hexcess : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (I J : DyadicInterval) (x₁ y₁ x₂ y₂ m ℓ : ℝ),
      0 < m → 0 < ℓ →
      let c := (y₂ - x₂) / (J.val.2.val - J.val.1.val)
      let a := x₂ - c * J.val.1.val
      let xhat := a + c * I.val.1.val
      let yhat := a + c * I.val.2.val
      let τ := max |I.val.1.val - J.val.1.val| |I.val.2.val - J.val.2.val|
      let χ := max |x₁ - xhat| |y₁ - yhat|
      P.toMeasure.real {f | m * τ ^ ((1 : ℝ) / 3) + ℓ * Real.sqrt χ <
        |dyadicStationary f I (x₁, y₁) - dyadicStationary f J (x₂, y₂)|} ≤
        C * Real.exp (-D * m ^ ((3 : ℝ) / 2)) + C * Real.exp (-D * ℓ ^ 2) := by
  obtain ⟨Cs, Ds, hCs, hDs, hspatial⟩ :=
    dyadic_airySheet_spatial_increment_tail L σ hσ hreflect hGaussian P hP
  obtain ⟨Ct, Dt, hCt, hDt, htime⟩ :=
    dyadicLandscape_zero_endpoint_time_tail σ hunit hexcess
  let C := max Cs Ct
  let D := min Ds Dt
  refine ⟨C, D, hCs.trans_le (le_max_left _ _), lt_min hDs hDt, ?_⟩
  intro I J x₁ y₁ x₂ y₂ m ℓ hm hℓ
  dsimp only
  let c := (y₂ - x₂) / (J.val.2.val - J.val.1.val)
  let a := x₂ - c * J.val.1.val
  let xhat := a + c * I.val.1.val
  let yhat := a + c * I.val.2.val
  let τ := max |I.val.1.val - J.val.1.val| |I.val.2.val - J.val.2.val|
  let χ := max |x₁ - xhat| |y₁ - yhat|
  have hx : a + c * J.val.1.val = x₂ := by dsimp [a]; ring
  have hy : a + c * J.val.2.val = y₂ := by
    dsimp [a, c]
    have hden : J.val.2.val - J.val.1.val ≠ 0 := ne_of_gt (sub_pos.mpr J.property)
    field_simp
    ring
  -- Triangle inequality covers the strict event by the two strict leg events.
  let A : Set DyadicLandscape := {f | ℓ * Real.sqrt χ <
    |dyadicStationary f I (x₁, y₁) - dyadicStationary f I (xhat, yhat)|}
  let B : Set DyadicLandscape := {f | m * τ ^ ((1 : ℝ) / 3) <
    |dyadicStationary f I (xhat, yhat) - dyadicStationary f J (x₂, y₂)|}
  have hcover : {f | m * τ ^ ((1 : ℝ) / 3) + ℓ * Real.sqrt χ <
      |dyadicStationary f I (x₁, y₁) - dyadicStationary f J (x₂, y₂)|} ⊆ A ∪ B := by
    intro f hf
    change m * τ ^ ((1 : ℝ) / 3) + ℓ * Real.sqrt χ < |dyadicStationary f I (x₁,
      y₁) - dyadicStationary f J (x₂, y₂)| at hf
    change _ ∨ _
    by_contra! h
    change ¬ (ℓ * Real.sqrt χ < |dyadicStationary f I (x₁, y₁) - dyadicStationary f I (xhat, yhat)|)
      ∧ ¬ (m * τ ^ ((1 : ℝ) / 3) < |dyadicStationary f I (xhat, yhat) - dyadicStationary f J (x₂,
      y₂)|) at h
    have h₁ := le_of_not_gt h.1
    have h₂ := le_of_not_gt h.2
    have ht := abs_sub_le (dyadicStationary f I (x₁, y₁))
      (dyadicStationary f I (xhat, yhat)) (dyadicStationary f J (x₂, y₂))
    linarith only [h₁, h₂, ht, hf]
  have hs : P.toMeasure.real A ≤ Cs * Real.exp (-Ds * ℓ ^ 2) := by
    simpa only [A, χ, dyadicStationary, add_apply, ContinuousMap.coe_mk] using
      hspatial I x₁ y₁ xhat yhat ℓ hℓ
  have ht : P.toMeasure.real B ≤ Ct * Real.exp (-Dt * m ^ ((3 : ℝ) / 2)) := by
    have he := dyadic_affine_time_event σ P hP hc hdiag hterm hreflect I J a c
      (m * τ ^ ((1 : ℝ) / 3))
    rw [hx, hy] at he
    exact he.le.trans (htime P hP I J m hm.le)
  have hspace : Cs * Real.exp (-Ds * ℓ ^ 2) ≤ C * Real.exp (-D * ℓ ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left Cs Ct) (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg ℓ)))
      (le_of_lt (hCs.trans_le (le_max_left Cs Ct)))
  have hclock : Ct * Real.exp (-Dt * m ^ ((3 : ℝ) / 2)) ≤
      C * Real.exp (-D * m ^ ((3 : ℝ) / 2)) := by
    refine (mul_le_mul_of_nonneg_right (le_max_right Cs Ct) (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg hm.le _)))
      (le_of_lt (hCt.trans_le (le_max_right Cs Ct)))
  exact (measureReal_mono hcover).trans ((measureReal_union_le A B).trans (by linarith))

end PathLaws.DL
