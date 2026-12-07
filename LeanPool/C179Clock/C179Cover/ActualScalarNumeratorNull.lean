/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
public import LeanPool.C179Clock.C179Cover.FiniteCoordinateZeroNull
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Scalar Numerator Null. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane MeasureTheory Set
open scoped UpperHalfPlane MeasureTheory
noncomputable section

/-- The four real coordinates of an ordered pair of upper-half-plane ports. -/
abbrev ActualCoverCoord := Fin 4 → ℝ

/-- The Lorentz lift of a port after removing its scalar denominator. -/
def clearedPort (x y : ℝ) : CoverVector :=
  ![x ^ 2 + y ^ 2 + 1, 2 * x, x ^ 2 + y ^ 2 - 1]

/-- The polynomial numerator of the Lorentz matrix readout in the four port coordinates. -/
def actualScalarNumerator (X : CoverMatrix) (z : ActualCoverCoord) : ℝ :=
  lorentzPair (clearedPort (z 0) (z 1)) (X.mulVec (clearedPort (z 2) (z 3)))

theorem actual_scalar_numerator_identity (X : CoverMatrix) (u v : ℍ) :
    actualScalarNumerator X ![u.re, u.im, v.re, v.im] =
      (4 * u.im * v.im) * coverScalar u v X := by
  simp [actualScalarNumerator, clearedPort, lorentzPair, coverScalar, futurePort,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  field_simp [u.im_ne_zero, v.im_ne_zero]
  ring

theorem actual_chart_zero_iff_scalar (X : CoverMatrix) (z : A62U5.Deck.Chart) :
    actualScalarNumerator X z.val = 0 ↔
      coverScalar (A62U5.Deck.leftPort z) (A62U5.Deck.rightPort z) X = 0 := by
  let u := A62U5.Deck.leftPort z
  let v := A62U5.Deck.rightPort z
  have hcoord : (![u.re, u.im, v.re, v.im] : ActualCoverCoord) = z.val := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
  have h := actual_scalar_numerator_identity X u v
  rw [hcoord] at h
  change actualScalarNumerator X z.val = 0 ↔ coverScalar u v X = 0
  rw [h, mul_eq_zero]
  have hpos : 0 < 4 * u.im * v.im :=
    mul_pos (mul_pos (by norm_num) u.im_pos) v.im_pos
  exact or_iff_right hpos.ne'

private theorem continuous_cleared_coordinate {α : Type*} [TopologicalSpace α]
    {a b : α → ℝ} (ha : Continuous a) (hb : Continuous b) (i : Fin 3) :
    Continuous (fun z => clearedPort (a z) (b z) i) := by
  fin_cases i
  · exact ((ha.pow 2).add (hb.pow 2)).add continuous_const
  · exact continuous_const.mul ha
  · exact ((ha.pow 2).add (hb.pow 2)).sub continuous_const

theorem actual_scalar_numerator_continuous (X : CoverMatrix) :
    Continuous (actualScalarNumerator X) := by
  have hL (i : Fin 3) :
      Continuous (fun z : ActualCoverCoord => clearedPort (z 0) (z 1) i) :=
    continuous_cleared_coordinate (continuous_apply 0) (continuous_apply 1) i
  have hR (i : Fin 3) :
      Continuous (fun z : ActualCoverCoord => clearedPort (z 2) (z 3) i) :=
    continuous_cleared_coordinate (continuous_apply 2) (continuous_apply 3) i
  have hM (i : Fin 3) :
      Continuous (fun z : ActualCoverCoord => X.mulVec (clearedPort (z 2) (z 3)) i) := by
    have hterm (j : Fin 3) :
        Continuous (fun z : ActualCoverCoord => X i j * clearedPort (z 2) (z 3) j) :=
      (continuous_const : Continuous (fun _ : ActualCoverCoord => X i j)).mul (hR j)
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    exact (((hterm 0).add (hterm 1)).add (hterm 2))
  exact (((hL 0).mul (hM 0)).sub ((hL 1).mul (hM 1))).sub ((hL 2).mul (hM 2))

private theorem analytic_cleared_coordinate {a b : ℝ → ℝ} {r : ℝ}
    (ha : AnalyticAt ℝ a r) (hb : AnalyticAt ℝ b r) (i : Fin 3) :
    AnalyticAt ℝ (fun t => clearedPort (a t) (b t) i) r := by
  fin_cases i
  · exact ((ha.pow 2).add (hb.pow 2)).add analyticAt_const
  · exact analyticAt_const.mul ha
  · exact ((ha.pow 2).add (hb.pow 2)).sub analyticAt_const

theorem actual_scalar_numerator_section_analytic (X : CoverMatrix)
    (z : ActualCoverCoord) (i : Fin 4) :
    AnalyticOnNhd ℝ (fun t : ℝ => actualScalarNumerator X (Function.update z i t)) univ := by
  intro r _
  have hCoord (j : Fin 4) :
      AnalyticAt ℝ (fun t : ℝ => Function.update z i t j) r := by
    by_cases h : j = i
    · subst j
      rw [show (fun t : ℝ => Function.update z i t i) = id from funext (fun t => by simp [id])]
      exact analyticAt_id
    · simpa only [Function.update_of_ne h] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => z j) r)
  let U (t : ℝ) := Function.update z i t
  have hL (j : Fin 3) : AnalyticAt ℝ (fun t => clearedPort (U t 0) (U t 1) j) r :=
    analytic_cleared_coordinate (hCoord 0) (hCoord 1) j
  have hR (j : Fin 3) : AnalyticAt ℝ (fun t => clearedPort (U t 2) (U t 3) j) r :=
    analytic_cleared_coordinate (hCoord 2) (hCoord 3) j
  have hM (j : Fin 3) : AnalyticAt ℝ (fun t => X.mulVec (clearedPort (U t 2) (U t 3)) j) r := by
    have hterm (k : Fin 3) :
        AnalyticAt ℝ (fun t => X j k * clearedPort (U t 2) (U t 3) k) r :=
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => X j k) r).mul (hR k)
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    exact (((hterm 0).add (hterm 1)).add (hterm 2))
  exact (((hL 0).mul (hM 0)).sub ((hL 1).mul (hM 1))).sub ((hL 2).mul (hM 2))

theorem actual_scalar_numerator_zero_null (X : CoverMatrix) (hX : X ≠ 0) :
    (volume : Measure ActualCoverCoord) {z | actualScalarNumerator X z = 0} = 0 := by
  apply finite_coordinate_zero_null (actualScalarNumerator X)
    (actual_scalar_numerator_continuous X).measurable (actual_scalar_numerator_section_analytic X)
  obtain ⟨u, v, huv⟩ := original_scalar_not_identically_zero X hX
  refine ⟨![u.re, u.im, v.re, v.im], ?_⟩
  rw [actual_scalar_numerator_identity]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) u.im_ne_zero) v.im_ne_zero) huv

theorem actual_scalar_numerators_countable_ae {ι : Type*} [Countable ι]
    (X : ι → CoverMatrix) (hX : ∀ i, X i ≠ 0) :
    ∀ᵐ z ∂(volume : Measure ActualCoverCoord), ∀ i, actualScalarNumerator (X i) z ≠ 0 :=
  ae_all_iff.2 (fun i => measure_eq_zero_iff_ae_notMem.1
    (actual_scalar_numerator_zero_null (X i) (hX i)))

end
end C179Cover
