/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeDeckAction
public import LeanPool.C179Clock.C179Cover.ActualScalarNumeratorNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Null Affine Chart. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The reference future null vector representing the ideal point at infinity. -/
def actualInfinityNull : CoverVector := ![1, 0, 1]

theorem normalized_lorentz_infinity_coordinates (g : A62U5.Deck.RGL) :
    (normalizedLorentz g).mulVec actualInfinityNull =
      ![(g 0 0) ^ 2 + (g 1 0) ^ 2,
        2 * g 0 0 * g 1 0, (g 0 0) ^ 2 - (g 1 0) ^ 2] := by
  funext i
  fin_cases i <;>
    norm_num [normalizedLorentz, actualInfinityNull, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The projective chart carrying the ideal point at infinity to a finite ideal point. -/
def actualFiniteIdealChart (x : ℝ) : A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![x, -1; 1, 0]
    (by norm_num [Matrix.det_fin_two_of])

private theorem actualFiniteIdealChart_det (x : ℝ) :
    |(actualFiniteIdealChart x).det.val| = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change |(!![x, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det| = 1
  norm_num [Matrix.det_fin_two_of]

theorem actual_deck_infinity_to_finite (x : ℝ) :
    (actualDeckMatrix (ProjGenLinGroup.mk (actualFiniteIdealChart x))).mulVec actualInfinityNull =
      ![x ^ 2 + 1, 2 * x, x ^ 2 - 1] := by
  rw [actual_deck_eq_of_normalized _ (actualFiniteIdealChart_det x),
    normalized_lorentz_infinity_coordinates]
  change ![x ^ 2 + (1 : ℝ) ^ 2, 2 * x * 1, x ^ 2 - (1 : ℝ) ^ 2] = _
  norm_num

theorem actual_null_line_native_projective_chart (w : CoverVector) (hw : w ≠ 0)
    (hNull : lorentzPair w w = 0) :
    ∃ (q : PGL(2, ℝ)) (k : ℝ), k ≠ 0 ∧
      w = k • (actualDeckMatrix q).mulVec actualInfinityNull := by
  have hN : w 0 * w 0 - w 1 * w 1 - w 2 * w 2 = 0 := hNull
  by_cases h02 : w 0 = w 2
  · have h1sq : (w 1) ^ 2 = 0 := by rw [h02] at hN; nlinarith
    have h1 := sq_eq_zero_iff.mp h1sq
    have h0 : w 0 ≠ 0 := by
      intro h
      apply hw
      have h2 : w 2 = 0 := h02.symm.trans h
      funext i
      fin_cases i
      · exact h
      · exact h1
      · exact h2
    refine ⟨1, w 0, h0, ?_⟩
    rw [actual_deck_one, Matrix.one_mulVec]
    funext i
    fin_cases i
    · change w 0 = w 0 * 1
      rw [mul_one]
    · change w 1 = w 0 * 0
      rw [h1, mul_zero]
    · change w 2 = w 0 * 1
      simpa only [mul_one] using h02.symm
  · let d := w 0 - w 2
    let x := w 1 / d
    have hd : d ≠ 0 := sub_ne_zero.mpr h02
    have hdx : d * x = w 1 := by
      dsimp only [x]
      field_simp [hd]
    have hxx : d * x ^ 2 = w 0 + w 2 := by
      apply (mul_left_inj' hd).mp
      calc
        (d * x ^ 2) * d = (d * x) ^ 2 := by ring
        _ = (w 1) ^ 2 := by rw [hdx]
        _ = (w 0 + w 2) * d := by dsimp only [d]; nlinarith
    refine ⟨ProjGenLinGroup.mk (actualFiniteIdealChart x), d / 2,
      div_ne_zero hd two_ne_zero, ?_⟩
    rw [actual_deck_infinity_to_finite]
    funext i
    fin_cases i
    · change w 0 = (d / 2) * (x ^ 2 + 1)
      calc
        w 0 = (w 0 + w 2 + d) / 2 := by dsimp only [d]; ring
        _ = _ := by rw [← hxx]; ring
    · change w 1 = (d / 2) * (2 * x)
      calc
        w 1 = d * x := hdx.symm
        _ = _ := by ring
    · change w 2 = (d / 2) * (x ^ 2 - 1)
      calc
        w 2 = (w 0 + w 2 - d) / 2 := by dsimp only [d]; ring
        _ = _ := by rw [← hxx]; ring

theorem actual_infinity_stabilizer_affine (p : PGL(2, ℝ))
    (hFix : ∃ r : ℝ, (actualDeckMatrix p).mulVec actualInfinityNull = r • actualInfinityNull) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ z : ℍ,
      (p • z).re = a * z.re + b ∧ (p • z).im = |a| * z.im := by
  let g := Classical.choose (A62U5.Deck.exists_normalized p)
  have hg : |g.det.val| = 1 ∧ ProjGenLinGroup.mk g = p :=
    Classical.choose_spec (A62U5.Deck.exists_normalized p)
  obtain ⟨r, hr⟩ := hFix
  rw [← hg.2, actual_deck_eq_of_normalized g hg.1, normalized_lorentz_infinity_coordinates] at hr
  have hf0 : (g 0 0) ^ 2 + (g 1 0) ^ 2 = r := by
    have h := congrFun hr (0 : Fin 3)
    change (g 0 0) ^ 2 + (g 1 0) ^ 2 = r * 1 at h
    simpa only [mul_one] using h
  have hf2 : (g 0 0) ^ 2 - (g 1 0) ^ 2 = r := by
    have h := congrFun hr (2 : Fin 3)
    change (g 0 0) ^ 2 - (g 1 0) ^ 2 = r * 1 at h
    simpa only [mul_one] using h
  have hc : g 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hDet : g.det.val = g 0 0 * g 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hc, mul_zero, sub_zero]
  have ha : g 0 0 ≠ 0 := fun h => g.det.ne_zero (by rw [hDet, h, zero_mul])
  have hd : g 1 1 ≠ 0 := fun h => g.det.ne_zero (by rw [hDet, h, mul_zero])
  refine ⟨g 0 0 / g 1 1, g 0 1 / g 1 1, div_ne_zero ha hd, ?_⟩
  intro z
  have hDen : UpperHalfPlane.denom g (z : ℂ) = (g 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom, hc]
  rw [← hg.2, pglMk_smul]
  constructor
  · have hNum : (UpperHalfPlane.num g (z : ℂ)).re = g 0 0 * z.re + g 0 1 := by
      simp [UpperHalfPlane.num, Complex.mul_re]
    rw [UpperHalfPlane.re_smul, hDen, Complex.div_re, hNum]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, mul_zero,
      zero_div, add_zero]
    field_simp [hd]
  · rw [UpperHalfPlane.im_smul_eq_div_normSq, hDen, Complex.normSq_ofReal, hDet, abs_mul,
      abs_div, ← abs_mul_abs_self (g 1 1)]
    have hAbs : |g 1 1| ≠ 0 := abs_ne_zero.mpr hd
    field_simp [hAbs]

theorem original_guest_null_line_affine_chart
    (Λ : Subgroup PGL(2, ℝ)) (w : CoverVector) (hw : w ≠ 0)
    (hNull : lorentzPair w w = 0)
    (hLine : ∀ g : Λ, ∃ r : ℝ, (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w = r • w) :
    ∃ q : PGL(2, ℝ), ∀ g : Λ, ∃ a b : ℝ, a ≠ 0 ∧ ∀ z : ℍ,
      ((q⁻¹ * (g : PGL(2, ℝ)) * q) • z).re = a * z.re + b ∧
      ((q⁻¹ * (g : PGL(2, ℝ)) * q) • z).im = |a| * z.im := by
  obtain ⟨q, k, hk, hRep⟩ := actual_null_line_native_projective_chart w hw hNull
  let u := (actualDeckMatrix q).mulVec actualInfinityNull
  have hwu : w = k • u := hRep
  have hBack : (actualDeckMatrix q⁻¹).mulVec u = actualInfinityNull := by
    change (actualDeckMatrix q⁻¹).mulVec ((actualDeckMatrix q).mulVec actualInfinityNull) = _
    rw [Matrix.mulVec_mulVec, ← actual_deck_mul, inv_mul_cancel, actual_deck_one, Matrix.one_mulVec]
  refine ⟨q, ?_⟩
  intro g
  apply actual_infinity_stabilizer_affine
  obtain ⟨r, hr⟩ := hLine g
  rw [hwu, Matrix.mulVec_smul, smul_comm r k] at hr
  have hMu : (actualDeckMatrix (g : PGL(2, ℝ))).mulVec u = r • u := by
    funext i
    have hi := congrFun hr i
    change k * ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec u i) =
      k * ((r • u) i) at hi
    exact (mul_right_inj' hk).mp hi
  refine ⟨r, ?_⟩
  rw [actual_deck_mul, actual_deck_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (actualDeckMatrix q⁻¹).mulVec ((actualDeckMatrix (g : PGL(2, ℝ))).mulVec u) = _
  rw [hMu, Matrix.mulVec_smul, hBack]

end
end C179Cover
