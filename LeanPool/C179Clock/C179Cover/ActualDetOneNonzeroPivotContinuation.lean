/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualMatchedLocalLorentzCarrier
public import LeanPool.C179Clock.C179Cover.ActualDetOneRationalChartPolynomial
public import LeanPool.C179Clock.C179Cover.ActualComparisonPolynomialDefect
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Det One Nonzero Pivot Continuation. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix Polynomial UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups Polynomial UpperHalfPlane Topology
noncomputable section

/-- The Lorentz matrix of the real determinant-one chart in its three scalar coordinates. -/
def c179DetOneChartRawLorentz (a b c : ℝ) : CoverMatrix :=
  (1 / 2 : ℝ) • c179DoubledLorentz a b c ((1 + b * c) / a)

theorem c179_det_one_chart_raw_actual (a b c : ℝ) (ha : a ≠ 0) :
    c179DetOneChartRawLorentz a b c =
      actualDeckMatrix (ProjGenLinGroup.mk (c179DetOneRationalGL a b c ha)) := by
  let A := c179DetOneRationalGL a b c ha
  have hA : |A.det.val| = 1 := by
    change |(c179DetOneRationalGL a b c ha).det.val| = 1
    rw [c179_det_one_rational_GL_det, abs_one]
  have hd := c179_doubled_lorentz_original A
  change c179DoubledLorentz a b c ((1 + b * c) / a) =
    (2 : ℝ) • normalizedLorentz A at hd
  change (1 / 2 : ℝ) • c179DoubledLorentz a b c ((1 + b * c) / a) =
    actualDeckMatrix (ProjGenLinGroup.mk A)
  rw [actual_deck_eq_of_normalized _ hA, hd, smul_smul]
  norm_num

private theorem c179_rational_eval_lorentz_continuousAt (u b c : ℝ[X]) (x : ℝ)
    (hx : u.eval x ≠ 0) :
    ContinuousAt (fun z : ℝ => fun i j : Fin 3 =>
      c179DetOneChartRawLorentz (u.eval z) (b.eval z) (c.eval z) i j) x := by
  let U (z : ℝ) := u.eval z
  let B (z : ℝ) := b.eval z
  let C (z : ℝ) := c.eval z
  let D (z : ℝ) := (1 + B z * C z) / U z
  have hU : ContinuousAt U x := u.continuousAt
  have hB : ContinuousAt B x := b.continuousAt
  have hC : ContinuousAt C x := c.continuousAt
  have hD : ContinuousAt D x :=
    (continuousAt_const.add (hB.mul hC)).div hU hx
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  change ContinuousAt (fun z : ℝ =>
    ((1 / 2 : ℝ) • c179DoubledLorentz (U z) (B z) (C z) (D z)) i j) x
  fin_cases i <;> fin_cases j <;>
    norm_num [c179DoubledLorentz, Matrix.smul_apply, smul_eq_mul] <;> fun_prop

private theorem c179_det_one_polynomial_chart_actual_local_to_global
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix) (H : Set (Fin 3 → ℝ)) (hH : H ∈ 𝓝 (0 : Fin 3 → ℝ))
    (hLocal : ∀ M : CoverMatrix, c179LorentzChartBox M → c179LorentzChartRows M →
      M.det = 1 → c179LorentzChartProjection M ∈ H →
      ∀ x y : CoverVector, lorentzPair ((T M).mulVec x) ((T M).mulVec y) = lorentzPair x y)
    (u b c : ℝ[X]) (hu : u.eval 0 = 1) (hb : b.eval 0 = 0) (hc : c.eval 0 = 0)
    (a : ℝ) (ha : u.eval a ≠ 0) (x y : CoverVector) :
    let M := c179DetOneChartRawLorentz (u.eval a) (b.eval a) (c.eval a)
    lorentzPair ((T M).mulVec x) ((T M).mulVec y) = lorentzPair x y := by
  let E := Fin 3 → Fin 3 → ℝ
  let F (z : ℝ) : E := fun i j => c179DetOneChartRawLorentz (u.eval z) (b.eval z) (c.eval z) i j
  have hu0 : u.eval 0 ≠ 0 := by rw [hu]; exact one_ne_zero
  have hF : ContinuousAt F 0 := c179_rational_eval_lorentz_continuousAt u b c 0 hu0
  have hF0 : F 0 = ((1 : CoverMatrix) : E) := by
    change c179DetOneChartRawLorentz (u.eval 0) (b.eval 0) (c.eval 0) = (1 : CoverMatrix)
    rw [hu, hb, hc]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [c179DetOneChartRawLorentz, c179DoubledLorentz, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
  have hFentry (i j : Fin 3) : F 0 i j = (1 : CoverMatrix) i j := congrFun (congrFun hF0 i) j
  have hPos : ∀ᶠ z : ℝ in 𝓝 0, u.eval z ≠ 0 :=
    u.continuousAt.eventually (eventually_ne_nhds hu0)
  have e (i j : Fin 3) : ContinuousAt (fun z : ℝ => F z i j) 0 :=
    (continuousAt_pi.1 ((continuousAt_pi.1 hF) i)) j
  have h00 : ∀ᶠ z : ℝ in 𝓝 0, (1 / 2 : ℝ) < F z 0 0 :=
    (e 0 0).eventually (eventually_gt_nhds (by
      change (1 / 2 : ℝ) < F 0 0 0
      rw [hFentry]; norm_num [Matrix.one_apply]))
  have h11 : ∀ᶠ z : ℝ in 𝓝 0, (1 / 2 : ℝ) < F z 1 1 :=
    (e 1 1).eventually (eventually_gt_nhds (by
      change (1 / 2 : ℝ) < F 0 1 1
      rw [hFentry]; norm_num [Matrix.one_apply]))
  have h01 : ∀ᶠ z : ℝ in 𝓝 0, |F z 0 1| < (1 / 4 : ℝ) :=
    (e 0 1).abs.eventually (eventually_lt_nhds (by
      change |F 0 0 1| < (1 / 4 : ℝ)
      rw [hFentry]; norm_num [Matrix.one_apply]))
  have h10 : ∀ᶠ z : ℝ in 𝓝 0, |F z 1 0| < (1 / 4 : ℝ) :=
    (e 1 0).abs.eventually (eventually_lt_nhds (by
      change |F 0 1 0| < (1 / 4 : ℝ)
      rw [hFentry]; norm_num [Matrix.one_apply]))
  let L : E →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap c179LorentzChartProjection
  have hL : ContinuousAt (fun z => L (F z)) 0 := L.continuous.continuousAt.comp hF
  have hL0 : L (F 0) = 0 := by
    change c179LorentzChartProjection (F 0) = 0
    rw [hF0]
    funext j
    fin_cases j <;> norm_num [c179LorentzChartProjection, Matrix.one_apply]
  have hChart : ∀ᶠ z : ℝ in 𝓝 0, c179LorentzChartProjection (F z) ∈ H := by
    have h : H ∈ 𝓝 (L (F 0)) := by rw [hL0]; exact hH
    exact hL.eventually h
  let N := c179DetOneChartPolynomialNumerator u b c
  let s : ℝ[X] := Polynomial.C 2 * u ^ 2
  let P := c179ActualPolynomialDefect T N s x y
  have hEvalS (z : ℝ) : s.eval z = 2 * (u.eval z) ^ 2 := by
    simp only [s, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
  have hEval (z : ℝ) (hz : u.eval z ≠ 0) : N.map (Polynomial.eval z) =
      s.eval z • (F z : CoverMatrix) := by
    change (c179DetOneChartPolynomialNumerator u b c).map (Polynomial.eval z) =
      s.eval z • c179DetOneChartRawLorentz (u.eval z) (b.eval z) (c.eval z)
    rw [hEvalS, c179_det_one_chart_raw_actual _ _ _ hz]
    exact c179_det_one_chart_polynomial_numerator_eval u b c z hz
  have hZero : ∀ᶠ z : ℝ in 𝓝 0, P.eval z = 0 := by
    filter_upwards [hPos, h00, h11, h01, h10, hChart] with z hz hz00 hz11 hz01 hz10 hzChart
    have hBox : c179LorentzChartBox (F z) := ⟨hz00, hz11, hz01, hz10⟩
    have hM : (F z : CoverMatrix) = actualDeckMatrix (ProjGenLinGroup.mk
        (c179DetOneRationalGL (u.eval z) (b.eval z) (c.eval z) hz)) :=
      c179_det_one_chart_raw_actual _ _ _ hz
    have hRow : c179LorentzChartRows (F z) := hM.symm ▸ c179_actual_deck_rows_for_chart _
    have hDet : Matrix.det (F z : CoverMatrix) = 1 := hM.symm ▸
      c179_actual_deck_det_one_of_GL_det_one _ (c179_det_one_rational_GL_det _ _ _ hz)
    have hOrig := hLocal (F z) hBox hRow hDet hzChart x y
    change (c179ActualPolynomialDefect T N s x y).eval z = 0
    rw [c179_actual_polynomial_defect_eval_scaled _ _ _ _ _ _ _ (hEval z hz),
      hOrig, sub_self, mul_zero]
  have hP : P = 0 := c179_real_polynomial_zero_of_neighborhood P hZero
  have hPa : P.eval a = 0 := by rw [hP, Polynomial.eval_zero]
  have hs : s.eval a ≠ 0 := by rw [hEvalS]; exact mul_ne_zero two_ne_zero (pow_ne_zero _ ha)
  have hf := c179_actual_polynomial_defect_eval_scaled T N s x y a (F a) (hEval a ha)
  have hh := hf.symm.trans hPa
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs))

theorem c179_original_matched_positive_orientation_nonzero_pivot
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ)))
    (A : A62U5.Deck.RGL) (hDet : A.det.val = 1) (ha : A 0 0 ≠ 0)
    (x y : CoverVector) :
    let M := actualDeckMatrix (ProjGenLinGroup.mk A)
    lorentzPair ((T M).mulVec x) ((T M).mulVec y) = lorentzPair x y := by
  obtain ⟨H, hH, hLoc⟩ := c179_original_matched_local_full_lorentz_carrier
    Γ Λ u v u' v₀ hΛ h0 t T hMatch
  let a : ℝ[X] := 1 + Polynomial.C (A 0 0 - 1) * Polynomial.X
  let b : ℝ[X] := Polynomial.C (A 0 1) * Polynomial.X
  let c : ℝ[X] := Polynomial.C (A 1 0) * Polynomial.X
  have ha0 : a.eval 0 = 1 := by simp [a]
  have hb0 : b.eval 0 = 0 := by simp [b]
  have hc0 : c.eval 0 = 0 := by simp [c]
  have ha1 : a.eval 1 = A 0 0 := by
    simp only [a, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hb1 : b.eval 1 = A 0 1 := by simp [b]
  have hc1 : c.eval 1 = A 1 0 := by simp [c]
  have ha' : a.eval 1 ≠ 0 := by rw [ha1]; exact ha
  have h := c179_det_one_polynomial_chart_actual_local_to_global
    T H hH hLoc a b c ha0 hb0 hc0 1 ha' x y
  dsimp only at h
  rw [ha1, hb1, hc1, c179_det_one_chart_raw_actual _ _ _ ha,
    c179_det_one_rational_chart_recovers_native A hDet ha] at h
  exact h

end
end C179Cover
