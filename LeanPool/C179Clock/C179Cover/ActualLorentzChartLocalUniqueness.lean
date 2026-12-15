/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualBoostProductLocalChart
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Lorentz Chart Local Uniqueness. -/

@[expose] public section
namespace C179Cover

open Matrix
noncomputable section

/-- The open coordinate box that fixes the branch near the identity Lorentz matrix. -/
def c179LorentzChartBox (M : CoverMatrix) : Prop :=
  (1 / 2 : ℝ) < M 0 0 ∧ (1 / 2 : ℝ) < M 1 1 ∧
    |M 0 1| < 1 / 4 ∧ |M 1 0| < 1 / 4

/-- The Lorentz lengths and orthogonality conditions used to recover the chart rows. -/
def c179LorentzChartRows (M : CoverMatrix) : Prop :=
  lorentzPair (M 0) (M 0) = 1 ∧ lorentzPair (M 1) (M 1) = -1 ∧
    lorentzPair (M 0) (M 1) = 0 ∧
    lorentzPair (M 0) (M 2) = 0 ∧ lorentzPair (M 1) (M 2) = 0

private theorem c179_lorentz_chart_first_two_rows
    (M N : CoverMatrix) (hMb : c179LorentzChartBox M) (hNb : c179LorentzChartBox N)
    (hMr : c179LorentzChartRows M) (hNr : c179LorentzChartRows N)
    (hP : c179LorentzChartProjection M = c179LorentzChartProjection N) :
    M 0 = N 0 ∧ M 1 = N 1 := by
  have he12 : M 1 2 = N 1 2 := congrFun hP 0
  have he02 : M 0 2 = N 0 2 := congrFun hP 1
  have he01n : -M 0 1 = -N 0 1 := congrFun hP 2
  have he01 : M 0 1 = N 0 1 := by linarith
  have hMt := hMr.1
  have hNt := hNr.1
  simp only [lorentzPair] at hMt hNt
  rw [← he01, ← he02] at hNt
  have h00p : (M 0 0 - N 0 0) * (M 0 0 + N 0 0) = 0 := by nlinarith only [hMt, hNt]
  have he00 : M 0 0 = N 0 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp h00p).resolve_right (ne_of_gt (by linarith [hMb.1, hNb.1])))
  have hMo := hMr.2.2.1
  have hNo := hNr.2.2.1
  simp only [lorentzPair] at hMo hNo
  rw [← he00, ← he01, ← he02, ← he12] at hNo
  have hOrth : M 0 0 * (M 1 0 - N 1 0) = M 0 1 * (M 1 1 - N 1 1) := by
    nlinarith only [hMo, hNo]
  have hMn := hMr.2.1
  have hNn := hNr.2.1
  simp only [lorentzPair] at hMn hNn
  rw [← he12] at hNn
  have hNorm : (M 1 0 - N 1 0) * (M 1 0 + N 1 0) =
      (M 1 1 - N 1 1) * (M 1 1 + N 1 1) := by nlinarith only [hMn, hNn]
  have hFac : (M 1 1 - N 1 1) *
      (M 0 0 * (M 1 1 + N 1 1) - M 0 1 * (M 1 0 + N 1 0)) = 0 := by
    calc
      _ = M 0 0 * ((M 1 1 - N 1 1) * (M 1 1 + N 1 1) -
          (M 1 0 - N 1 0) * (M 1 0 + N 1 0)) +
          (M 0 0 * (M 1 0 - N 1 0) - M 0 1 * (M 1 1 - N 1 1)) *
            (M 1 0 + N 1 0) := by ring
      _ = 0 := by rw [← hNorm, hOrth, sub_self, sub_self, mul_zero, zero_mul, add_zero]
  have hSumE : 1 < M 1 1 + N 1 1 := by linarith [hMb.2.1, hNb.2.1]
  have hLarge : (1 / 2 : ℝ) < M 0 0 * (M 1 1 + N 1 1) := by
    have hpos := mul_pos (sub_pos.2 hMb.1) (show 0 < M 1 1 + N 1 1 by linarith)
    nlinarith only [hpos, hSumE]
  have hSumD : |M 1 0 + N 1 0| < (1 / 2 : ℝ) :=
    (abs_add_le _ _).trans_lt (by linarith [hMb.2.2.2, hNb.2.2.2])
  have hSmall : M 0 1 * (M 1 0 + N 1 0) < (1 / 8 : ℝ) := by
    calc
      _ ≤ |M 0 1 * (M 1 0 + N 1 0)| := le_abs_self _
      _ = |M 0 1| * |M 1 0 + N 1 0| := abs_mul _ _
      _ ≤ (1 / 4 : ℝ) * |M 1 0 + N 1 0| :=
        mul_le_mul_of_nonneg_right hMb.2.2.1.le (abs_nonneg _)
      _ < _ := by linarith only [hSumD]
  have he11 : M 1 1 = N 1 1 := sub_eq_zero.mp
    ((mul_eq_zero.mp hFac).resolve_right (ne_of_gt (by linarith only [hLarge, hSmall])))
  rw [he11, sub_self, mul_zero] at hOrth
  have he10 : M 1 0 = N 1 0 := sub_eq_zero.mp
    ((mul_eq_zero.mp hOrth).resolve_left (ne_of_gt (by linarith [hMb.1])))
  constructor
  · funext i
    fin_cases i
    · exact he00
    · exact he01
    · exact he02
  · funext i
    fin_cases i
    · exact he10
    · exact he11
    · exact he12

private def c179ChartLastRowConstraints (u v : CoverVector) : CoverMatrix :=
  !![u 0, -u 1, -u 2;
     v 0, -v 1, -v 2;
     u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem c179_chart_constraints_det (u v : CoverVector) :
    (c179ChartLastRowConstraints u v).det =
      lorentzPair u u * lorentzPair v v - (lorentzPair u v) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [c179ChartLastRowConstraints, lorentzPair]
  ring

private theorem c179_chart_last_constraint_det_of_rows (M : CoverMatrix) :
    ((c179ChartLastRowConstraints (M 0) (M 1)).mulVec (M 2)) 2 = M.det := by
  rw [Matrix.det_fin_three]
  simp [c179ChartLastRowConstraints, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

theorem c179_raw_lorentz_chart_injective_on_local_box
    (M N : CoverMatrix) (hMb : c179LorentzChartBox M) (hNb : c179LorentzChartBox N)
    (hMr : c179LorentzChartRows M) (hNr : c179LorentzChartRows N)
    (hMd : M.det = 1) (hNd : N.det = 1)
    (hP : c179LorentzChartProjection M = c179LorentzChartProjection N) : M = N := by
  obtain ⟨h0, h1⟩ := c179_lorentz_chart_first_two_rows M N hMb hNb hMr hNr hP
  let K := c179ChartLastRowConstraints (M 0) (M 1)
  have hK : K.det = -1 := by
    rw [show K.det = (c179ChartLastRowConstraints (M 0) (M 1)).det from rfl,
      c179_chart_constraints_det, hMr.1, hMr.2.1, hMr.2.2.1]
    norm_num
  have hKer : K.mulVec (M 2 - N 2) = 0 := by
    rw [Matrix.mulVec_sub]
    apply sub_eq_zero.mpr
    funext i
    fin_cases i
    · have hM : (K.mulVec (M 2)) 0 = lorentzPair (M 0) (M 2) := by
        simp [K, c179ChartLastRowConstraints, lorentzPair, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_three]
        ring
      have hN : (K.mulVec (N 2)) 0 = lorentzPair (N 0) (N 2) := by
        change ((c179ChartLastRowConstraints (M 0) (M 1)).mulVec (N 2)) 0 = _
        rw [h0, h1]
        simp [c179ChartLastRowConstraints, lorentzPair, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_three]
        ring
      exact (hM.trans hMr.2.2.2.1).trans (hN.trans hNr.2.2.2.1).symm
    · have hM : (K.mulVec (M 2)) 1 = lorentzPair (M 1) (M 2) := by
        simp [K, c179ChartLastRowConstraints, lorentzPair, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_three]
        ring
      have hN : (K.mulVec (N 2)) 1 = lorentzPair (N 1) (N 2) := by
        change ((c179ChartLastRowConstraints (M 0) (M 1)).mulVec (N 2)) 1 = _
        rw [h0, h1]
        simp [c179ChartLastRowConstraints, lorentzPair, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_three]
        ring
      exact (hM.trans hMr.2.2.2.2).trans (hN.trans hNr.2.2.2.2).symm
    · have hM : (K.mulVec (M 2)) 2 = M.det := c179_chart_last_constraint_det_of_rows M
      have hN : (K.mulVec (N 2)) 2 = N.det := by
        change ((c179ChartLastRowConstraints (M 0) (M 1)).mulVec (N 2)) 2 = _
        rw [h0, h1]
        exact c179_chart_last_constraint_det_of_rows N
      exact (hM.trans hMd).trans (hN.trans hNd).symm
  have h2 : M 2 = N 2 := by
    apply sub_eq_zero.mp
    by_contra hz
    have hh := (Matrix.exists_mulVec_eq_zero_iff (M := K)).1 ⟨M 2 - N 2, hz, hKer⟩
    rw [hK] at hh
    exact neg_ne_zero.mpr one_ne_zero hh
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact congrFun h0 j
  · exact congrFun h1 j
  · exact congrFun h2 j

end
end C179Cover
