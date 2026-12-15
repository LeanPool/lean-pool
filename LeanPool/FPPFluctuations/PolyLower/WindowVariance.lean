/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.PolyLower.GridWindow
public import LeanPool.FPPFluctuations.PolyLower.Variance
public import LeanPool.FPPFluctuations.Fast.Defs
import LeanPool.FPPFluctuations.PolyLower.BadCenters
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean

/-! # The standard deviation of the sum of fast-event indicators -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open FPPFluctuations.Fast FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem indep_indicator_of_disjoint_balls (X : Setting.{u} 1)
    {r : ℝ} {a b : Pt 1} {A B : Set X.Ω}
    (hA : MeasurableSet[X.info (closedBall a r)] A)
    (hB : MeasurableSet[X.info (closedBall b r)] B)
    (hDisj : Disjoint (closedBall a r) (closedBall b r)) :
    A.indicator (fun _ => (1 : ℝ)) ⟂ᵢ[X.P] B.indicator (fun _ => (1 : ℝ)) := by
  let z : Bool → Pt 1 := fun i => if i then b else a
  let G : Bool → Set X.Ω := fun i => if i then B else A
  have hG (i : Bool) : MeasurableSet[X.info (closedBall (z i) r)] (G i) := by
    cases i
    · exact hA
    · exact hB
  have hPair : Pairwise fun i j => Disjoint (closedBall (z i) r) (closedBall (z j) r) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hDisj
    · exact hDisj.symm
    · exact (hij rfl).elim
  have h := (poly_iIndepSet_of_closedBalls X z r G hG hPair).iIndepFun_indicator (β := ℝ) (m :=
    inferInstance)
  exact h.indepFun (show false ≠ true by decide)

/-- The coefficient of `n^(19/10)` in the variance upper bound. -/
def polyIndicatorVarianceFactor (r : ℝ) : ℝ :=
  41 ^ 2 * ((2 / (r / 10) + 3) * (2 / (r / 10) + 5))

/-- The window has order `n^(19/10)` indicators with uniformly bounded dependence degree. -/
theorem variance_window_indicators_le (X : Setting.{u} 1) {r n : ℝ} (hr : 0 < r)
    (hn : 1 ≤ n) (G : GridIndex → Set X.Ω)
    (hG : ∀ i, MeasurableSet[X.info (closedBall (gridPoint (r / 10) i) r)] (G i)) :
    variance (fun ω => ∑ i ∈ polyWindow (r / 10) n, (G i).indicator (fun _ => (1 : ℝ)) ω) X.P ≤
      polyIndicatorVarianceFactor r * n ^ ((19 : ℝ) / 10) := by
  let h := r / 10
  have hh : 0 < h := by dsimp only [h]; positivity
  let s := polyWindow h n
  let N := fun i : GridIndex => gridBox i 20 20
  have hInd (i j : GridIndex) (hj : j ∉ N i) :
      (G i).indicator (fun _ => (1 : ℝ)) ⟂ᵢ[X.P] (G j).indicator (fun _ => (1 : ℝ)) := by
    have hDis : 2 * r < dist (gridPoint h j) (gridPoint h i) := lt_of_not_ge fun hd => hj <| by
      have hscale : h * (20 : ℕ) = 2 * r := by dsimp only [h]; push_cast; ring
      rw [← hscale] at hd
      simpa only [gridFloor_gridPoint h hh] using gridFloor_mem_gridBox_of_dist h hh hd
    exact indep_indicator_of_disjoint_balls X (hG i) (hG j)
      ((closedBall_disjoint_closedBall (by rwa [← two_mul])).symm)
  have hVar := variance_sum_indicators_le_of_dependence s G (P := X.P)
    (fun i _ => (X.info_le _) _ (hG i)) N (41 ^ 2)
    (fun i _ => by dsimp only [N]; rw [card_gridBox]; norm_num) (fun i _ j _ => hInd i j)
  refine hVar.trans ?_
  have hCard := mul_le_mul_of_nonneg_right (polyWindow_card_le hh hn) (by norm_num : (0 : ℝ) ≤
    41 ^ 2)
  have hCard' : (s.card : ℝ) * (41 : ℝ) ^ 2 ≤
      (2 / h + 3) * (2 / h + 5) * n ^ ((19 : ℝ) / 10) * 41 ^ 2 := hCard
  calc
    _ = (s.card : ℝ) * (41 : ℝ) ^ 2 := by norm_num
    _ ≤ _ := hCard'.trans_eq (by dsimp only [polyIndicatorVarianceFactor, h]; ring)

/-- A negative linear covariance sum yields the polynomial fluctuation lower bound. -/
theorem qScale_ge_of_window_covariance (X : Setting.{u} 1) {r n c : ℝ}
    (hr : 0 < r) (hn : 1 ≤ n) (G : GridIndex → Set X.Ω)
    (hG : ∀ i, MeasurableSet[X.info (closedBall (gridPoint (r / 10) i) r)] (G i))
    (hCov : (∑ i ∈ polyWindow (r / 10) n, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P]) ≤
      -c * n) :
    (c / (2 * Real.sqrt (polyIndicatorVarianceFactor r))) * n ^ ((1 : ℝ) / 20) ≤ qScale X n := by
  let s := polyWindow (r / 10) n
  let Y : X.Ω → ℝ := fun ω => ∑ i ∈ s, (G i).indicator (fun _ => 1) ω
  let D := polyIndicatorVarianceFactor r
  have hD : 0 < D := by dsimp only [D, polyIndicatorVarianceFactor]; positivity
  have hI : ∀ i ∈ s, MemLp ((G i).indicator (fun _ => (1 : ℝ))) 2 X.P := fun i _ =>
    (memLp_const (1 : ℝ)).indicator ((X.info_le _) _ (hG i)).nullMeasurableSet
  have hY : MemLp Y 2 X.P := memLp_finsetSum _ hI
  have hF := IsotropicVariance.Infra.TimeConstant.memLp_TRV X n
  have hN := zero_lt_one.trans_le hn
  have hCov' : c * n ≤ |cov[X.TRV n, Y; X.P]| := by
    change (∑ i ∈ s, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P]) ≤ -c * n at hCov
    have hSum : cov[X.TRV n, Y; X.P] =
        ∑ i ∈ s, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P] :=
      covariance_fun_sum_right' hI hF
    rw [hSum]
    linarith only [hCov, neg_le_abs (∑ i ∈ s, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P])]
  have hStdY : Real.sqrt (variance Y X.P) ≤ Real.sqrt D * n ^ ((19 : ℝ) / 20) := by
    have h := Real.sqrt_le_sqrt (variance_window_indicators_le X hr hn G hG)
    change Real.sqrt (variance Y X.P) ≤ Real.sqrt (D * n ^ ((19 : ℝ) / 10)) at h
    rw [Real.sqrt_mul hD.le, Real.sqrt_eq_rpow (x := n ^ _), ← Real.rpow_mul hN.le] at h
    norm_num at h
    exact h
  have hStdF := sqrt_variance_TRV_le_two_mul_qScale X hn
  have hTotal := (hCov'.trans (abs_covariance_le_sqrt_variance_mul hF hY)).trans
    (mul_le_mul hStdF hStdY (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hStdF))
  apply le_of_mul_le_mul_right _ (show 0 < 2 * Real.sqrt D * n ^ ((19 : ℝ) / 20) by positivity)
  have hId : (c / (2 * Real.sqrt D) * n ^ ((1 : ℝ) / 20)) *
      (2 * Real.sqrt D * n ^ ((19 : ℝ) / 20)) = c * n := by
    have hPow : n ^ ((1 : ℝ) / 20) * n ^ ((19 : ℝ) / 20) = n := by
      rw [← Real.rpow_add hN, show (1 : ℝ) / 20 + 19 / 20 = 1 by norm_num, Real.rpow_one]
    rw [mul_mul_mul_comm, div_mul_cancel₀ _ (by positivity), hPow]
  change _ * (2 * Real.sqrt D * n ^ ((19 : ℝ) / 20)) ≤ _
  rw [hId]
  nlinarith only [hTotal]

end FPPFluctuations.PolyLower
