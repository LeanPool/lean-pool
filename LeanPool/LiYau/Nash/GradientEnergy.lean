/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.Gradient

/-! # Weighted energy of a heat kernel row from heat Nash smoothing -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (J : HeatNash h R c 1)
include hc Dbl J
open ShortTimeKernel

/-- The cost of bounding the energy of a heat row. -/
def gradRowCost (hc : 1 ≤ c) := (4+4*(growthRate c)^2)*c*rowNormCost hc

omit K m Dbl J in
theorem gradRowCost_pos : 0 < gradRowCost hc := by
  have := rowNormCost_pos hc
  unfold gradRowCost
  positivity

theorem nash_gradient_energy (hr : 0 < r) (j : r ≤ R) (o : X) {φ : X → ℝ}
    (l : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M) (e : ∀ x, φ x ≤ dist x o) :
    let W := daviesWeight (growthRate c/r) φ
    Integrable (fun x => W x * h.localGamma d (p (r^2) o) x) μ ∧
    (∫ x, W x * h.localGamma d (p (r^2) o) x ∂μ) ≤
      gradRowCost hc / (r^2 * (μ (ball o r)).toReal) := by
  have g : 0 < growthRate c := by linarith [growthRate_one hc]
  let v := K.row ((r/2)^2) o
  let t := r^2-(r/2)^2
  have ht : 0 < t := by unfold t; nlinarith
  let y := h.heatLift v t
  have a : D.j y = K.row (r^2) o := by
    unfold y v
    rw [h.j_heatLift _ ht,K.heat_row (by positivity) ht]
    unfold t
    rw [add_sub_cancel]
  have i : ⇑(D.j y) =ᵐ[μ] p (r^2) o := by rw [a];exact K.row_ae (by positivity) _
  have f : Continuous (p (r^2) o) := (K.spatial _ (pow_pos hr 2)).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨T,E⟩ := h.davies_multiplier d m l b (show 0 ≤ growthRate c/r by positivity)
  obtain ⟨u,w⟩ := h.weighted_gradient d m l E f i
  have z := K.nash_test_norm h d m hc Dbl J hr j o e (a:=T y) (by
    filter_upwards [E y,i] with x hx hy
    rw [hx,hy])
  let B := c*rowNormCost hc/(μ (ball o r)).toReal
  have k := rowNormCost_pos hc
  have pB : 0 ≤ B := by unfold B; positivity
  have p₁ : ‖v‖^2 ≤ B := K.nash_norm_half h d m hc Dbl J hr j o
  have p₂ : ‖D.j (T y)‖^2 ≤ B := z.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left k.le hc) ENNReal.toReal_nonneg)
  have p₃ : ‖D.j y‖^2 ≤ B := by
    unfold y
    rw [h.j_heatLift _ ht]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h.heat_contract _ _) 2).trans p₁
  have p₄ : D.mass (T y) y ≤ B := (real_inner_le_norm (D.j (T y)) (D.j y)).trans
    (by nlinarith [sq_nonneg (‖D.j (T y)‖-‖D.j y‖)])
  have p₅ : D.energy y (T y) ≤ 2*B/r^2 := by
    refine (h.heat_test_bound ht v (T y)).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ht (by positivity)]
    have q : ‖v‖ * ‖D.j (T y)‖ ≤ B := by nlinarith [sq_nonneg (‖v‖-‖D.j (T y)‖)]
    unfold t
    linarith [mul_le_mul_of_nonneg_right q (sq_nonneg r),mul_nonneg pB (sq_nonneg r)]
  refine ⟨u,w.trans ((add_le_add (mul_le_mul_of_nonneg_left p₅ zero_le_two)
    (mul_le_mul_of_nonneg_left p₄ (by positivity : 0 ≤ 4*(growthRate c/r)^2))).trans_eq ?_)⟩
  have hV : 0 < (μ (ball o r)).toReal := (K.intrinsicShort h d m).V_pos o hr
  unfold B gradRowCost
  field_simp
  ring

end Kernel
end
end LiYau.FormData.IsDirichlet
