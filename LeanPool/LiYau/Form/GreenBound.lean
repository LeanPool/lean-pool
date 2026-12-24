/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GreenGap

/-! # Uniform bounds for the local inverse using heat smoothing -/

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
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

/-- The Green function bound obtained from the Nash and spectral gap constants. -/
def greenCost (hc : 1 ≤ c) (hC : 0 ≤ C) :=
  √(nashCost hc hC (le_refl 1)*c^2)*gapCost c C + 1

omit K m Dbl P in
theorem greenCost_pos : 0 < greenCost hc hC := by
  have := gapCost_pos (c:=c) hC
  unfold greenCost
  positivity

theorem green_bound (hr : 0 < r) (j : r ≤ R) {x : X} (hx : x ∈ ball o r)
    (hM : 0 ≤ M) {u : Lp ℝ 2 μ}
    (i : ‖u‖ ^ 2 ≤ (gapCost c C * r ^ 2 * M) ^ 2 * (μ (ball o (2 * r))).toReal) :
    ‖K.row (r^2) x‖ * ‖u‖ + r^2*M ≤ greenCost hc hC * r^2 * M := by
  let G := K.intrinsicShort h d m
  have q : G.V o (2*r) ≤ c^2 * G.V x r := by
    refine (G.volume_double hc Dbl hr j o).trans ?_
    rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine le_trans ?_ (G.volume_double hc Dbl hr j x)
    apply ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    apply measure_mono
    intro y hy
    rw [mem_ball]
    linarith [mem_ball.mp hy,mem_ball.mp hx,dist_triangle y o x,dist_comm o x]
  have g : ‖K.row (r^2) x‖^2 ≤ nashCost hc hC (le_refl 1) / G.V x r := by
    rw [← real_inner_self_eq_norm_sq,K.row_inner (pow_pos hr _) (pow_pos hr _)]
    exact K.nash_diagonal h d m hc Dbl hC P (le_refl 1) hr j x
  have z := gapCost_pos (c:=c) hC
  have e := nashCost_pos hc hC (le_refl 1)
  have f := G.V_pos x hr
  have l : ‖K.row (r^2) x‖ * ‖u‖ ≤
      √(nashCost hc hC (le_refl 1)*c^2) * (gapCost c C * r^2 * M) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    refine (mul_le_mul g (i.trans (mul_le_mul_of_nonneg_left q (sq_nonneg _)))
      (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  exact (add_le_add_left l _).trans_eq (by unfold greenCost; ring)

end Kernel
end
end LiYau.FormData.IsDirichlet
