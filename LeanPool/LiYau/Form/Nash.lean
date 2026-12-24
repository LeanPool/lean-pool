/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BallData
public import LeanPool.LiYau.Form.PoincareReal
public import LeanPool.LiYau.Nash.Sum

/-! # A local Nash inequality with a freely adjustable energy coefficient -/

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
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

/-- The covering-number bound obtained by iterating volume doubling. -/
def netCost (c ε : ℝ) (n : ℕ) := c^n * (c*ε^(-logb 2 c))

omit hC P in
theorem net_volume {ε : ℝ} (p : 0 < ε) (u : ε ≤ 1) (hr : 0 < r) (j : r ≤ R)
    {n : ℕ} {x : X} (i : dist x o ≤ n * r) :
    (μ (ball o r)).toReal ≤ netCost c ε n * (μ (ball x (ε*r))).toReal := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  have E := G.volume_move hc Dbl hr j (x:=o) (y:=x) (n:=n) (by rwa [dist_comm])
  have v := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top _ _).ne) (rev_vol3 μ hc Dbl x hr j p u)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at v
  unfold netCost
  rw [mul_assoc]
  exact E.trans (mul_le_mul_of_nonneg_left v (by positivity))

theorem local_nash {ε : ℝ} (p : 0 < ε) (u : ε ≤ 1) (hr : 0 < r) (j : r ≤ R)
    (n : ℕ) (o : X) (a : F) (i : Integrable (D.j a) μ)
    (b : (∫ y, |D.j a y| ∂μ) ≤ M) :
    (∫ y in ball o (n*r), (D.j a y)^2 ∂μ) ≤
      2*(C*(ε*r)^2)*(c^3 * D.energy a a) +
      (2*M*netCost c ε n/(μ (ball o r)).toReal) * (c^3*M) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  have l : 0 < ε*r := by positivity
  have k := (mul_le_of_le_one_left hr.le u).trans j
  obtain ⟨S,hs,hp,q⟩ := finite_net o (n*r) l
  have B := (integral_nonneg (μ:=μ) (fun y => abs_nonneg (D.j a y))).trans b
  have v : 0 < (μ (ball o r)).toReal := G.V_pos o hr
  let H := 2*M*netCost c ε n/(μ (ball o r)).toReal
  have A : 0 ≤ H := by unfold H netCost; positivity
  have L (x : X) (hx : x ∈ S) :
      (∫ y in ball x (ε*r), (D.j a y)^2 ∂μ) ≤
        2*(C*(ε*r)^2) * (∫ y in ball x (ε*r), h.formGamma d a y ∂μ) +
          H * (∫ y in ball x (ε*r), |D.j a y| ∂μ) := by
    have vx : 0 < (μ (ball x (ε*r))).toReal := G.V_pos x l
    have d₀ := net_volume h d m hc Dbl p u hr j (n:=n) (mem_closedBall.mp (hs hx))
    refine (P.mass h d hC l k x a (G.measure_ball_lt_top _ _) vx
      ((setIntegral_le_integral i.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans b)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)))
    unfold H
    rw [div_le_div_iff₀ vx v,mul_assoc (2*M)]
    exact mul_le_mul_of_nonneg_left d₀ (by positivity)
  have f := (sq_L2 (D.j a) EventuallyEq.rfl).1
  refine (G.net_cover_integral q f (Eventually.of_forall fun _ => sq_nonneg _)).trans
    ((Finset.sum_le_sum L).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← h.formGamma_mass d]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (G.net_integral hc Dbl l k hp (h.formGamma_integrable d a)
      (Eventually.of_forall (h.formGamma_nonneg d a))) (by positivity))
    (mul_le_mul_of_nonneg_left ((G.net_integral hc Dbl l k hp i.abs
      (Eventually.of_forall fun _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left b (by positivity))) A)

end Kernel
end
end LiYau.FormData.IsDirichlet
