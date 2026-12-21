/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Average
public import LeanPool.LiYau.L2TimeIntegral

/-! # Kernel-free local smoothing of the semigroup -/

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
namespace Regularity
open Kernel
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel



/-- The heat evolution of a ball indicator normalized by its volume. -/
def meanRow (t : ℝ) (x : X) (s : ℝ) :=
  (μ (ball x s)).toReal⁻¹ • h.heat t (ballInput h d m x s)

omit [μ.IsOpenPosMeasure] hc Dbl hC P in
theorem meanRow_pair (ht : 0 < t) (x : X) (s : ℝ) (v : Lp ℝ 2 μ) :
    inner ℝ (meanRow h d m t x s) v = ⨍ y in ball x s, h.heat t v y ∂μ := by
  rw [meanRow,real_inner_smul_left,h.heat_symm ht.le,ballInput,finite_L2_pair _ _
    (h.intrinsic_ball_finite d m x s),
    setAverage_eq,smul_eq_mul,Measure.real]

theorem heat_bound (hr : 0 < r) (j : r ≤ R) (o : X) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : Lp ℝ 2 μ, ∀ᵐ y ∂μ, y ∈ ball o r →
      |h.heat (r^2) v y| ≤ B * ‖v‖ := by
  obtain ⟨n,ε,_,i,u,q⟩ := nash_parameters hc hC (le_refl (1:ℝ))
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let N := nashBase c 1 ε n
  have pN : 0 < N := nashBase_pos hc i _ _
  have V : 0 < (μ (ball o r)).toReal := G.V_pos o hr
  refine ⟨√(N*c/(μ (ball o r)).toReal),by positivity,fun v => ?_⟩
  rw [← h.j_heatLift v (pow_pos hr 2)]
  apply average_bound h d m hc Dbl hC P hr j o _ (by positivity)
  intro x hx k
  rw [h.j_heatLift v (pow_pos hr 2),← meanRow_pair h d m (pow_pos hr 2)]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  let s := r/2^k
  have hs : 0 < s := by unfold s; positivity
  let φ := fun y => max (min (dist y x) (n*r) - s) 0
  have a : LipschitzWith 1 φ := by
    apply LipschitzWith.max_const
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [dist_sub_right]
    exact ((LipschitzWith.dist_left x).min_const _).dist_le_mul y z
  have b (y : X) : φ y ≤ n*r :=
    max_le ((sub_le_self _ hs.le).trans (min_le_right _ _)) (by positivity)
  have w := (weighted_lower h d m (ballInput h d m x s) a b (fun _ => le_max_right _ _)
    zero_le_one hr).trans (nash_iterate h d m hc Dbl hC P i u le_rfl q a b
      (fun _ => le_max_right _ _) (o:=x) (fun y => max_le ((sub_le_self _ hs.le).trans
        (min_le_left _ _)) dist_nonneg) k hr j rfl
      (fun y hy => max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans (mem_ball.mp hy).le)))
      (fun y => le_max_left _ _))
  have L : (μ (ball o r)).toReal ≤ c*(μ (ball x r)).toReal := by
    simpa [BallData.V,G] using G.volume_move hc Dbl hr j (n:=1) (x:=o) (y:=x)
      (by simpa [dist_comm] using mem_closedBall.mp hx)
  have W : 0 < (μ (ball x r)).toReal := G.V_pos x hr
  have U : 0 < (μ (ball x s)).toReal := G.V_pos x hs
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),meanRow,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr U),mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine w.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ W V]
  convert mul_le_mul_of_nonneg_left L (show 0 ≤ N*(μ (ball x s)).toReal^2 by positivity)
    using 1
  · ring


theorem heat_local (ht : 0 < t) (hR : 0 < R) (o : X) :
    ∃ r M : ℝ, 0 < r ∧ r ≤ R ∧ 0 < M ∧ ∀ v : Lp ℝ 2 μ, ‖v‖ ≤ 1 →
      ∃ g, D.HasOperator (h.heat t v) g ∧
        ∀ᵐ y ∂μ, y ∈ ball o r → |h.heat t v y| ≤ M ∧ |g y| ≤ M := by
  let r := min R (√t/2)
  have hr : 0 < r := by unfold r; positivity
  have j : r ≤ R := min_le_left _ _
  have s : 0 < t-r^2 := by
    nlinarith [sq_sqrt ht.le,show r ≤ √t/2 from min_le_right _ _]
  obtain ⟨B,p,b⟩ := heat_bound h d m hc Dbl hC P hr j o
  refine ⟨r,max B (B*(1/(t-r^2))),hr,j,by positivity,fun v hv => ?_⟩
  obtain ⟨g,i,u⟩ := h.heat_operator_estimate s v
  have e : h.heat t v = h.heat (r^2) (h.heat (t-r^2) v) := by
    rw [← h.heat_add (sq_nonneg _) s.le,add_sub_cancel]
  rw [e]
  refine ⟨_,h.heat_hasOperator i (sq_nonneg _),?_⟩
  filter_upwards [b (h.heat (t-r^2) v),b g] with y hy hz hy'
  exact ⟨le_max_of_le_left ((hy hy').trans (mul_le_of_le_one_right p.le
    ((h.heat_contract _ _).trans hv))),le_max_of_le_right ((hz hy').trans
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ s).mpr (by rw [mul_comm]; exact u.trans hv)) p.le))⟩

end Regularity
end
end LiYau.FormData.IsDirichlet
