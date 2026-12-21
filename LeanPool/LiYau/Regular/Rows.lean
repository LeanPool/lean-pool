/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Decay
public import LeanPool.LiYau.ContinuousKernel

/-! # Continuous L² rows obtained as the norm limit of ball averages -/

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
variable {v : Lp ℝ 2 μ} {b ε : ℝ} {x : X}


omit m [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [μ.Regular] [SigmaFinite μ]
    [μ.IsOpenPosMeasure] in
theorem norm_test (p : 0 ≤ ε) (l : ∀ u : Lp ℝ 2 μ, ‖u‖ ≤ 1 → inner ℝ v u ≤ ε) :
    ‖v‖ ≤ ε := by
  by_cases z : v = 0
  · simpa [z]
  have q := norm_pos_iff.mpr z
  have E := l (‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr q),inv_mul_cancel₀ q.ne'])
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ q.ne',
    one_mul] at E

/-- The mean kernel row over a ball of dyadically decreasing radius. -/
def approx (t : ℝ) (x : X) (n : ℕ) := meanRow h d m t x ((1/2)^n)

theorem approx_mem (ht : 0 < t)
    (e : ∀ᵐ y ∂μ, y ∈ ball o r → h.heat t v y ∈ Icc b (b + ε)) (i : x ∈ ball o r) :
    ∀ᶠ n in atTop, inner ℝ (approx h d m t x n) v ∈ Icc b (b+ε) := by
  have p := sub_pos.mpr (mem_ball.mp i)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually (gt_mem_nhds p)] with n hn
  have q : ball x ((1/2)^n) ⊆ ball o r := by
    intro y hy
    exact mem_ball.mpr (by linarith [dist_triangle y x o,mem_ball.mp hy])
  rw [approx,meanRow_pair h d m ht]
  apply (convex_Icc b (b+ε)).set_average_mem isClosed_Icc
    (measure_ball_pos _ _ (by positivity)).ne' (h.intrinsic_ball_finite d m _ _).ne _
    (finite_L2_set _ (h.intrinsic_ball_finite d m _ _))
  rw [ae_restrict_iff' measurableSet_ball]
  exact e.mono (fun _ hx hy => hx (q hy))

theorem approx_cauchy (H : Oscillation h) (ht : 0 < t) (o : X) :
    CauchySeq (approx h d m t o) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨r,p,q⟩ := H t ht o (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually (gt_mem_nhds p))
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_test (half_pos he).le ?_) (half_lt_self he)
  intro v hv
  obtain ⟨b,e⟩ := q v hv
  have E (k : ℕ) (hk : N ≤ k) : inner ℝ (approx h d m t o k) v ∈ Icc b (b+ε/2) := by
    rw [approx,meanRow_pair h d m ht]
    apply (convex_Icc b _).set_average_mem isClosed_Icc
      (measure_ball_pos _ _ (by positivity)).ne' (h.intrinsic_ball_finite d m _ _).ne _
      (finite_L2_set _ (h.intrinsic_ball_finite d m _ _))
    rw [ae_restrict_iff' measurableSet_ball]
    exact e.mono (fun _ hx hy => hx (ball_subset_ball (hN k hk).le hy))
  rw [inner_sub_left]
  linarith [(E i hi).2,(E j hj).1]

/-- The limiting kernel row obtained from the shrinking-ball averages. -/
def row (t : ℝ) (o : X) := limUnder atTop (approx h d m t o)

theorem row_mem (H : Oscillation h) (ht : 0 < t)
    (e : ∀ᵐ y ∂μ, y ∈ ball o r → h.heat t v y ∈ Icc b (b + ε)) (i : x ∈ ball o r) :
    inner ℝ (row h d m t x) v ∈ Icc b (b+ε) := by
  have l : Tendsto (approx h d m t x) atTop (𝓝 (row h d m t x)) :=
    (approx_cauchy h d m H ht x).tendsto_limUnder
  exact isClosed_Icc.mem_of_tendsto (l.inner tendsto_const_nhds)
    (approx_mem h d m ht e i)

theorem row_continuous (H : Oscillation h) (ht : 0 < t) : Continuous (row h d m t) := by
  rw [Metric.continuous_iff]
  intro o ε he
  obtain ⟨r,p,q⟩ := H t ht o (ε/2) (half_pos he)
  refine ⟨r,p,fun x hx => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_test (half_pos he).le ?_) (half_lt_self he)
  intro v hv
  obtain ⟨b,e⟩ := q v hv
  rw [inner_sub_left]
  linarith [(row_mem h d m H ht e (mem_ball.mpr hx)).2,
    (row_mem h d m H ht e (mem_ball_self p)).1]

end Regularity
end
end LiYau.FormData.IsDirichlet
