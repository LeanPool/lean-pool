/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanError
public import LeanPool.LiYau.Form.ChainRow
public import LeanPool.LiYau.PowerChain

/-! # Local derivative bounds for the regularized elliptic chain -/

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
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel

variable {r t : ℝ} {o x : X} {U : Set X} {a : ℕ → F} {χ g : X → ℝ}
  {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

omit K m hc Dbl hC W hR [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] [μ.Regular] [SigmaFinite μ] [CompleteSpace X] [μ.IsOpenPosMeasure]
    [CompleteSpace F] in
theorem inner_support_bound {v w : Lp ℝ 2 μ} (i : MeasurableSet U) (j : μ U < ⊤)
    (e : ∀ᵐ y ∂μ, |w y| ≤ M ∧ (y ∉ U → w y = 0)) :
    |inner ℝ v w| ≤ M * ∫ y in U, |v y| ∂μ := by
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr j.ne
  have l := ((Lp.memLp v).restrict U).integrable (by norm_num)
  rw [L2.inner_def,← integral_const_mul,← integral_indicator i]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (L2.integrable_inner (𝕜:=ℝ) _ _).abs ((integrable_indicator_iff i).mpr (l.abs.const_mul _)) ?_)
  filter_upwards [e] with y hy
  by_cases a : y ∈ U
  · rw [indicator_of_mem a]
    change |w y * v y| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _)
  simp [hy.2 a,indicator_of_notMem a]

theorem wbe_chain_estimate (hr : 0 < r) (j : r ≤ R)
    (q : h.SpatialCut d o (r / 2) M χ g) (k : tsupport χ ⊆ ball o r)
    (l : ∀ᵐ y ∂μ, |g y| ≤ wbeCutConstant c C / r ^ 2)
    (z : ∀ᵐ y ∂μ, √(h.localGamma d χ y) ≤ wbeCutSlope c C / r)
    (e : ∀ u, ⇑(B u) =ᵐ[μ] fun x => χ x * u x)
    (P : a ∈ D.chains U) (s : tsupport χ ⊆ U) :
    ChainEstimate (K.chainRow h B a) (ball o (r/4)) r := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let G := K.intrinsicShort h d m
  intro i
  have A := meanError_nonneg hc hC
  refine ⟨meanError hc hC/r ^ 2 * (c*(G.V o r)⁻¹) * (∫ y in ball o r, |D.j (a i) y| ∂μ),
    mul_nonneg (by unfold HeatKernelSpace.V; positivity) (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro t ht x hx
  have v : dist o x ≤ r/4 := by rw [dist_comm]; exact (mem_ball.mp hx).le
  obtain ⟨w,ew,dw⟩ := K.chainRow_deriv h d q (K.rowBound_wbe h d m hc Dbl hC W hR)
    e P s ht.1 x i
  have a₀ := K.wbe_mean_error_near h d m hc Dbl hC W hR hr j (pow_pos ht.1 2)
    (pow_le_pow_left₀ ht.1.le ht.2 2) v q k l z ew
  have L := G.volume_move hc Dbl hr j (x:=o) (y:=x) (n:=1) (by norm_num;linarith)
  rw [pow_one] at L
  have H : (G.V x r)⁻¹ ≤ c*(G.V o r)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (G.V_pos _ hr) (G.V_pos _ hr),one_mul]
    exact L
  refine ⟨_,dw,?_⟩
  rw [abs_mul,abs_of_pos (by linarith [ht.1] : 0 < 2*t)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl ?_))
    (by linarith [ht.1])
  exact inner_support_bound measurableSet_ball (G.measure_ball_lt_top _ _) (a₀.mono fun _ hy =>
    ⟨hy.1.trans (mul_le_mul_of_nonneg_left H (by positivity)),hy.2⟩)

end Kernel
end
end LiYau.FormData.IsDirichlet
