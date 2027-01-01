/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Compact.Generator
public import LeanPool.LiYau.Compact.PositiveRate

/-!
# Proposition `prop:compact-abstract`

The first positive eigenvalue of the negative strong L² generator is the
greatest admissible gradient decay rate. The form-domain and positive-energy
conditions on the extremizer follow from smoothing and compact Poincaré.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology BoundedContinuousFunction

namespace LiYau

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] (G : GradientKernel X)

omit [OpensMeasurableSpace X] in
lemma finite_compact : IsFiniteMeasure G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

/-- Step 1, including the operator norm equality in `eq:spectral-gap`. -/
theorem compact_spectral_theorem [SecondCountableTopology X] [Nontrivial X] :
    letI := G.finite_compact
    ∃ lam : ℝ, IsLeast G.PositiveEigenvalues lam ∧ G.SpectralGap lam ∧
      (∀ t, ∀ ht : 0 ≤ t, ‖G.centeredOp t ht‖ = Real.exp (-(lam*t))) ∧
      ∃ u : X →ᵇ ℝ, (∫ z, u z ∂G.μ) = 0 ∧ 0 < G.l2Sq u ∧ G.HeatEigen lam u := by
  have := G.finite_compact
  obtain ⟨lam,hl,hg,u,hz,hp,he⟩ := G.sharp_gap
  exact ⟨lam,G.first_eigenvalue hl hg hz hp he,hg,G.centeredOp_norm hg hz hp he,u,hz,hp,he⟩

end GradientKernel

namespace CDKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : CDKernel X)
  [CompactSpace X] [BorelSpace X] [Nontrivial X]

omit [GeodesicSpace X] [BorelSpace X] [Nontrivial X] in
lemma heatEigen_Fd {lam : ℝ} {u : X →ᵇ ℝ} (he : G.toGradientKernel.HeatEigen lam u) :
    G.Fd u := by
  have hb : ∃ M, ∀ z, |u z| ≤ M := ⟨‖u‖,fun z => by
    rw [← Real.norm_eq_abs]; exact u.norm_coe_le_norm z⟩
  have hh : G.Floc univ (G.toGradientKernel.heat 1 u) :=
    (G.toTKernel.grad_rep_cpt 1 one_pos u u.continuous.measurable hb
      (HasCompactSupport.of_compactSpace _)).1
  rw [he 1 one_pos] at hh
  have hs := (G.tk_smul _ (Real.exp (-(lam*1)))⁻¹ hh).1
  apply G.wc_Fd _ _ hb (HasCompactSupport.of_compactSpace _)
  simpa only [inv_mul_cancel_left₀ (Real.exp_pos _).ne'] using hs

lemma mode_energy_pos {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hLY : G.LY A 0 δ)
    {u : X →ᵇ ℝ} (hu : G.Fd u) (hz : ∫ z, u z ∂G.μ = 0) (hp : 0 < G.toGradientKernel.l2Sq u) :
    0 < ∫⁻ y, ENNReal.ofReal (G.Γ u y) ∂G.μ := by
  have := G.toGradientKernel.finite_compact
  obtain ⟨hθ,_,hθA⟩ := thetaA_spec hA
  obtain ⟨C,_,hc⟩ := G.toDKernel.compact_poincare hA hδ hθ hθA hLY
  obtain ⟨a,ha⟩ := hc u hu ⟨‖u‖,fun z => by
    rw [← Real.norm_eq_abs]; exact u.norm_coe_le_norm z⟩ (G.sqrtΓ_integrable hu)
  by_contra! h
  have hm := ENNReal.measurable_ofReal.comp (G.Γ_measurable u)
  have he := (lintegral_eq_zero_iff hm).mp (le_antisymm h bot_le)
  have hs : (fun y => Real.sqrt (G.Γ u y)) =ᵐ[G.μ] 0 := by
    filter_upwards [he] with y hy
    have hh : G.Γ u y ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    exact Real.sqrt_eq_zero_of_nonpos hh
  rw [integral_congr_ae hs] at ha
  simp only [Pi.zero_apply, integral_zero, mul_zero] at ha
  have hi := ((u.integrable G.μ).sub' (integrable_const a)).abs
  have heq := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg _) hi).mp
    (le_antisymm ha (integral_nonneg fun _ => abs_nonneg _))
  have hua : (u : X → ℝ) =ᵐ[G.μ] fun _ => a := by
    filter_upwards [heq] with z hq
    exact sub_eq_zero.mp (abs_eq_zero.mp hq)
  have he' : G.toGradientKernel.l2Sq u = a * ∫ z, u z ∂G.μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hua] with z hv
    rw [hv, sq]
  rw [he', hz, mul_zero] at hp
  exact lt_irrefl _ hp

/-- Rates for which `eq:compact-decay` holds with one constant for all times
and all real form-domain functions. The null set may depend on both. -/
def GradientRates : Set ℝ :=
  {r | ∃ K, 0 ≤ K ∧ ∀ t > 0, ∀ f : X → ℝ, G.Fd f →
      ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
        ENNReal.ofReal (K * Real.exp (-(r * t))) *
          ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ}

/-- **Proposition `prop:compact-abstract` (a) and (b), including optimality.**
The short-time hypothesis suffices for all positive δ and nonnegative A and Λ. -/
theorem compact_abstract {A Λ δ t0 : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (ht0 : 0 < t0)
    (hsmall : ∀ t, 0 < t → t ≤ t0 → ∀ x : X,
      ∀ᵐ y ∂G.μ, G.Γ (G.logp x t) y ≤ δ * G.logp' x t y + Λ + A / t) :
    letI := G.toGradientKernel.finite_compact
    (∃ A' > 0, G.LY A' 0 δ) ∧ ∃ lam : ℝ,
      IsLeast G.toGradientKernel.PositiveEigenvalues lam ∧ IsGreatest G.GradientRates lam := by
  have := G.toGradientKernel.finite_compact
  obtain ⟨A',hA',hLY⟩ := G.toTKernel.compact_abstract_a_of_short_time hA hΛ hδ.le ht0 hsmall
  have ha : 0 < A'+1 := by linarith
  have hly := G.toHeatKernelSpace.LY_mono hLY (show A' ≤ A'+1 by linarith) le_rfl
  obtain ⟨lam,hl,hg,_,u,hz,hp,he⟩ := G.toGradientKernel.compact_spectral_theorem
  refine ⟨⟨_,ha,hly⟩,lam,hl,G.compact_abstract_b_spectral hA hΛ hδ ht0 hsmall hl.1.1 hg,?_⟩
  rintro r ⟨K,hK,hd⟩
  have hu := G.heatEigen_Fd he
  exact G.gradient_rate_le_eigenvalue hu (G.mode_energy_pos ha hδ hly hu hz hp)
    hK he (fun t ht => hd t ht u hu)

end CDKernel
end LiYau
