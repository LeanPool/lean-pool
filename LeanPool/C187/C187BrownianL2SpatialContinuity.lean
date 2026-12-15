/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianBoundedTerminalContinuity
public import LeanPool.C187.C187BrownianTerminalSub
public import LeanPool.C187.C187BrownianPointwiseL2
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Uniform approximation extends literal spatial continuity to all real L² terminals. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace C187.PassB

variable {L : ℕ}
local notation "Cfg" => KatoConfiguration L
local notation "State" => Lp ℝ 2 (volume : Measure Cfg)

private theorem integral_sq_path_terminal_eq_norm_sq (u : State) :
    (∫ x, u x ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all volume fun x => by simp only [pow_two, Real.inner_apply]

/-- A single L²-to-pointwise bound works for all starting configurations at fixed time. -/
theorem exists_uniform_brownianL2_bound {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (g T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : State) (a : Cfg),
      ‖continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) u‖ ≤
        C * ‖u‖ := by
  let P (v : State) (a : Cfg) : ℝ :=
    continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) v
  obtain ⟨r, _, hBound⟩ := sq_continuousConfigBrownianFeynmanKacValue_le hw hKato hU hU₀ g
  let K := (2 * Real.exp (r * T)) * (((2 : ℝ) * Real.pi * T)⁻¹ ^ L)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := Real.sqrt K
  refine ⟨C, Real.sqrt_nonneg _, fun v a => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  calc
    ‖P v a‖ ^ 2 ≤ K * (∫ x, v x ^ 2) := by
      rw [Real.norm_eq_abs]
      exact hBound T hT v (Lp.stronglyMeasurable v).measurable (Lp.memLp v) a
    _ = (C * ‖v‖) ^ 2 := by
      rw [integral_sq_path_terminal_eq_norm_sq, mul_pow, Real.sq_sqrt hK]

/-- For the original positive-time signed path action, every real L² terminal
has a continuous output in the starting configuration. -/
theorem continuous_uncut_feynmanKac_realL2 {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (g T : ℝ) (hT : 0 < T) (u : State) :
    Continuous (fun a : Cfg =>
      continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) u) := by
  let W (x : Cfg) := U x + g * pairPotential w x
  let P (v : State) (a : Cfg) : ℝ := continuousConfigBrownianFeynmanKacValue a T W v
  obtain ⟨C, _, hNorm⟩ := exists_uniform_brownianL2_bound hw hKato hU hU₀ g T hT
  have hSub (f k : State) (a : Cfg) : P (f - k) a = P f a - P k a :=
    (continuousConfigBrownianFeynmanKacValue_congr_ae_terminal hT a W (Lp.coeFn_sub f k)).trans
      (continuousConfigBrownianFeynmanKacValue_sub_physical_terminal hw hKato hU hU₀ g hT a
        (Lp.memLp f) (Lp.memLp k))
  let S : Set State := {v | ∃ φ : Cfg → ℝ, v =ᵐ[volume] φ ∧ HasCompactSupport φ ∧ ContDiff ℝ ∞ φ}
  have hDense : Dense S := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  obtain ⟨v, hv, hLimit⟩ := mem_closure_iff_seq_limit.1 (hDense u)
  have hSmooth (n : ℕ) : Continuous (P (v n)) := by
    obtain ⟨F, hFrep, hFcompact, hF⟩ := hv n
    obtain ⟨m, hm⟩ := hFcompact.exists_bound_of_continuous hF.continuous
    have hFc := continuous_uncut_feynmanKac_of_bounded_terminal hw hKato hU hU₀ hF.continuous
      (fun x => by simpa only [Real.norm_eq_abs] using hm x) g T hT
    exact hFc.congr fun a => continuousConfigBrownianFeynmanKacValue_congr_ae_terminal hT a
        W hFrep.symm
  have hErr : Tendsto (fun n => C * ‖v n - u‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun n => ‖v n - u‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (continuous_norm.tendsto (u - u)).comp (hLimit.sub tendsto_const_nhds)
    simpa only [mul_zero] using hn.const_mul C
  have hUniform : TendstoUniformly (fun n => P (v n)) (P u) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [(tendsto_order.1 hErr).2 ε hε] with n hn
    intro a
    rw [dist_comm, Real.dist_eq, ← Real.norm_eq_abs, ← hSub]
    exact (hNorm (v n - u) a).trans_lt hn
  exact hUniform.continuous (Eventually.of_forall hSmooth).frequently

theorem continuous_uncut_feynmanKac_of_memLp {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : Cfg → ℝ} (hU : Continuous U) (hU₀ : ∀ x, 0 ≤ U x)
    (g T : ℝ) (hT : 0 < T) (hF : MemLp F 2 volume) :
    Continuous (fun a : Cfg =>
      continuousConfigBrownianFeynmanKacValue a T (fun x => U x + g * pairPotential w x) F) :=
  (continuous_uncut_feynmanKac_realL2 hw hKato hU hU₀ g T hT (hF.toLp F)).congr
    (fun a => continuousConfigBrownianFeynmanKacValue_congr_ae_terminal hT a _ hF.coeFn_toLp)

end C187.PassB
