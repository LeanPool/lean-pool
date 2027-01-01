/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.GehringHigherIntegrability.SobolevPoincare

/-!
# Gehring self-improvement: weak IBP (N2) and the Caccioppoli inequality (N3)

The weak integration-by-parts / weak-Leibniz identity against a `W^{1,2}` test function
(`weakIBP_against_W12`, N2), and the `f`-level Caccioppoli inequality
`caccioppoli_of_beltrami` (N3) for a `W^{1,2}_loc` solution of `∂Barf = μ·∂f`.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ENNReal NNReal Topology Real Pointwise

namespace NoWanderingDomains

/-! ## N2 — weak integration by parts against a `W^{1,2}` test function -/

private lemma weakIBP_smooth_complex {v : ℂ} {F G : ℂ → ℂ}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hGweak : HasWeakDirDeriv v G F Set.univ) :
    ∀ ψ : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      ∫ z, ((fderiv ℝ ψ z) v) * F z = - ∫ z, ψ z * G z := by
  classical
  intro ψ hψ hψcs
  -- Real and imaginary coordinate test functions.
  set χ₁ : ℂ → ℝ := fun z => (ψ z).re with hχ₁
  set χ₂ : ℂ → ℝ := fun z => (ψ z).im with hχ₂
  have hχ₁sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁ := Complex.reCLM.contDiff.comp hψ
  have hχ₂sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂ := Complex.imCLM.contDiff.comp hψ
  have hχ₁cs : HasCompactSupport χ₁ :=
    hψcs.comp_left (g := Complex.reCLM) (by simp)
  have hχ₂cs : HasCompactSupport χ₂ :=
    hψcs.comp_left (g := Complex.imCLM) (by simp)
  have hψdiff : Differentiable ℝ ψ := hψ.differentiable (by
    exact_mod_cast (by norm_num : ((⊤ : ℕ∞)) ≠ 0))
  -- The directional derivative of `ψ` splits along real/imaginary parts.
  have hreim : ∀ z, (fderiv ℝ ψ z) v
      = (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) + (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * Complex.I := by
    intro z
    have hdψ : HasFDerivAt ψ (fderiv ℝ ψ z) z := hψdiff.differentiableAt.hasFDerivAt
    have hd1 : HasFDerivAt χ₁ (Complex.reCLM.comp (fderiv ℝ ψ z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hdψ
    have hd2 : HasFDerivAt χ₂ (Complex.imCLM.comp (fderiv ℝ ψ z)) z :=
      Complex.imCLM.hasFDerivAt.comp z hdψ
    rw [hd1.fderiv, hd2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    exact (Complex.re_add_im _).symm
  -- Pointwise rewrite of the LHS integrand.
  have hLHSpt : ∀ z, ((fderiv ℝ ψ z) v) * F z
      = (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z
          + Complex.I * ((((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z) := by
    intro z; rw [hreim z]; ring
  have hRHSpt : ∀ z, ψ z * G z
      = ((χ₁ z : ℝ) : ℂ) * G z + Complex.I * (((χ₂ z : ℝ) : ℂ) * G z) := by
    intro z
    have : ψ z = ((χ₁ z : ℝ) : ℂ) + ((χ₂ z : ℝ) : ℂ) * Complex.I := (Complex.re_add_im _).symm
    rw [this]; ring
  -- The two real test functions give the IBP identity (with `•` = real scalar `*`).
  have hG1 := hGweak χ₁ hχ₁sm hχ₁cs (Set.subset_univ _)
  have hG2 := hGweak χ₂ hχ₂sm hχ₂cs (Set.subset_univ _)
  -- Recast the `•` pairings as complex `*` pairings.
  have smul_to_mul : ∀ (c : ℝ) (w : ℂ), c • w = ((c : ℝ) : ℂ) * w :=
    fun c w => (Complex.real_smul).symm ▸ rfl
  -- Integrability of the four pieces (continuous compactly supported × `L²` is integrable).
  have integ_real : ∀ (m : ℂ → ℝ), Continuous m → HasCompactSupport m →
      ∀ {h : ℂ → ℂ}, MemLp h 2 volume →
      Integrable (fun z => ((m z : ℝ) : ℂ) * h z) volume := by
    intro m hm hmcs h hh
    have hmcsℂ : HasCompactSupport (fun z => ((m z : ℝ) : ℂ)) :=
      hmcs.comp_left (g := (fun r : ℝ => (r : ℂ))) (by simp)
    have hmcont : Continuous (fun z => ((m z : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hm
    have hmmem : MemLp (fun z => ((m z : ℝ) : ℂ)) 2 volume :=
      hmcont.memLp_of_hasCompactSupport hmcsℂ
    exact hmmem.integrable_mul hh
  have hcont_dχ₁ : Continuous (fun z => (fderiv ℝ χ₁ z) v) :=
    (hχ₁sm.continuous_fderiv (by exact_mod_cast (by norm_num : ((⊤ : ℕ∞)) ≠ 0))).clm_apply
      continuous_const
  have hcont_dχ₂ : Continuous (fun z => (fderiv ℝ χ₂ z) v) :=
    (hχ₂sm.continuous_fderiv (by exact_mod_cast (by norm_num : ((⊤ : ℕ∞)) ≠ 0))).clm_apply
      continuous_const
  have hcs_dχ₁ : HasCompactSupport (fun z => (fderiv ℝ χ₁ z) v) :=
    HasCompactSupport.fderiv_apply ℝ hχ₁cs v
  have hcs_dχ₂ : HasCompactSupport (fun z => (fderiv ℝ χ₂ z) v) :=
    HasCompactSupport.fderiv_apply ℝ hχ₂cs v
  -- LHS pieces.
  have iLHS1 : Integrable (fun z => (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z) volume :=
    integ_real _ hcont_dχ₁ hcs_dχ₁ hF
  have iLHS2 : Integrable (fun z => (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z) volume :=
    integ_real _ hcont_dχ₂ hcs_dχ₂ hF
  have iRHS1 : Integrable (fun z => ((χ₁ z : ℝ) : ℂ) * G z) volume :=
    integ_real _ hχ₁sm.continuous hχ₁cs hG
  have iRHS2 : Integrable (fun z => ((χ₂ z : ℝ) : ℂ) * G z) volume :=
    integ_real _ hχ₂sm.continuous hχ₂cs hG
  -- The two real identities, rephrased with complex `*`.
  have hG1' : (∫ z, (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z)
      = -∫ z, ((χ₁ z : ℝ) : ℂ) * G z := by
    have e1 : (∫ z, ((fderiv ℝ χ₁ z) v) • F z)
        = ∫ z, (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z := by
      apply integral_congr_ae; filter_upwards with z; exact smul_to_mul _ _
    have e2 : (∫ z, χ₁ z • G z) = ∫ z, ((χ₁ z : ℝ) : ℂ) * G z := by
      apply integral_congr_ae; filter_upwards with z; exact smul_to_mul _ _
    rw [← e1, ← e2, hG1]
  have hG2' : (∫ z, (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z)
      = -∫ z, ((χ₂ z : ℝ) : ℂ) * G z := by
    have e1 : (∫ z, ((fderiv ℝ χ₂ z) v) • F z)
        = ∫ z, (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z := by
      apply integral_congr_ae; filter_upwards with z; exact smul_to_mul _ _
    have e2 : (∫ z, χ₂ z • G z) = ∫ z, ((χ₂ z : ℝ) : ℂ) * G z := by
      apply integral_congr_ae; filter_upwards with z; exact smul_to_mul _ _
    rw [← e1, ← e2, hG2]
  -- Assemble.
  calc ∫ z, ((fderiv ℝ ψ z) v) * F z
      = ∫ z, ((((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z
          + Complex.I * ((((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z)) := by
        apply integral_congr_ae; filter_upwards with z; exact hLHSpt z
    _ = (∫ z, (((fderiv ℝ χ₁ z) v : ℝ) : ℂ) * F z)
          + Complex.I * ∫ z, (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z := by
        rw [integral_add iLHS1 (iLHS2.const_mul Complex.I)]
        congr 1
        exact integral_const_mul Complex.I (fun z => (((fderiv ℝ χ₂ z) v : ℝ) : ℂ) * F z)
    _ = (-∫ z, ((χ₁ z : ℝ) : ℂ) * G z)
          + Complex.I * (-∫ z, ((χ₂ z : ℝ) : ℂ) * G z) := by rw [hG1', hG2']
    _ = -((∫ z, ((χ₁ z : ℝ) : ℂ) * G z)
          + Complex.I * ∫ z, ((χ₂ z : ℝ) : ℂ) * G z) := by ring
    _ = -∫ z, (((χ₁ z : ℝ) : ℂ) * G z + Complex.I * (((χ₂ z : ℝ) : ℂ) * G z)) := by
        rw [integral_add iRHS1 (iRHS2.const_mul Complex.I)]
        congr 2
        exact (integral_const_mul Complex.I (fun z => ((χ₂ z : ℝ) : ℂ) * G z)).symm
    _ = -∫ z, ψ z * G z := by
        congr 1; apply integral_congr_ae; filter_upwards with z; exact (hRHSpt z).symm

/-- **N2 (`weakIBP_against_W12`).** **Weak integration by parts / weak Leibniz against a
`W^{1,2}` test function.** The weak-derivative identity `∫ (∂ᵥφ)·F = −∫ φ·(∂ᵥF)` extends
from smooth compactly supported `φ` (the definition of `HasWeakDirDeriv`) to a compactly
supported `W^{1,2}` test function `φ` with weak directional derivative `φ'` in direction `v`.

This is what lets the Caccioppoli step (N3) test the Beltrami structure against the
non-smooth test function `φ = χ²·(F − c)` (which is only `W^{1,2}`, not `C^∞`).

*Derivation.* `φ` is the `W^{1,2}` limit of smooth compactly supported `φₙ`
(Mathlib's `MeasureTheory.MemLp.exist_eLpNorm_sub_le` applied to `φ` and `φ'`); the
identity for each `φₙ` (the `HasWeakDirDeriv` definition / `smul_smooth`) passes to the
limit by the `L²`-`L²` Cauchy–Schwarz pairing with `F` and its weak derivative `G`. -/
theorem weakIBP_against_W12 {v : ℂ} {F G φ φ' : ℂ → ℂ}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hφ : MemLp φ 2 volume) (hφ' : MemLp φ' 2 volume)
    (hφcs : HasCompactSupport φ)
    (hGweak : HasWeakDirDeriv v G F Set.univ)
    (hφweak : HasWeakDirDeriv v φ' φ Set.univ) :
    ∫ z, φ' z * F z = - ∫ z, φ z * G z := by
  classical
  -- `2` and `2` are Hölder conjugates (`1/2 + 1/2 = 1`), so the product of two
  -- `L²` functions is `L¹` and the pairing is bounded by the product of the `L²` norms.
  have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  -- ====================================================================
  -- (L) `L²`-`L²` Hölder pairing continuity: `‖∫ a·H‖ ≤ ‖a‖₂·‖H‖₂` for `a, H ∈ L²`.
  -- ====================================================================
  have pairing_le : ∀ {a H : ℂ → ℂ}, MemLp a 2 volume → MemLp H 2 volume →
      ‖∫ z, a z * H z‖ ≤ (eLpNorm a 2 volume * eLpNorm H 2 volume).toReal := by
    intro a H ha hH
    -- `‖∫ a·H‖ ≤ ∫⁻ ‖a·H‖ₑ = eLpNorm (a·H) 1`, then Hölder bounds the `L¹` norm.
    have h1 : ‖∫ z, a z * H z‖ₑ ≤ ∫⁻ z, ‖a z * H z‖ₑ ∂volume :=
      eNorm_integral_le_lintegral_eNorm _
    have h2 : (∫⁻ z, ‖a z * H z‖ₑ ∂volume) = eLpNorm (fun z => a z * H z) 1 volume :=
      (eLpNorm_one_eq_lintegral_eNorm (ha.aestronglyMeasurable.mul hH.aestronglyMeasurable)).symm
    have h3 : eLpNorm (fun z => a z * H z) 1 volume
        ≤ eLpNorm a 2 volume * eLpNorm H 2 volume := by
      have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (φ := a) (f := H)
        ha.aestronglyMeasurable hH.aestronglyMeasurable
      simpa only [smul_eq_mul] using! this
    have h4 : ‖∫ z, a z * H z‖ₑ ≤ eLpNorm a 2 volume * eLpNorm H 2 volume :=
      le_trans h1 (le_trans (le_of_eq h2) h3)
    -- Pass from `‖·‖ₑ` to `‖·‖` (real).
    have hfin : eLpNorm a 2 volume * eLpNorm H 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ha.eLpNorm_lt_top.ne hH.eLpNorm_lt_top.ne
    have := (ENNReal.toReal_le_toReal (by simp [eNorm]) hfin).mpr h4
    simpa [eNorm, ENNReal.toReal_ofReal, norm_nonneg] using this
  -- ====================================================================
  -- (ℂ) Complex-test-function lift of `hGweak`: the weak IBP identity holds against
  -- every SMOOTH compactly supported COMPLEX-valued test function `ψ`, with `*`.
  -- ====================================================================
  have hGweakℂ := weakIBP_smooth_complex hF hG hGweak
  -- ====================================================================
  -- Assembly: build the mollified sequence and pass to the limit.
  -- ====================================================================
  -- Local integrability of `φ`, `φ'` (both `L²`, hence locally integrable).
  have hφ_li : MeasureTheory.LocallyIntegrable φ := hφ.locallyIntegrable (by norm_num)
  have hφ'_li : MeasureTheory.LocallyIntegrable φ' := hφ'.locallyIntegrable (by norm_num)
  -- A canonical mollifier sequence with `rOut = 2/(n+2) → 0`.
  set φ₀ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩ with hφ₀
  have hφ₀rout : Filter.Tendsto (fun n => (φ₀ n).rOut) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => (φ₀ n).rOut) = fun n : ℕ => (2 : ℝ) / (n + 2) := rfl
    rw [heq]
    exact Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  -- The mollified test functions and their directional derivatives.
  set ρn : ℕ → ℂ → ℝ := fun n => (φ₀ n).normed volume with hρn
  set φn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρn n) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume with hφn
  set φ'n : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρn n) φ' (ContinuousLinearMap.lsmul ℝ ℝ) volume with hφ'n
  have hρn_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρn n) := fun n =>
    (φ₀ n).contDiff_normed
  have hρn_cs : ∀ n, HasCompactSupport (ρn n) := fun n => (φ₀ n).hasCompactSupport_normed
  -- (1) Each `φn` is `C^∞`, compactly supported (a valid smooth test function).
  have hφn_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φn n) := by
    intro n
    refine HasCompactSupport.contDiff_convolution_left _ (hρn_cs n) ?_ hφ_li
    exact hρn_smooth n
  have hφn_cs : ∀ n, HasCompactSupport (φn n) := fun n =>
    HasCompactSupport.convolution _ (hρn_cs n) hφcs
  -- (2) The directional derivative of `φn` is `ρn ⋆ φ'`.
  have hφn_deriv : ∀ n z, (fderiv ℝ (φn n) z) v = φ'n n z := by
    intro n z
    exact fderiv_convolution_eq_of_weakDirDeriv hφweak hφ_li hφ'_li (hρn_smooth n) (hρn_cs n) z
  -- (3) For each `n`, the smooth IBP identity from `hGweakℂ`.
  have hident : ∀ n, ∫ z, φ'n n z * F z = - ∫ z, φn n z * G z := by
    intro n
    have h := hGweakℂ (φn n) (hφn_smooth n) (hφn_cs n)
    rw [← h]
    apply integral_congr_ae; filter_upwards with z; rw [hφn_deriv n z]
  -- (4) `φn` is `L²` (continuous, compactly supported); `φ'n = ρn ⋆ φ'` is `L²` by Young.
  have hφn_memLp : ∀ n, MemLp (φn n) 2 volume := fun n =>
    (hφn_smooth n).continuous.memLp_of_hasCompactSupport (hφn_cs n)
  -- `‖ρn‖₁ = 1`, hence `‖ρn ⋆ φ'‖₂ ≤ ‖φ'‖₂ < ⊤`, giving `φ'n ∈ L²`.
  have hρn_memLp : ∀ n, MemLp (ρn n) 1 volume := fun n =>
    (hρn_smooth n).continuous.memLp_of_hasCompactSupport (hρn_cs n)
  have hρn_memLpℂ : ∀ n, MemLp (fun z => (((ρn n) z : ℝ) : ℂ)) 1 volume := by
    intro n
    have hcont : Continuous (fun z => (((ρn n) z : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hρn_smooth n).continuous
    have hsupp : HasCompactSupport (fun z => (((ρn n) z : ℝ) : ℂ)) :=
      (hρn_cs n).comp_left (g := (fun r : ℝ => (r : ℂ))) (by simp)
    exact hcont.memLp_of_hasCompactSupport hsupp
  have hφ'n_conv_eq : ∀ n, φ'n n
      = MeasureTheory.convolution (fun z => (((ρn n) z : ℝ) : ℂ)) φ'
        (ContinuousLinearMap.mul ℂ ℂ) volume := by
    intro n
    funext x
    rw [hφ'n]; simp only
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply]
    exact (Complex.real_smul).symm
  have hφ'n_memLp : ∀ n, MemLp (φ'n n) 2 volume := by
    intro n
    -- Measurability: `φ'n n` is a continuous `lsmul`-convolution.
    have hmeas : AEStronglyMeasurable (φ'n n) volume :=
      (HasCompactSupport.continuous_convolution_left _ (hρn_cs n)
        (hρn_smooth n).continuous hφ'_li).aestronglyMeasurable
    -- Finiteness: rewrite to the `mul`-convolution and apply Young `‖ρ ⋆ φ'‖₂ ≤ ‖ρ‖₁·‖φ'‖₂`.
    have hfin : eLpNorm (fun z => (((ρn n) z : ℝ) : ℂ)) 1 volume * eLpNorm φ' 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top (hρn_memLpℂ n).eLpNorm_lt_top.ne hφ'.eLpNorm_lt_top.ne
    have hlt : eLpNorm (φ'n n) 2 volume < ⊤ := by
      rw [hφ'n_conv_eq n]
      exact lt_of_le_of_lt (eLpNorm_convolution_le (hρn_memLpℂ n) hφ')
        (lt_of_le_of_ne le_top hfin)
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hlt
  -- (5) `L²` convergence of the two mollified sequences to `φ`, `φ'`.
  have hconvφ : Filter.Tendsto (fun n => eLpNorm (φn n - φ) 2 volume)
      Filter.atTop (nhds 0) := convolution_tends_to_L2 hφ φ₀ hφ₀rout
  have hconvφ' : Filter.Tendsto (fun n => eLpNorm (φ'n n - φ') 2 volume)
      Filter.atTop (nhds 0) := convolution_tends_to_L2 hφ' φ₀ hφ₀rout
  -- ====================================================================
  -- (Limit) Pass `n → ∞` in `∫ φ'n·F = -∫ φn·G`, using the Hölder pairing.
  -- ====================================================================
  -- Generic lemma: an `L²`-convergent sequence pairs continuously against a fixed `L²`
  -- function. From `‖aₙ − a‖₂ → 0` we get `∫ aₙ·H → ∫ a·H`.
  have pair_tendsto : ∀ {an : ℕ → ℂ → ℂ} {a H : ℂ → ℂ},
      (∀ n, MemLp (an n) 2 volume) → MemLp a 2 volume → MemLp H 2 volume →
      Filter.Tendsto (fun n => eLpNorm (an n - a) 2 volume) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => ∫ z, an n z * H z) Filter.atTop (nhds (∫ z, a z * H z)) := by
    intro an a H han ha hH hconv
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- `‖∫ aₙ·H − ∫ a·H‖ = ‖∫ (aₙ − a)·H‖ ≤ ‖aₙ − a‖₂·‖H‖₂`.
    have hbound : ∀ n, ‖(∫ z, an n z * H z) - ∫ z, a z * H z‖
        ≤ (eLpNorm (an n - a) 2 volume * eLpNorm H 2 volume).toReal := by
      intro n
      have hint1 : Integrable (fun z => an n z * H z) volume := (han n).integrable_mul hH
      have hint2 : Integrable (fun z => a z * H z) volume := ha.integrable_mul hH
      have hsub : (∫ z, an n z * H z) - ∫ z, a z * H z
          = ∫ z, (an n z - a z) * H z := by
        rw [← integral_sub hint1 hint2]
        apply integral_congr_ae; filter_upwards with z; ring
      rw [hsub]
      have hpe := pairing_le ((han n).sub ha) hH
      refine le_trans (le_of_eq ?_) hpe
      simp only [Pi.sub_apply]
    -- The bound `→ 0`, so eventually `< ε`.
    have htend0 : Filter.Tendsto
        (fun n => (eLpNorm (an n - a) 2 volume * eLpNorm H 2 volume).toReal)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n => eLpNorm (an n - a) 2 volume * eLpNorm H 2 volume)
          Filter.atTop (nhds (0 * eLpNorm H 2 volume)) :=
        ENNReal.Tendsto.mul_const hconv (Or.inr hH.eLpNorm_lt_top.ne)
      rw [zero_mul] at h1
      have h2 := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h1
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
    rw [Metric.tendsto_atTop] at htend0
    obtain ⟨N, hN⟩ := htend0 ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (hbound n) ?_
    have hNn := hN n hn
    rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hNn
    exact hNn
  -- LHS `∫ φ'n·F → ∫ φ'·F`, RHS `-∫ φn·G → -∫ φ·G`.
  have hLHS_tendsto : Filter.Tendsto (fun n => ∫ z, φ'n n z * F z)
      Filter.atTop (nhds (∫ z, φ' z * F z)) :=
    pair_tendsto hφ'n_memLp hφ' hF hconvφ'
  have hRHS_tendsto : Filter.Tendsto (fun n => -∫ z, φn n z * G z)
      Filter.atTop (nhds (-∫ z, φ z * G z)) :=
    (pair_tendsto hφn_memLp hφ hG hconvφ).neg
  -- The two sequences are equal for each `n`, so their limits agree.
  exact tendsto_nhds_unique (hLHS_tendsto.congr (fun n => (hident n))) hRHS_tendsto

/-! ## N3 — the `f`-level Caccioppoli inequality -/
private lemma smooth_wirtinger_energy {u : ℂ → ℂ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huc : HasCompactSupport u) :
    eLpNorm (dz u) 2 volume = eLpNorm (dzbar u) 2 volume := by
  have hun1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  -- `dzbar un` is `C^∞` and compactly supported (the smooth `Φ` applied to `fderiv un`).
  set Φ : (ℂ →L[ℝ] ℂ) → ℂ := fun D => (1 / 2 : ℂ) * (D 1 + Complex.I * D Complex.I) with hΦ
  have hdzbar_eq : (fun ζ => dzbar u ζ) = Φ ∘ (fun ζ => fderiv ℝ u ζ) := by
    funext ζ; rfl
  have hfderiv_cinf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ => fderiv ℝ u ζ) :=
    hu.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by
      simp)
  have hΦ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := by
    have hΦ_lin : Φ = (fun D : ℂ →L[ℝ] ℂ =>
        (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) D
          + Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I D)) := by
      funext D; simp [hΦ, ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [hΦ_lin]
    exact (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff).add
      ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.const_smul Complex.I)).const_smul _
  have hdzbar_cinf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ => dzbar u ζ) := by
    rw [hdzbar_eq]; exact hΦ_cd.comp hfderiv_cinf
  have hdzbar_c1 : ContDiff ℝ 1 (fun ζ => dzbar u ζ) :=
    hdzbar_cinf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hfderiv_cs : HasCompactSupport (fun ζ => fderiv ℝ u ζ) :=
    huc.fderiv (𝕜 := ℝ)
  have hdzbar_cs : HasCompactSupport (fun ζ => dzbar u ζ) := by
    rw [hdzbar_eq]; refine hfderiv_cs.comp_left ?_; simp [hΦ]
  -- `dz un = beurling (dzbar un)` (inlined `dz_eq_beurling_dzbar`, via Cauchy–Pompeiu).
  have hP : cauchyTransform (fun ζ => dzbar u ζ) = u := by
    funext z; exact cauchyTransform_dzbar hun1 huc z
  have hbeur : ∀ z, dz u z = beurling (fun ζ => dzbar u ζ) z := by
    intro z
    calc dz u z = dz (cauchyTransform (fun ζ => dzbar u ζ)) z := by rw [hP]
      _ = beurling (fun ζ => dzbar u ζ) z :=
          beurling_eq_dz_cauchyTransform hdzbar_c1 hdzbar_cs z
  -- The isometry.
  have hiso0 : eLpNorm (beurling (fun ζ => dzbar u ζ)) 2 volume
      = eLpNorm (fun ζ => dzbar u ζ) 2 volume :=
    beurling_l2_isometry_smooth hdzbar_cinf hdzbar_cs
  calc eLpNorm (dz u) 2 volume
      = eLpNorm (fun z => beurling (fun ζ => dzbar u ζ) z) 2 volume := by
        refine congrArg (fun f => eLpNorm f 2 volume) ?_; funext z; exact hbeur z
    _ = eLpNorm (fun ζ => dzbar u ζ) 2 volume := hiso0

private lemma eLpNorm_tendsto_of_L2_dist : ∀ {a : ℂ → ℂ} {an : ℕ → ℂ → ℂ},
    (∀ n, AEStronglyMeasurable (an n) volume) → AEStronglyMeasurable a volume →
    eLpNorm a 2 volume ≠ ⊤ →
    Filter.Tendsto (fun n => eLpNorm (fun z => an n z - a z) 2 volume)
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => eLpNorm (an n) 2 volume) Filter.atTop
      (nhds (eLpNorm a 2 volume)) := by
  intro a an han ha hafin hdist
  set en : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun z => an n z - a z) 2 volume with hen
  have hupper : ∀ n, eLpNorm (an n) 2 volume ≤ eLpNorm a 2 volume + en n := by
    intro n
    have hsplit : (an n) = (fun z => (an n z - a z) + a z) := by funext z; ring
    calc eLpNorm (an n) 2 volume
        = eLpNorm (fun z => (an n z - a z) + a z) 2 volume := by rw [← hsplit]
      _ ≤ eLpNorm (fun z => an n z - a z) 2 volume + eLpNorm a 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ = eLpNorm a 2 volume + en n := by rw [hen]; ring
  have hlower : ∀ n, eLpNorm a 2 volume ≤ eLpNorm (an n) 2 volume + en n := by
    intro n
    have hsplit : a = (fun z => a z - an n z + an n z) := by funext z; ring
    have hcomm : en n = eLpNorm (fun z => a z - an n z) 2 volume := by
      rw [hen]; exact eLpNorm_sub_comm (an n) a 2 volume
    calc eLpNorm a 2 volume
        = eLpNorm (fun z => (a z - an n z) + an n z) 2 volume := by rw [← hsplit]
      _ ≤ eLpNorm (fun z => a z - an n z) 2 volume + eLpNorm (an n) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ = eLpNorm (an n) 2 volume + en n := by rw [hcomm]; ring
  -- Squeeze: `eLpNorm a - en ≤ eLpNorm (an n) ≤ eLpNorm a + en`.
  have hupper_t : Filter.Tendsto (fun n => eLpNorm a 2 volume + en n) Filter.atTop
      (nhds (eLpNorm a 2 volume)) := by
    have := Filter.Tendsto.const_add (eLpNorm a 2 volume) hdist
    simpa using this
  have hlower_t : Filter.Tendsto (fun n => eLpNorm a 2 volume - en n) Filter.atTop
      (nhds (eLpNorm a 2 volume)) := by
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm a 2 volume))
      hdist (Or.inl hafin)
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_t hupper_t (fun n => ?_)
    (fun n => hupper n)
  exact tsub_le_iff_right.mpr (hlower n)

private lemma weak_wirtinger_energy {u gxu gyu : ℂ → ℂ}
    (humem : MemLp u 2 volume) (hgxumem : MemLp gxu 2 volume) (hgyumem : MemLp gyu 2 volume)
    (hucs : HasCompactSupport u) (hxweak : HasWeakDirDeriv 1 gxu u Set.univ)
    (hyweak : HasWeakDirDeriv Complex.I gyu u Set.univ)
    (hDumem : MemLp (fun z => (1 / 2 : ℂ) * (gxu z - Complex.I * gyu z)) 2 volume)
    (hDbarumem : MemLp (fun z => (1 / 2 : ℂ) * (gxu z + Complex.I * gyu z)) 2 volume) :
    eLpNorm (fun z => (1 / 2 : ℂ) * (gxu z - Complex.I * gyu z)) 2 volume =
      eLpNorm (fun z => (1 / 2 : ℂ) * (gxu z + Complex.I * gyu z)) 2 volume := by
  set Du : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (gxu z - Complex.I * gyu z) with hDu_def
  set Dbaru : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (gxu z + Complex.I * gyu z) with hDbaru_def
  -- Local integrability of `u`, `gxu`, `gyu` (from `L²` membership).
  have hu_li : MeasureTheory.LocallyIntegrable u := humem.locallyIntegrable (by norm_num)
  have hgxu_li : MeasureTheory.LocallyIntegrable gxu := hgxumem.locallyIntegrable (by norm_num)
  have hgyu_li : MeasureTheory.LocallyIntegrable gyu := hgyumem.locallyIntegrable (by norm_num)
  -- ================================================================
  -- The canonical mollifier sequence and the mollified sequences.
  -- ================================================================
  set φ₀ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩ with hφ₀
  have hφ₀rout : Filter.Tendsto (fun n => (φ₀ n).rOut) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => (φ₀ n).rOut) = fun n : ℕ => (2 : ℝ) / (n + 2) := rfl
    rw [heq]
    exact Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set ρN : ℕ → ℂ → ℝ := fun n => (φ₀ n).normed volume with hρN
  have hρN_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρN n) :=
    fun n => (φ₀ n).contDiff_normed
  have hρN_cs : ∀ n, HasCompactSupport (ρN n) := fun n => (φ₀ n).hasCompactSupport_normed
  set un : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρN n) u (ContinuousLinearMap.lsmul ℝ ℝ) volume with hun
  set Pn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρN n) gxu (ContinuousLinearMap.lsmul ℝ ℝ) volume with hPn
  set Qn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρN n) gyu (ContinuousLinearMap.lsmul ℝ ℝ) volume with hQn
  -- `un` is `C^∞` and compactly supported.
  have hun_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (un n) := fun n =>
    HasCompactSupport.contDiff_convolution_left _ (hρN_cs n) (hρN_smooth n) hu_li
  have hun_cs : ∀ n, HasCompactSupport (un n) := fun n =>
    HasCompactSupport.convolution _ (hρN_cs n) hucs
  -- `(fderiv un) 1 = Pn`, `(fderiv un) I = Qn`.
  have hfd1 : ∀ n z, (fderiv ℝ (un n) z) 1 = Pn n z := fun n z =>
    fderiv_convolution_eq_of_weakDirDeriv hxweak hu_li hgxu_li (hρN_smooth n) (hρN_cs n) z
  have hfdI : ∀ n z, (fderiv ℝ (un n) z) Complex.I = Qn n z := fun n z =>
    fderiv_convolution_eq_of_weakDirDeriv hyweak hu_li hgyu_li (hρN_smooth n) (hρN_cs n) z
  -- `dz un = (1/2)(Pn - I Qn)`, `dzbar un = (1/2)(Pn + I Qn)`.
  have hdz_un : ∀ n z, dz (un n) z = (1 / 2 : ℂ) * (Pn n z - Complex.I * Qn n z) := by
    intro n z; rw [dz, hfd1 n z, hfdI n z]
  have hdzbar_un : ∀ n z, dzbar (un n) z = (1 / 2 : ℂ) * (Pn n z + Complex.I * Qn n z) := by
    intro n z; rw [dzbar, hfd1 n z, hfdI n z]
  -- ================================================================
  -- (Iso) `eLpNorm (dz un) 2 = eLpNorm (dzbar un) 2` for each `n`.
  -- ================================================================
  have hiso : ∀ n, eLpNorm (dz (un n)) 2 volume = eLpNorm (dzbar (un n)) 2 volume :=
    fun n => smooth_wirtinger_energy (hun_smooth n) (hun_cs n)
  -- ================================================================
  -- (Conv) `dz un → Du` and `dzbar un → Dbaru` in `L²`.
  -- ================================================================
  have hPconv : Filter.Tendsto (fun n => eLpNorm (fun z => Pn n z - gxu z) 2 volume)
      Filter.atTop (nhds 0) := convolution_tends_to_L2 hgxumem φ₀ hφ₀rout
  have hQconv : Filter.Tendsto (fun n => eLpNorm (fun z => Qn n z - gyu z) 2 volume)
      Filter.atTop (nhds 0) := convolution_tends_to_L2 hgyumem φ₀ hφ₀rout
  -- AE-strong-measurability facts.
  have hPn_aesm : ∀ n, AEStronglyMeasurable (Pn n) volume := fun n =>
    (HasCompactSupport.continuous_convolution_left _ (hρN_cs n)
      (hρN_smooth n).continuous hgxu_li).aestronglyMeasurable
  have hQn_aesm : ∀ n, AEStronglyMeasurable (Qn n) volume := fun n =>
    (HasCompactSupport.continuous_convolution_left _ (hρN_cs n)
      (hρN_smooth n).continuous hgyu_li).aestronglyMeasurable
  have hPn_cont : ∀ n, Continuous (Pn n) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρN_cs n)
      (hρN_smooth n).continuous hgxu_li
  have hQn_cont : ∀ n, Continuous (Qn n) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρN_cs n)
      (hρN_smooth n).continuous hgyu_li
  have hdz_aesm : ∀ n, AEStronglyMeasurable (dz (un n)) volume := fun n => by
    have hc : Continuous (dz (un n)) := by
      rw [show dz (un n) = fun z => (1 / 2 : ℂ) * (Pn n z - Complex.I * Qn n z)
        from funext (hdz_un n)]
      exact continuous_const.mul ((hPn_cont n).sub (continuous_const.mul (hQn_cont n)))
    exact hc.aestronglyMeasurable
  have hdzbar_aesm : ∀ n, AEStronglyMeasurable (dzbar (un n)) volume := fun n => by
    have hc : Continuous (dzbar (un n)) := by
      rw [show dzbar (un n) = fun z => (1 / 2 : ℂ) * (Pn n z + Complex.I * Qn n z)
        from funext (hdzbar_un n)]
      exact continuous_const.mul ((hPn_cont n).add (continuous_const.mul (hQn_cont n)))
    exact hc.aestronglyMeasurable
  -- Half-norm and `I`-norm as `ENNReal` constants.
  have hhalf_e : ‖(1 / 2 : ℂ)‖ₑ = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_norm]; norm_num
  have hI_e : ‖(Complex.I : ℂ)‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  -- A generic const-smul `eLpNorm` bound for the relevant lambdas.
  have hcsmul : ∀ (c : ℂ) (f : ℂ → ℂ),
      eLpNorm (fun z => c • f z) 2 volume = ‖c‖ₑ * eLpNorm f 2 volume := fun c f => by
    have := eLpNorm_const_smul (μ := volume) (p := 2) c f
    simpa using! this
  -- `eLpNorm (dz un - Du) ≤ (1/2)(eLpNorm (Pn-gxu) + eLpNorm (Qn-gyu))`, and similarly for ∂Bar.
  have htri_dz : ∀ n, eLpNorm (fun z => dz (un n) z - Du z) 2 volume ≤
      ENNReal.ofReal (1 / 2) *
        (eLpNorm (fun z => Pn n z - gxu z) 2 volume
          + eLpNorm (fun z => Qn n z - gyu z) 2 volume) := by
    intro n
    have heq : (fun z => dz (un n) z - Du z)
        = fun z => (1 / 2 : ℂ) • ((Pn n z - gxu z) - Complex.I • (Qn n z - gyu z)) := by
      funext z
      rw [hdz_un n z, hDu_def]
      simp only [smul_eq_mul]; ring
    rw [heq, hcsmul, hhalf_e]
    gcongr
    refine le_trans (eLpNorm_sub_le (by norm_num)) ?_
    gcongr
    rw [show (fun z => Complex.I • (Qn n z - gyu z))
        = (fun z => Complex.I • ((fun w => Qn n w - gyu w) z)) from rfl, hcsmul, hI_e, one_mul]
  have htri_dzbar : ∀ n, eLpNorm (fun z => dzbar (un n) z - Dbaru z) 2 volume ≤
      ENNReal.ofReal (1 / 2) *
        (eLpNorm (fun z => Pn n z - gxu z) 2 volume
          + eLpNorm (fun z => Qn n z - gyu z) 2 volume) := by
    intro n
    have heq : (fun z => dzbar (un n) z - Dbaru z)
        = fun z => (1 / 2 : ℂ) • ((Pn n z - gxu z) + Complex.I • (Qn n z - gyu z)) := by
      funext z
      rw [hdzbar_un n z, hDbaru_def]
      simp only [smul_eq_mul]; ring
    rw [heq, hcsmul, hhalf_e]
    gcongr
    refine le_trans (eLpNorm_add_le (by norm_num)) ?_
    gcongr
    rw [show (fun z => Complex.I • (Qn n z - gyu z))
        = (fun z => Complex.I • ((fun w => Qn n w - gyu w) z)) from rfl, hcsmul, hI_e, one_mul]
  -- The `L²`-distances `dz un → Du`, `dzbar un → Dbaru` tend to `0`.
  have hRHStendsto : Filter.Tendsto
      (fun n => ENNReal.ofReal (1 / 2) *
        (eLpNorm (fun z => Pn n z - gxu z) 2 volume
          + eLpNorm (fun z => Qn n z - gyu z) 2 volume))
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun n => eLpNorm (fun z => Pn n z - gxu z) 2 volume
          + eLpNorm (fun z => Qn n z - gyu z) 2 volume) Filter.atTop (nhds 0) := by
      have := hPconv.add hQconv; simpa using this
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 2)) hsum
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  have hdzdist : Filter.Tendsto (fun n => eLpNorm (fun z => dz (un n) z - Du z) 2 volume)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHStendsto
      (fun n => zero_le) htri_dz
  have hdzbardist : Filter.Tendsto
      (fun n => eLpNorm (fun z => dzbar (un n) z - Dbaru z) 2 volume)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHStendsto
      (fun n => zero_le) htri_dzbar
  -- eLpNorm continuity: `eLpNorm (a_n) → eLpNorm a` when `eLpNorm (a_n - a) → 0`.
  have hdzlim : Filter.Tendsto (fun n => eLpNorm (dz (un n)) 2 volume) Filter.atTop
      (nhds (eLpNorm Du 2 volume)) :=
    eLpNorm_tendsto_of_L2_dist hdz_aesm hDumem.aestronglyMeasurable hDumem.eLpNorm_lt_top.ne hdzdist
  have hdzbarlim : Filter.Tendsto (fun n => eLpNorm (dzbar (un n)) 2 volume) Filter.atTop
      (nhds (eLpNorm Dbaru 2 volume)) :=
    eLpNorm_tendsto_of_L2_dist hdzbar_aesm hDbarumem.aestronglyMeasurable
      hDbarumem.eLpNorm_lt_top.ne hdzbardist
  -- The two limits coincide by the per-`n` isometry.
  have hdzbarlim' : Filter.Tendsto (fun n => eLpNorm (dz (un n)) 2 volume) Filter.atTop
      (nhds (eLpNorm Dbaru 2 volume)) := by
    refine hdzbarlim.congr (fun n => ?_)
    exact (hiso n).symm
  exact tendsto_nhds_unique hdzlim hdzbarlim'

private lemma eLpNorm_two_le_of_indicator_bound {B : Set ℂ} (hBmeas : MeasurableSet B)
    {E f : ℂ → ℂ} {K : ℝ} (hE : AEStronglyMeasurable E volume)
    (hpt : ∀ᵐ z, ‖E z‖ₑ ≤ B.indicator (fun z => ENNReal.ofReal K * ‖f z‖ₑ) z) :
    eLpNorm E 2 volume ≤
      ENNReal.ofReal K * (∫⁻ z in B, ‖f z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
  have hroot (J : ℝ≥0∞) :
      ((ENNReal.ofReal K) ^ (2 : ℝ) * J) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal K * J ^ (1 / (2 : ℝ)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 from by norm_num, ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hE,
    show (2 : ℝ≥0∞).toReal = 2 from by norm_num, ← hroot]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ z, ‖E z‖ₑ ^ (2 : ℝ) ∂volume
      ≤ ∫⁻ z, (B.indicator (fun z => ENNReal.ofReal (K) * ‖f z‖ₑ) z) ^ (2 : ℝ)
          ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with z hz
        exact ENNReal.rpow_le_rpow hz (by norm_num)
    _ = ∫⁻ z in B, (ENNReal.ofReal (K) * ‖f z‖ₑ) ^ (2 : ℝ) ∂volume := by
        rw [← lintegral_indicator hBmeas]
        refine lintegral_congr (fun z => ?_)
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
          rw [ENNReal.zero_rpow_of_pos (by norm_num)]
    _ = (ENNReal.ofReal (K)) ^ (2 : ℝ)
          * ∫⁻ z in B, ‖f z‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [← lintegral_const_mul' _ _ (by
          exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
        refine lintegral_congr (fun z => ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]

private lemma cutoff_centered_memLp {χ : ℂ → ℝ} {F : ℂ → ℂ}
    (hχcont : Continuous χ) (hχcs : HasCompactSupport χ) (hF : MemLp F 2 volume) (c : ℂ) :
    MemLp (fun z => χ z • (F z - c)) 2 volume := by
  have hχmemTop : MemLp χ ∞ volume := hχcont.memLp_top_of_hasCompactSupport hχcs volume
  have hχc : MemLp (fun z => χ z • c) 2 volume :=
    (hχcont.smul continuous_const).memLp_of_hasCompactSupport
      (hχcs.smul_right (f' := fun _ : ℂ => c))
  have hχF := MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hF
  refine MemLp.ae_eq ?_ (hχF.sub hχc)
  filter_upwards with z
  exact (smul_sub (χ z) (F z) c).symm

private lemma cutoff_commutator_bounds {B : Set ℂ} {F Eχ Eχbar : ℂ → ℂ} {c : ℂ} {χ : ℂ → ℝ}
    {K : ℝ} (hCr0 : 0 ≤ K) (hχgrad : ∀ z, ‖fderiv ℝ χ z‖ ≤ K)
    (hsupp : tsupport χ ⊆ B)
    (hEχ_eq : ∀ z, Eχ z = (1 / 2 : ℂ) * ((((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
      - Complex.I * ((((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c))))
    (hEχbar_eq : ∀ᵐ z, Eχbar z = (1 / 2 : ℂ) * ((((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
      + Complex.I * ((((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c)))) :
    (∀ z, ‖Eχ z‖ₑ ≤ B.indicator (fun z => ENNReal.ofReal K * ‖F z - c‖ₑ) z) ∧
      (∀ᵐ z, ‖Eχbar z‖ₑ ≤ B.indicator (fun z => ENNReal.ofReal K * ‖F z - c‖ₑ) z) := by
  have hdχ_supp1 : Function.support (fun z => (fderiv ℝ χ z) 1) ⊆ B :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset (𝕜 := ℝ) 1).trans hsupp)
  have hdχ_suppI : Function.support (fun z => (fderiv ℝ χ z) Complex.I) ⊆ B :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset (𝕜 := ℝ) Complex.I).trans hsupp)
  -- The pointwise commutator enorm bound `‖E z‖ₑ ≤ (Cχ/r)‖F z - c‖ₑ` (for `E ∈ {Eχ, Eχbar}`).
  have hcomm_bd : ∀ (a b : ℝ), |a| ≤ K → |b| ≤ K → ∀ (w : ℂ),
      ‖(1 / 2 : ℂ) * (((a : ℝ) : ℂ) * w + Complex.I * (((b : ℝ) : ℂ) * w))‖ₑ
        ≤ ENNReal.ofReal (K) * ‖w‖ₑ ∧
      ‖(1 / 2 : ℂ) * (((a : ℝ) : ℂ) * w - Complex.I * (((b : ℝ) : ℂ) * w))‖ₑ
        ≤ ENNReal.ofReal (K) * ‖w‖ₑ := by
    intro a b ha hb w
    have hbound : ∀ (s : ℂ), s = (((a : ℝ) : ℂ) * w + Complex.I * (((b : ℝ) : ℂ) * w))
        ∨ s = (((a : ℝ) : ℂ) * w - Complex.I * (((b : ℝ) : ℂ) * w)) →
        ‖(1 / 2 : ℂ) * s‖ₑ ≤ ENNReal.ofReal (K) * ‖w‖ₑ := by
      intro s hs
      -- The two enorm building blocks: `‖a•w‖ₑ ≤ ofReal(Cχ/r)·‖w‖ₑ` and likewise for `b`.
      have hae : ‖((a : ℝ) : ℂ) * w‖ₑ ≤ ENNReal.ofReal (K) * ‖w‖ₑ := by
        rw [eNorm_mul]
        gcongr
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ha
      have hI_e : ‖(Complex.I : ℂ)‖ₑ = 1 := by
        rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
      have hbe : ‖Complex.I * (((b : ℝ) : ℂ) * w)‖ₑ ≤ ENNReal.ofReal (K) * ‖w‖ₑ := by
        rw [eNorm_mul, hI_e, one_mul, eNorm_mul]
        gcongr
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal hb
      have hsbd : ‖s‖ₑ ≤ ENNReal.ofReal (2 * (K)) * ‖w‖ₑ := by
        have htwo : ENNReal.ofReal (2 * (K)) * ‖w‖ₑ
            = ENNReal.ofReal (K) * ‖w‖ₑ + ENNReal.ofReal (K) * ‖w‖ₑ := by
          rw [← add_mul, ← ENNReal.ofReal_add hCr0 hCr0]; congr 2; ring
        rw [htwo]
        rcases hs with hs | hs
        · rw [hs]; exact le_trans (eNorm_add_le _ _) (add_le_add hae hbe)
        · rw [hs]; exact le_trans eNorm_sub_le (add_le_add hae hbe)
      calc ‖(1 / 2 : ℂ) * s‖ₑ = ‖(1 / 2 : ℂ)‖ₑ * ‖s‖ₑ := by rw [eNorm_mul]
        _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * (K)) * ‖w‖ₑ) := by
            refine mul_le_mul' ?_ hsbd
            rw [← ofReal_norm]; norm_num
        _ = ENNReal.ofReal (K) * ‖w‖ₑ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    constructor
    · exact hbound _ (Or.inl rfl)
    · exact hbound _ (Or.inr rfl)
  -- The operator norm bounds both directional derivatives.
  have hdχ1_bd : ∀ z, |(fderiv ℝ χ z) 1| ≤ K := by
    intro z
    calc |(fderiv ℝ χ z) 1| = ‖(fderiv ℝ χ z) 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ χ z‖ * ‖(1 : ℂ)‖ := (fderiv ℝ χ z).le_opNorm 1
      _ ≤ (K) * 1 := by
          refine mul_le_mul (hχgrad z) ?_ (norm_nonneg _) (by positivity)
          simp
      _ = K := mul_one _
  have hdχI_bd : ∀ z, |(fderiv ℝ χ z) Complex.I| ≤ K := by
    intro z
    calc |(fderiv ℝ χ z) Complex.I| = ‖(fderiv ℝ χ z) Complex.I‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ χ z‖ * ‖Complex.I‖ := (fderiv ℝ χ z).le_opNorm Complex.I
      _ ≤ (K) * 1 := by
          refine mul_le_mul (hχgrad z) ?_ (norm_nonneg _) (by positivity)
          rw [Complex.norm_I]
      _ = K := mul_one _
  -- The cutoff derivatives vanish outside their support.
  have hd1_zero : ∀ z, z ∉ B → (fderiv ℝ χ z) 1 = 0 := by
    intro z hz
    by_contra hne
    exact hz (hdχ_supp1 hne)
  have hdI_zero : ∀ z, z ∉ B → (fderiv ℝ χ z) Complex.I = 0 := by
    intro z hz
    by_contra hne
    exact hz (hdχ_suppI hne)
  -- Pointwise estimates with the cutoff support.
  have hEχ_pt : ∀ z, ‖Eχ z‖ₑ ≤ B.indicator (fun z => ENNReal.ofReal (K) * ‖F z - c‖ₑ) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [Set.indicator_of_mem hz, hEχ_eq z]
      exact (hcomm_bd _ _ (hdχ1_bd z) (hdχI_bd z) (F z - c)).2
    · rw [Set.indicator_of_notMem hz, hEχ_eq z, hd1_zero z hz, hdI_zero z hz]; simp
  have hEχbar_pt : ∀ᵐ z, ‖Eχbar z‖ₑ
      ≤ B.indicator (fun z => ENNReal.ofReal (K) * ‖F z - c‖ₑ) z := by
    filter_upwards [hEχbar_eq] with z hz
    by_cases hzm : z ∈ B
    · rw [Set.indicator_of_mem hzm, hz]
      exact (hcomm_bd _ _ (hdχ1_bd z) (hdχI_bd z) (F z - c)).1
    · rw [Set.indicator_of_notMem hzm, hz, hd1_zero z hzm, hdI_zero z hzm]; simp
  exact ⟨hEχ_pt, hEχbar_pt⟩

private lemma absorb_ennreal_linear_term {M : ℝ} (hM0 : 0 ≤ M)
    (h1M_pos : 0 < 1 - M) {X Y : ℝ≥0∞} (hXfin : X ≠ ⊤)
    (hself : X ≤ ENNReal.ofReal M * X + Y) : X ≤ ENNReal.ofReal ((1 - M)⁻¹) * Y := by
  -- Absorb `ofReal M · X`: `ofReal (1-M) · X ≤ Y`, hence `X ≤ ofReal ((1-M)⁻¹) · Y`.
  have hMabs : ENNReal.ofReal (1 - M) * X ≤ Y := by
    have hsub : X - ENNReal.ofReal M * X ≤ Y := tsub_le_iff_left.mpr hself
    have hfac : ENNReal.ofReal (1 - M) * X = X - ENNReal.ofReal M * X := by
      rw [ENNReal.ofReal_sub _ hM0, ENNReal.ofReal_one, ENNReal.sub_mul (fun _ _ => hXfin),
        one_mul]
    rwa [hfac]
  calc X = ENNReal.ofReal ((1 - M)⁻¹) * (ENNReal.ofReal (1 - M) * X) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ h1M_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((1 - M)⁻¹) * Y := by gcongr

private lemma caccioppoli_average_bound {F G R : ℂ → ℂ} {x : ℂ} {r Cχ M : ℝ}
    (hr : 0 < r) (hCχ0 : 0 ≤ Cχ) (h1M_pos : 0 < 1 - M)
    (hMaster :
      (∫⁻ z in Metric.ball x r, ‖G z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (2 * Cχ / ((1 - M) * r)) *
          (∫⁻ z in Metric.ball x (2 * r), ‖F z - (⨍ w in Metric.ball x (2 * r), F w)‖ₑ ^
            (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal ((1 - M)⁻¹) *
          (∫⁻ z in Metric.ball x (2 * r), ‖R z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) :
    (⨍⁻ z in Metric.ball x r, (‖G z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (((4 * Cχ + 2) / (1 - M)) / r) *
        (⨍⁻ z in Metric.ball x (2 * r),
          (‖F z - (⨍ w in Metric.ball x (2 * r), F w)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^
            (1 / (2 : ℝ)) +
      ENNReal.ofReal ((4 * Cχ + 2) / (1 - M)) *
        (⨍⁻ z in Metric.ball x (2 * r), (‖R z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
  set B : Set ℂ := Metric.ball x r with hB_def
  set B2 : Set ℂ := Metric.ball x (2 * r) with hB2_def
  set A : ℝ := (4 * Cχ + 2) / (1 - M) with hA_def
  have hA0 : 0 ≤ A := by positivity
  have hVolB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hVolBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  set c : ℂ := ⨍ w in B2, F w ∂volume
  set LHShalf : ℝ≥0∞ := (∫⁻ z in B, ‖G z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) with hLHShalf_def
  set oscHalf : ℝ≥0∞ := (∫⁻ z in B2, ‖F z - c‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))
    with hoscHalf_def
  set RHalf : ℝ≥0∞ := (∫⁻ z in B2, ‖R z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) with hRHalf_def
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_eq : ((NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hvolB : volume B = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    rw [hB_def, Complex.volume_ball, hpi_eq, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hvolB2 : volume B2 = ENNReal.ofReal (4 * r ^ 2 * Real.pi) := by
    rw [hB2_def, Complex.volume_ball, hpi_eq, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hVB_half : (volume B) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (r * Real.sqrt Real.pi) := by
    rw [hvolB, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [Real.mul_rpow (by positivity) hpi0.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
  have hvol_ratio : volume B2 = 4 * volume B := by
    rw [hvolB, hvolB2, show (4 : ℝ) * r ^ 2 * Real.pi = (4 : ℝ) * (r ^ 2 * Real.pi) from by ring,
      ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = (4 : ℝ≥0∞) from by
        simp [ENNReal.ofReal_ofNat]]
  have hVB2_half : (volume B2) ^ (1 / (2 : ℝ)) = 2 * (volume B) ^ (1 / (2 : ℝ)) := by
    rw [hvol_ratio, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 from by simp [ENNReal.ofReal_ofNat],
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      show (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 from by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) from by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) from by simp [ENNReal.ofReal_ofNat]]
  have hVB_half_ne0 : (volume B) ^ (1 / (2 : ℝ)) ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and_or]
    exact ⟨Or.inl hVolB0, Or.inr (by norm_num)⟩
  have hVB_half_top : (volume B) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVolBtop
  -- Rewrite the goal's `⨍⁻`-averages as `half / volume^{1/2}` and reduce to `hMaster`.
  simp only [← eNorm_eq_nnNorm]
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq,
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← hLHShalf_def, ← hoscHalf_def, ← hRHalf_def]
  rw [ENNReal.div_le_iff hVB_half_ne0 hVB_half_top]
  -- `RHS_goal * (volB)^{1/2}`: cancel the volume ratio (`(volB2)^{1/2} = 2·(volB)^{1/2}`).
  have hofReal_half : ENNReal.ofReal (1 / 2) = (1 : ℝ≥0∞) / 2 := by
    rw [show (1 / 2 : ℝ≥0∞) = (ENNReal.ofReal 1) / (ENNReal.ofReal 2) from by
      simp [ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
  have hhalf_ratio : (volume B) ^ (1 / (2 : ℝ)) / (volume B2) ^ (1 / (2 : ℝ))
      = ENNReal.ofReal (1 / 2) := by
    rw [hofReal_half, hVB2_half,
      show (volume B) ^ (1 / (2 : ℝ)) / (2 * (volume B) ^ (1 / (2 : ℝ)))
        = 1 * (volume B) ^ (1 / (2 : ℝ)) / (2 * (volume B) ^ (1 / (2 : ℝ))) from by rw [one_mul],
      ENNReal.mul_div_mul_right 1 2 hVB_half_ne0 hVB_half_top]
  have hosc_cancel : oscHalf / (volume B2) ^ (1 / (2 : ℝ)) * (volume B) ^ (1 / (2 : ℝ))
      = ENNReal.ofReal (1 / 2) * oscHalf := by
    rw [ENNReal.mul_comm_div, hhalf_ratio, mul_comm]
  have hR_cancel : RHalf / (volume B2) ^ (1 / (2 : ℝ)) * (volume B) ^ (1 / (2 : ℝ))
      = ENNReal.ofReal (1 / 2) * RHalf := by
    rw [ENNReal.mul_comm_div, hhalf_ratio, mul_comm]
  rw [add_mul, mul_assoc, mul_assoc, hosc_cancel, hR_cancel]
  -- Final term-by-term comparison, both coefficients dominated.
  refine le_trans hMaster (add_le_add ?_ ?_)
  · -- oscHalf coefficient: `2Cχ/((1-M)r) ≤ A/r · (1/2)`.
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A / r)]
    gcongr
    rw [hA_def,
      show (4 * Cχ + 2) / (1 - M) / r * (1 / 2) = (2 * Cχ + 1) / ((1 - M) * r) from by
        field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hCχ0, h1M_pos, hr]
  · -- RHalf coefficient: `(1-M)⁻¹ ≤ A · (1/2)`.
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA0]
    gcongr
    rw [hA_def,
      show (4 * Cχ + 2) / (1 - M) * (1 / 2) = (2 * Cχ + 1) / (1 - M) from by field_simp; ring,
      inv_eq_one_div]
    rw [div_le_div_iff₀ h1M_pos h1M_pos]
    nlinarith [hCχ0, h1M_pos]


private lemma cutoff_gradient_half_energy_le {B B2 : Set ℂ} {χ : ℂ → ℝ}
    {μ F G Gx Gy R Du Dbaru : ℂ → ℂ} {c : ℂ} {M Cχ r : ℝ}
    (hBmeas : MeasurableSet B) (hB2meas : MeasurableSet B2)
    (hM0 : 0 ≤ M) (h1M_pos : 0 < 1 - M) (hr : 0 < r) (hCχ0 : 0 ≤ Cχ)
    (hμmeas : Measurable μ) (hμessSup_eq : eLpNormEssSup μ volume = ENNReal.ofReal M)
    (hGmem : MemLp G 2 volume) (hRmem : MemLp R 2 volume) (hχmemTop : MemLp χ ∞ volume)
    (hDumem : MemLp Du 2 volume) (hDbarumem : MemLp Dbaru 2 volume)
    (hEnergy : eLpNorm Du 2 volume = eLpNorm Dbaru 2 volume)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) (hχB : ∀ z ∈ B, χ z = 1)
    (hsupp_sub_B2 : tsupport χ ⊆ B2) (hχgrad : ∀ z, ‖fderiv ℝ χ z‖ ≤ Cχ / r)
    (hGdef : ∀ z, G z = (1 / 2 : ℂ) * (Gx z - Complex.I * Gy z))
    (hRrel : ∀ᵐ z, (1 / 2 : ℂ) * (Gx z + Complex.I * Gy z) = μ z * G z + R z)
    (hDu_def : Du = fun z => (1 / 2 : ℂ) *
      ((χ z • Gx z + (fderiv ℝ χ z) 1 • (F z - c)) -
        Complex.I * (χ z • Gy z + (fderiv ℝ χ z) Complex.I • (F z - c))))
    (hDbaru_def : Dbaru = fun z => (1 / 2 : ℂ) *
      ((χ z • Gx z + (fderiv ℝ χ z) 1 • (F z - c)) +
        Complex.I * (χ z • Gy z + (fderiv ℝ χ z) Complex.I • (F z - c)))) :
    (∫⁻ z in B, ‖G z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (2 * Cχ / ((1 - M) * r)) *
        (∫⁻ z in B2, ‖F z - c‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((1 - M)⁻¹) *
        (∫⁻ z in B2, ‖R z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
  classical
  -- Abbreviations for the gradient-norm constant `Cχ/r` and the half-balls' supports.
  have hCr0 : (0 : ℝ) ≤ Cχ / r := by positivity
  have hχ_supp : Function.support χ ⊆ B2 := (subset_tsupport χ).trans hsupp_sub_B2
  -- `χ•G` is in `L²` (`MemLp.smul`), with the convenient enorm identity `‖χ•G‖ₑ = ‖χ‖ₑ·‖G‖ₑ`.
  have hχG2 : MemLp (fun z => χ z • G z) 2 volume :=
    MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hGmem
  have hχR2 : MemLp (fun z => χ z • R z) 2 volume :=
    MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hRmem
  -- `μ·G` is in `L²` (`‖μ‖∞ < ∞`), hence so is `χ•(μ·G)`.
  have hμG2 : MemLp (fun z => μ z * G z) 2 volume := by
    have := MemLp.smul (r := 2) (p := ∞) (q := 2)
      (μ := volume) (f := G) (φ := μ) ?_ hGmem
    · refine MemLp.ae_eq ?_ this
      filter_upwards with z; simp [smul_eq_mul]
    · rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,
        eLpNorm_exponent_top hμmeas.aestronglyMeasurable, hμessSup_eq]
      exact ENNReal.ofReal_lt_top
  have hχμG2 : MemLp (fun z => χ z • (μ z * G z)) 2 volume :=
    MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hμG2
  -- ‖μ z‖ₑ ≤ ofReal M a.e.
  have hμae : ∀ᵐ z ∂(volume : Measure ℂ), (‖μ z‖ₑ) ≤ ENNReal.ofReal M := by
    filter_upwards [ae_le_eLpNormEssSup (f := μ) (μ := volume)] with z hz
    rwa [hμessSup_eq] at hz
  -- ================================================================
  -- (D-split) `Du = χ•G + Eχ`, `Dbaru =ᵐ χ•(μG) + χ•R + Eχbar`,  with the commutator bound.
  -- ================================================================
  -- `Du z - χ z • G z` and `Dbaru z - χ z•(μG z) - χ z•R z` are commutators `≲ (Cχ/r)‖F-c‖`.
  set Eχ : ℂ → ℂ := fun z => Du z - χ z • G z with hEχ_def
  set Eχbar : ℂ → ℂ := fun z => Dbaru z - χ z • (μ z * G z) - χ z • R z with hEχbar_def
  -- Pointwise formulas for the commutators (purely algebraic, using `hGdef`/`hRrel`).
  have hEχ_eq : ∀ z, Eχ z = (1 / 2 : ℂ) * ((((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
      - Complex.I * ((((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c))) := by
    intro z
    simp only [hEχ_def, hDu_def, Complex.real_smul]
    rw [hGdef z]; ring
  have hEχbar_eq : ∀ᵐ z, Eχbar z = (1 / 2 : ℂ) * ((((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
      + Complex.I * ((((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c))) := by
    filter_upwards [hRrel] with z hz
    simp only [hEχbar_def, hDbaru_def, Complex.real_smul]
    have hrel : (1 / 2 : ℂ) * (Gx z + Complex.I * Gy z) = μ z * G z + R z := hz
    -- `(1/2)(χGx + (∂χ)(F-c) + I(χGy + (∂χ)(F-c))) = χ((1/2)(Gx+IGy)) + commutator`
    have hkey : (1 / 2 : ℂ) * (((χ z : ℝ) : ℂ) * Gx z + (((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
        + Complex.I * (((χ z : ℝ) : ℂ) * Gy z
          + (((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c)))
        = ((χ z : ℝ) : ℂ) * ((1 / 2 : ℂ) * (Gx z + Complex.I * Gy z))
          + (1 / 2 : ℂ) * ((((fderiv ℝ χ z) 1 : ℝ) : ℂ) * (F z - c)
            + Complex.I * ((((fderiv ℝ χ z) Complex.I : ℝ) : ℂ) * (F z - c))) := by ring
    rw [hkey, hrel]; ring
  -- The half-norms over `2B` and the gradient energy over `B`.
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set oscHalf : ℝ≥0∞ := (∫⁻ z in B2, ‖F z - c‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))
    with hoscHalf_def
  set RHalf : ℝ≥0∞ := (∫⁻ z in B2, ‖R z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) with hRHalf_def
  obtain ⟨hEχ_pt, hEχbar_pt⟩ :=
    cutoff_commutator_bounds hCr0 hχgrad hsupp_sub_B2 hEχ_eq hEχbar_eq
  have hχR_pt : ∀ z, ‖χ z • R z‖ₑ ≤ B2.indicator (fun z => ‖R z‖ₑ) z := by
    intro z
    by_cases hz : z ∈ B2
    · rw [Set.indicator_of_mem hz, Complex.real_smul, eNorm_mul]
      calc ‖((χ z : ℝ) : ℂ)‖ₑ * ‖R z‖ₑ ≤ 1 * ‖R z‖ₑ := by
            gcongr
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hχ0 z)]
            exact ENNReal.ofReal_le_one.2 (hχ1 z)
        _ = ‖R z‖ₑ := one_mul _
    · rw [Set.indicator_of_notMem hz]
      have hχz : χ z = 0 := Function.notMem_support.1 (fun h => hz (hχ_supp h))
      rw [hχz]; simp
  -- The `L²`-mass bounds: `eLpNorm E ≤ ofReal(Cχ/r)·oscHalf` and `eLpNorm (χ•R) ≤ RHalf`.
  -- `eLpNorm E 2 = (∫⁻ ‖E‖²)^{1/2}`, for any `E`.
  have heLp_sq : ∀ (E : ℂ → ℂ), AEStronglyMeasurable E volume → eLpNorm E 2 volume
      = (∫⁻ z, ‖E z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
    intro E hE
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hE,
      show (2 : ℝ≥0∞).toReal = 2 from by norm_num]
  -- Helper: `(K² · J)^{1/2} = ofReal K · J^{1/2}` for `K ≥ 0`.
  have hsqrt_const : ∀ (K : ℝ) (J : ℝ≥0∞), 0 ≤ K →
      ((ENNReal.ofReal K) ^ (2 : ℝ) * J) ^ (1 / (2 : ℝ))
        = ENNReal.ofReal K * J ^ (1 / (2 : ℝ)) := by
    intro K J hK
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 from by norm_num, ENNReal.rpow_one]
  have hχR_eLp : eLpNorm (fun z => χ z • R z) 2 volume ≤ RHalf := by
    refine (eLpNorm_two_le_of_indicator_bound hB2meas (f := R) (K := 1)
      hχR2.aestronglyMeasurable ?_).trans ?_
    · filter_upwards with z
      simpa only [ENNReal.ofReal_one, one_mul] using hχR_pt z
    · simp only [ENNReal.ofReal_one, one_mul, hRHalf_def, le_refl]
  -- `eLpNorm (χ•(μG)) ≤ ofReal M · eLpNorm (χ•G)`.
  have hχμG_eLp : eLpNorm (fun z => χ z • (μ z * G z)) 2 volume
      ≤ ENNReal.ofReal M * eLpNorm (fun z => χ z • G z) 2 volume := by
    rw [heLp_sq _ hχμG2.aestronglyMeasurable, heLp_sq _ hχG2.aestronglyMeasurable,
      ← hsqrt_const M _ hM0]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← lintegral_const_mul' _ _ (by
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono_ae ?_
    filter_upwards [hμae] with z hz
    rw [Complex.real_smul, Complex.real_smul, eNorm_mul, eNorm_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (ENNReal.ofReal M) ^ (2 : ℝ) * (‖((χ z : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * ‖G z‖ₑ ^ (2 : ℝ))
        = ‖((χ z : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * ((ENNReal.ofReal M) ^ (2 : ℝ) * ‖G z‖ₑ ^ (2 : ℝ)) from by
      ring]
    have hmono : (‖μ z‖ₑ) ^ (2 : ℝ) ≤ (ENNReal.ofReal M) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hz (by norm_num)
    gcongr
  -- ================================================================
  -- (Absorb) The energy equality + the mass bounds yield `(1-M)·X ≤ Y`.
  -- ================================================================
  set X : ℝ≥0∞ := eLpNorm (fun z => χ z • G z) 2 volume with hX_def
  have hXfin : X ≠ ⊤ := hχG2.eLpNorm_lt_top.ne
  -- AESM facts.
  have hEχ_aesm : AEStronglyMeasurable Eχ volume :=
    hDumem.aestronglyMeasurable.sub hχG2.aestronglyMeasurable
  have hEχbar_aesm : AEStronglyMeasurable Eχbar volume :=
    (hDbarumem.aestronglyMeasurable.sub hχμG2.aestronglyMeasurable).sub hχR2.aestronglyMeasurable
  -- Commutator `L²` bounds.
  have hEχ_le : eLpNorm Eχ 2 volume ≤ ENNReal.ofReal (Cχ / r) * oscHalf :=
    eLpNorm_two_le_of_indicator_bound hB2meas hEχ_aesm (Filter.Eventually.of_forall hEχ_pt)
  have hEχbar_le : eLpNorm Eχbar 2 volume ≤ ENNReal.ofReal (Cχ / r) * oscHalf :=
    eLpNorm_two_le_of_indicator_bound hB2meas hEχbar_aesm hEχbar_pt
  -- `X ≤ eLpNorm Du + eLpNorm Eχ`.
  have hX_upper : X ≤ eLpNorm Du 2 volume + eLpNorm Eχ 2 volume := by
    have heq : (fun z => χ z • G z) = fun z => Du z - Eχ z := by
      funext z; rw [hEχ_def]; ring
    rw [hX_def, heq]
    exact eLpNorm_sub_le (by norm_num)
  -- `eLpNorm Dbaru ≤ eLpNorm (χμG) + eLpNorm (χR) + eLpNorm Eχbar`.
  have hDbar_upper : eLpNorm Dbaru 2 volume ≤
      eLpNorm (fun z => χ z • (μ z * G z)) 2 volume
        + eLpNorm (fun z => χ z • R z) 2 volume + eLpNorm Eχbar 2 volume := by
    have heq : Dbaru = fun z => (χ z • (μ z * G z) + χ z • R z) + Eχbar z := by
      funext z; rw [hEχbar_def]; ring
    rw [heq]
    refine le_trans (eLpNorm_add_le (by norm_num)) ?_
    gcongr
    exact eLpNorm_add_le (by norm_num)
  -- Combine: `X ≤ ofReal M · X + Y` with `Y = RHalf + 2·ofReal(Cχ/r)·oscHalf`.
  set Y : ℝ≥0∞ := RHalf + 2 * (ENNReal.ofReal (Cχ / r) * oscHalf) with hY_def
  have hself : X ≤ ENNReal.ofReal M * X + Y := by
    calc X ≤ eLpNorm Du 2 volume + eLpNorm Eχ 2 volume := hX_upper
      _ = eLpNorm Dbaru 2 volume + eLpNorm Eχ 2 volume := by rw [hEnergy]
      _ ≤ (eLpNorm (fun z => χ z • (μ z * G z)) 2 volume
            + eLpNorm (fun z => χ z • R z) 2 volume + eLpNorm Eχbar 2 volume)
            + eLpNorm Eχ 2 volume := by gcongr
      _ ≤ (ENNReal.ofReal M * X + RHalf + ENNReal.ofReal (Cχ / r) * oscHalf)
            + ENNReal.ofReal (Cχ / r) * oscHalf := by
          gcongr
      _ = ENNReal.ofReal M * X + Y := by rw [hY_def]; ring
  have hX_le := absorb_ennreal_linear_term hM0 h1M_pos hXfin hself
  -- The gradient half-energy over `B`, dominated by `X` (χ ≡ 1 on `B`).
  set LHShalf : ℝ≥0∞ := (∫⁻ z in B, ‖G z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) with hLHShalf_def
  have hLHS_le_X : LHShalf ≤ X := by
    rw [hLHShalf_def, hX_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top hχG2.aestronglyMeasurable,
      show (2 : ℝ≥0∞).toReal = 2 from by norm_num]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc (∫⁻ z in B, ‖G z‖ₑ ^ (2 : ℝ) ∂volume)
        = ∫⁻ z in B, ‖χ z • G z‖ₑ ^ (2 : ℝ) ∂volume := by
          refine setLIntegral_congr_fun hBmeas (fun z hz => ?_)
          have hχz : χ z = 1 := hχB z hz
          rw [Complex.real_smul, hχz]; simp
      _ ≤ ∫⁻ z, ‖χ z • G z‖ₑ ^ (2 : ℝ) ∂volume := setLIntegral_le_lintegral _ _
  -- Master half-energy inequality (the commutator-absorbed Caccioppoli).
  have hMaster : LHShalf ≤ ENNReal.ofReal (2 * Cχ / ((1 - M) * r)) * oscHalf
      + ENNReal.ofReal ((1 - M)⁻¹) * RHalf := by
    refine le_trans hLHS_le_X (le_trans hX_le (le_of_eq ?_))
    rw [hY_def, mul_add]
    rw [show ENNReal.ofReal ((1 - M)⁻¹) * (2 * (ENNReal.ofReal (Cχ / r) * oscHalf))
        = ENNReal.ofReal (2 * Cχ / ((1 - M) * r)) * oscHalf from by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by simp [ENNReal.ofReal_ofNat],
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp]
    rw [add_comm]
  exact hMaster

/-- **N3 (`caccioppoli_of_beltrami`).** The **`f`-level Caccioppoli (reverse-Poincaré)
inequality** for a weak holomorphic gradient `G = ½(Gx − I·Gy)` of a primitive `F` (weak
partials `Gx, Gy`) that solves the **differential** Beltrami relation `∂BarF = μ·∂F + R`, i.e.
`½(Gx + I·Gy) = μ·G + R` a.e., with inhomogeneity `R ∈ L²`.

There is a constant `A ≥ 0`, depending only on `‖μ‖∞` (hence **independent of the ball**
`x, r` and of the solution), such that on every ball `B = ball x r` the gradient energy is
bounded by the oscillation of `F` on the doubled ball `2B = ball x (2r)` (scaled by `r⁻²`)
plus the inhomogeneity:
`(⨍⁻_{B} ‖G‖²)^(1/2) ≤ A · r⁻¹ · (⨍⁻_{2B} ‖F − F_{2B}‖²)^(1/2)
    + A · (⨍⁻_{2B} ‖R‖²)^(1/2)`.

The localized relation is consumed as a hypothesis; the caller `reverseHolder_of_weakGradient`
(S1) supplies it (with `R = ½(Gx + I·Gy) − μ·G`, automatically `L²`), so no `L²`-Beurling
machinery enters here.

*Derivation.* Test the differential relation against `φ = χ²·(F − F_{2B})` for a cutoff `χ`
adapted to `B` (with `|∇χ| ≲ r⁻¹`), using the weak IBP node N2 (the test function is only
`W^{1,2}`). The cross term and the `∇χ`-commutator are absorbed by the ellipticity `‖μ‖∞ < 1`,
converting the gradient energy on `B` into the lower-order oscillation
`r⁻²·⨍⁻_{2B}‖F − F_{2B}‖²` plus the forcing `‖R‖`, the classical Caccioppoli step.
*Dependency:* N2. -/
theorem caccioppoli_of_beltrami {μ : ℂ → ℂ}
    (hμmeas : Measurable μ) (hμfin : eLpNormEssSup μ volume ≠ ⊤)
    (hμbound : eLpNormEssSup μ volume < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {F G Gx Gy R : ℂ → ℂ},
      MemLp F 2 volume → MemLp G 2 volume → MemLp R 2 volume →
      MemLp Gx 2 volume → MemLp Gy 2 volume →
      HasWeakDirDeriv 1 Gx F Set.univ → HasWeakDirDeriv Complex.I Gy F Set.univ →
      (∀ z, G z = (1 / 2 : ℂ) * (Gx z - Complex.I * Gy z)) →
      (∀ᵐ z, (1 / 2 : ℂ) * (Gx z + Complex.I * Gy z) = μ z * G z + R z) →
        ∀ (x : ℂ) (r : ℝ), 0 < r →
          (⨍⁻ z in Metric.ball x r, (‖G z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) ≤
            ENNReal.ofReal (A / r) *
              (⨍⁻ z in Metric.ball x (2 * r),
                (‖F z - (⨍ w in Metric.ball x (2 * r), F w)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume)
                ^ (1 / (2 : ℝ)) +
            ENNReal.ofReal A *
              (⨍⁻ z in Metric.ball x (2 * r), (‖R z‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂volume)
                ^ (1 / (2 : ℝ)) := by
  classical
  -- The uniform cutoff gradient constant `Cχ` (ball-independent).
  obtain ⟨Cχ, hCχ0, hCut⟩ := exists_cutoff_ball_uniform
  -- `M := ‖μ‖∞.toReal < 1`.
  set M : ℝ := (eLpNormEssSup μ volume).toReal with hM_def
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hμessSup_eq : eLpNormEssSup μ volume = ENNReal.ofReal M := by
    rw [hM_def, ENNReal.ofReal_toReal hμfin]
  have hM1 : M < 1 := by
    rw [hM_def]
    have : (1 : ℝ≥0∞).toReal = 1 := by norm_num
    rw [← this]
    exact (ENNReal.toReal_lt_toReal hμfin (by norm_num)).mpr hμbound
  have h1M0 : (0 : ℝ) < 1 - M := by linarith
  -- The combined Caccioppoli constant.
  refine ⟨(4 * Cχ + 2) / (1 - M), by positivity, ?_⟩
  intro F G Gx Gy R hFmem hGmem hRmem hGxmem hGymem hGxweak hGyweak hGdef hRrel x r hr
  -- ====================================================================
  -- (Setup) The cutoff `χ`, the centring constant `c = ⨍_{2B} F`, the balls.
  -- ====================================================================
  set B : Set ℂ := Metric.ball x r with hB_def
  set B2 : Set ℂ := Metric.ball x (2 * r) with hB2_def
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hB2meas : MeasurableSet B2 := measurableSet_ball
  set c : ℂ := ⨍ w in B2, F w ∂volume with hc_def
  -- The cutoff adapted to `B`.
  obtain ⟨χ, hχcd, hχcs, hχ0, hχ1, hχB, hχsupp, hχgrad⟩ := hCut x r hr
  have hχcont : Continuous χ := hχcd.continuous
  have hsupp_sub_B2 : tsupport χ ⊆ B2 := by
    refine hχsupp.trans ?_
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [hB2_def, Metric.mem_ball]
    exact lt_of_le_of_lt hz (by linarith)
  -- ====================================================================
  -- (u, gxu, gyu) the cutoff product and its weak partials.
  -- ====================================================================
  set u : ℂ → ℂ := fun z => χ z • (F z - c) with hu_def
  set gxu : ℂ → ℂ := fun z => χ z • Gx z + ((fderiv ℝ χ z) 1) • (F z - c) with hgxu_def
  set gyu : ℂ → ℂ := fun z => χ z • Gy z + ((fderiv ℝ χ z) Complex.I) • (F z - c) with hgyu_def
  obtain ⟨hxweak, hyweak⟩ :=
    cutoff_weak_partials (c := c) hFmem hGxmem hGymem hGxweak hGyweak hχcd
  -- `MemLp` of `u`, `gxu`, `gyu` at `L²`, with compact support.
  have hHT221 : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one, ENNReal.inv_two_add_inv_two]⟩
  have hχmemTop : MemLp χ ∞ volume :=
    hχcont.memLp_top_of_hasCompactSupport hχcs volume
  have humem : MemLp u 2 volume := cutoff_centered_memLp hχcont hχcs hFmem c
  have hucs : HasCompactSupport u := hχcs.smul_right (f' := fun z => F z - c)
  have hχGx2 : MemLp (fun z => χ z • Gx z) 2 volume :=
    MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hGxmem
  have hχGy2 : MemLp (fun z => χ z • Gy z) 2 volume :=
    MemLp.smul (r := 2) (p := ∞) (q := 2) hχmemTop hGymem
  have hdχcont (v : ℂ) : Continuous (fun z => (fderiv ℝ χ z) v) :=
    (hχcd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdχcs (v : ℂ) : HasCompactSupport (fun z => (fderiv ℝ χ z) v) :=
    HasCompactSupport.fderiv_apply ℝ hχcs v
  have hgxumem : MemLp gxu 2 volume :=
    hχGx2.add (cutoff_centered_memLp (hdχcont 1) (hdχcs 1) hFmem c)
  have hgyumem : MemLp gyu 2 volume :=
    hχGy2.add (cutoff_centered_memLp (hdχcont Complex.I) (hdχcs Complex.I) hFmem c)
  -- The weak `∂` and `∂Bar` of `u`.
  set Du : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (gxu z - Complex.I * gyu z) with hDu_def
  set Dbaru : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (gxu z + Complex.I * gyu z) with hDbaru_def
  have hDumem : MemLp Du 2 volume := by
    have hmem := (hgxumem.sub (hgyumem.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    refine MemLp.ae_eq ?_ hmem
    filter_upwards with z
    simp only [hDu_def, Pi.sub_apply]
  have hDbarumem : MemLp Dbaru 2 volume := by
    have hmem := (hgxumem.add (hgyumem.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    refine MemLp.ae_eq ?_ hmem
    filter_upwards with z
    simp only [hDbaru_def, Pi.add_apply]
  -- ====================================================================
  -- (E) KEY ENERGY EQUALITY: `eLpNorm Du 2 = eLpNorm Dbaru 2`.
  -- ====================================================================
  have hEnergy : eLpNorm Du 2 volume = eLpNorm Dbaru 2 volume :=
    weak_wirtinger_energy humem hgxumem hgyumem hucs hxweak hyweak hDumem hDbarumem
  -- ====================================================================
  -- (Cacc) The Caccioppoli bound from the energy equality.
  -- ====================================================================
  have hMaster := cutoff_gradient_half_energy_le (c := c) hBmeas hB2meas hM0 h1M0 hr hCχ0
    hμmeas hμessSup_eq hGmem hRmem hχmemTop hDumem hDbarumem hEnergy
    hχ0 hχ1 hχB hsupp_sub_B2 hχgrad hGdef hRrel rfl rfl
  exact caccioppoli_average_bound (F := F) hr hCχ0 h1M0 hMaster

end NoWanderingDomains
