/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.Sobolev.Mollifier
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.CalderonZygmund
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Convolution
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.HardyLittlewood
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.DyadicLebesgue
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The Gehring reverse-Hölder self-improvement

This development proves the **higher-integrability residual** of Bojarski's theorem: an
`L²` Beltrami fixed point `G = h + T(μ·G)` with `‖μ‖∞ < 1` is automatically locally
`Lᵠ` for some `q > 2`, with *no* `Lᵖ` hypothesis on the inhomogeneity `h`. Classically
this is the **Gehring reverse-Hölder / Caccioppoli self-improvement lemma**.

`Sobolev` is the head module of the `GehringHigherIntegrability/` chain — every other module
imports it (transitively) — so it carries this development overview alongside its own content
(the endpoint Sobolev embedding and cutoffs; see "This file" below). There is no aggregator
module: downstream consumers import the specific node they need
(e.g. `Beurling/Beltrami` → `Residual` → `SelfImprovement`).

## The f-level reverse-Hölder

The reverse-Hölder gain cannot be derived from the bare fixed-point equation
`G = h + T(μ·G)` alone: the `L² ⟹ L¹` reverse-Hölder gain is a *Sobolev–Poincaré*
phenomenon on the **primitive** `F` of which `G` is the weak holomorphic gradient
(`G = ∂F`). The reverse-Hölder node is therefore stated at the **`f`-level**: it takes the
primitive bundle `(F, Gx, Gy)` (which L5 `dz_cutoff_eq_beurling_repr` constructs and hands
back), and reduces to two analytic nodes — a Sobolev–Poincaré inequality on balls and an
`f`-level Caccioppoli inequality obtained by weak integration by parts against the test
function `χ²(F − F_B)`.

The development is decomposed into the following dependency-ordered nodes:

* **N1** `sobolevPoincare_ball` — Sobolev–Poincaré on a ball for a `W^{1,2}` primitive
  `F` with weak gradient `(Gx, Gy)`: the `L²`-oscillation of `F` on a ball is bounded by
  `r` times the `L¹`-average of `‖∇F‖`.
* **N2** `weakIBP_against_W12` — weak integration by parts admitting a `W^{1,2}` compactly
  supported test function (not just `C^∞`), e.g. `φ = χ²(F − c)`.
* **N3** `caccioppoli_of_beltrami` — the `f`-level Caccioppoli inequality: the gradient
  energy `⨍⁻_B ‖G‖²` is bounded by `r⁻²·⨍⁻_{2B}‖F − F_B‖² + ‖h‖`-terms, by testing the
  Beltrami structure against `χ²(F − F_B)` via N2.
* **S1** `reverseHolder_of_weakGradient` — the **`f`-level reverse-Hölder** inequality on
  every ball, derived from N3 (Caccioppoli) + N1 (Sobolev–Poincaré): the `r⁻¹` from
  Caccioppoli cancels the `r` from Sobolev–Poincaré, yielding a scale-invariant constant
  `A`.
* **S2** `gehring_selfImprovement` — the **general, equation-agnostic** Gehring lemma:
  a nonnegative locally-`Lᵠ` weight satisfying a reverse-Hölder inequality on all balls
  (with a controlled lower-order term) is locally `L^{q+ε}` for some `ε > 0`.
* **S3** `beltrami_fixedPoint_memLpLocOn` — the restated residual: assemble S1 + S2
  to upgrade an `L²` Beltrami fixed point (carrying its primitive bundle) to `Lᵠ_loc`,
  `q > 2`.

## File organization

The nodes are split across the `GehringHigherIntegrability/` directory, in dependency order
(each module imports its predecessor in the list):

* `Sobolev` (this file) — the sound planar endpoint Sobolev embedding `‖u‖₂ ≤ C·‖∇u‖₁` and
  the adapted smooth cutoffs with the `1/r` gradient bound.
* `Poincare` — the `(1,1)`-Poincaré inequality `poincare_one_one_ball`.
* `SobolevPoincare` — the Sobolev–Poincaré node N1 (`sobolevPoincare_ball`).
* `Caccioppoli` — the weak IBP node N2 and the Caccioppoli inequality N3.
* `ReverseHolder` — the `f`-level reverse-Hölder inequality S1.
* `SelfImprovementCore` — the Calderón–Zygmund good-λ machinery (S2, part I): the radius
  hole-filling iteration `giaquinta_iteration` and the stopping/density/cover/engine
  lemmas, up to the honest exponent-1 good-λ integral.
* `SelfImprovement` — the collar-free good-λ companion, the `Žₙ`-truncation hole-filling
  pillars, and the assembled abstract lemma `gehring_selfImprovement` (S2, part II).
* `Residual` — the restated residual `beltrami_fixedPoint_memLpLocOn` (S3).

## Infrastructure consumed by N1 (the Sobolev–Poincaré proof)

The Sobolev–Poincaré node `sobolevPoincare_ball` is discharged by mollifying
the primitive `F` to `C¹` (Mathlib's `MeasureTheory.MemLp.exist_eLpNorm_sub_le`)
and applying Mathlib's Gagliardo–Nirenberg–Sobolev
inequality `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`
(`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`) at `n = finrank ℝ ℂ = 2`,
`p = 2` (the Hölder conjugate of `2`), to the mean-subtracted localized function, then
passing the weak gradient `(Gx, Gy)` to the Fréchet derivative in the `L¹` limit.

## Infrastructure consumed by S2 (the Gehring proof)

The general self-improvement node `gehring_selfImprovement` is discharged
using the **Hardy–Littlewood maximal function stack from the Carleson library**
(`Carleson.ToMathlib.HardyLittlewood`):

* `maximalFunction` — the (centered, ball-averaged)
  maximal operator over a countable family of balls.
* `hasWeakType_maximalFunction_one` — the weak-(1,1) endpoint of the maximal operator.
* `hasStrongType_maximalFunction_one` — the strong-(p,p) bound for `1 < p`.
* the Vitali covering `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` and
  `measure_biUnion_le_lintegral` for the good-λ / stopping-time decomposition,

together with Mathlib's **layer-cake** representation
(`MeasureTheory.lintegral_eq_lintegral_meas_lt`, `Mathlib.MeasureTheory.Integral.Layercake`)
and the average notation `⨍⁻` (`MeasureTheory.laverage`,
`Mathlib.MeasureTheory.Integral.Average`). The Carleson maximal stack is already a dependency
(see `Beurling/Kernel.lean`).

All nodes (N1, N2, N3, S1, S2, S3) are proved across the modules listed above, so the
downstream consumer `beltrami_fixedPoint_memLpLocOn_of_memLp_two` (in `Beurling/Beltrami.lean`)
is fully discharged.

## This file (`Sobolev`)

The sound planar endpoint Sobolev embedding `‖u‖₂ ≤ C·‖∇u‖₁` (the `P`-stack:
`eLpNorm_two_le_eLpNorm_fderiv_one`, `eLpNorm_fderiv_one_le_partials`,
`exists_contDiff_approx_W11`), and the adapted smooth cutoffs with the `1/r` gradient bound
(`exists_cutoff_ball`, `exists_cutoff_ball_uniform`).
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ENNReal NNReal Topology Real Pointwise

namespace NoWanderingDomains

/-! ## P-stack — sound endpoint Sobolev (replaces the unsound `I₁` Riesz/HLS route)

The strong `I₁ : L¹ → L²` Riesz bound is the EXCLUDED Hardy–Littlewood–Sobolev endpoint and
is mathematically FALSE: the localized density `g = 1_{ball(x,ε)}` gives
`(∫_B (I₁ g)²)^{1/2} / ‖g‖₁ ≈ √(ln(1/ε)) → ∞`. The Sobolev–Poincaré target `N1` is
nevertheless TRUE and is re-derived from the genuine endpoint Sobolev embedding
`W^{1,1}(ℝ²) ↪ L²(ℝ²)` (Mathlib `eLpNorm_le_eLpNorm_fderiv_one`) via a cutoff and `W^{1,1}`
mollification. -/

/-- **P1 (`eLpNorm_two_le_eLpNorm_fderiv_one`).** The genuine planar endpoint Sobolev
inequality `‖u‖_{L²} ≤ C·‖∇u‖_{L¹}` for a `C¹` compactly-supported `u` — the true
`W^{1,1}(ℝ²) ↪ L²(ℝ²)` embedding. A thin wrapper over Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` at `finrank ℝ ℂ = 2`, `p = 2` (the
Hölder-conjugate hypothesis `((2 : ℝ≥0)).HolderConjugate 2` is discharged by
`NNReal.holderConjugate_iff`). The SOUND replacement for the false strong `I₁ : L¹ → L²`
bound. -/
theorem eLpNorm_two_le_eLpNorm_fderiv_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : ℂ → ℂ}, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u 2 volume ≤ ENNReal.ofReal C * eLpNorm (fderiv ℝ u) 1 volume := by
  -- The witness is Mathlib's endpoint Sobolev constant at the exponent `2`.
  refine ⟨(eLpNormLESNormFDerivOneConst (volume : Measure ℂ) ((2 : NNReal) : ℝ) : ℝ),
    NNReal.coe_nonneg _, ?_⟩
  intro u hu hucs
  -- The Hölder-conjugate side condition: at `finrank ℝ ℂ = 2`, the conjugate of `2` is `2`.
  have hhc : ((2 : NNReal)).HolderConjugate (2 : NNReal) := by
    rw [NNReal.holderConjugate_iff]; exact ⟨by norm_num, by norm_num⟩
  have hfin : (((Module.finrank ℝ ℂ : ℕ) : NNReal)).HolderConjugate (2 : NNReal) := by
    rw [Complex.finrank_real_complex]; exact_mod_cast hhc
  have key := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure ℂ) hu hucs hfin
  rw [ENNReal.ofReal_coe_nnreal]
  -- Reconcile `(↑(2 : NNReal) : ℝ≥0∞)` with the literal `(2 : ℝ≥0∞)` in the goal.
  have h2 : ((2 : NNReal) : ℝ≥0∞) = (2 : ℝ≥0∞) := by norm_num
  rw [h2] at key
  convert key using 2

/-- **P2 (`eLpNorm_fderiv_one_le_partials`).** The operator norm of the Fréchet derivative is
controlled in `L¹` by its two directional components in the `{1, I}` basis:
`‖∇u‖_{L¹} ≤ ‖∂₁u‖_{L¹} + ‖∂_I u‖_{L¹}`. Elementary: pointwise
`‖fderiv ℝ u z‖ ≤ ‖(fderiv ℝ u z) 1‖ + ‖(fderiv ℝ u z) I‖` (any unit `w = a·1 + b·I` has
`|a|, |b| ≤ 1`), then the `L¹` triangle inequality. -/
theorem eLpNorm_fderiv_one_le_partials {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fderiv ℝ u) 1 volume ≤
      eLpNorm (fun z => (fderiv ℝ u z) 1) 1 volume
        + eLpNorm (fun z => (fderiv ℝ u z) Complex.I) 1 volume := by
  -- Abbreviations for the two directional partials.
  set a : ℂ → ℂ := fun z => (fderiv ℝ u z) 1 with ha
  set b : ℂ → ℂ := fun z => (fderiv ℝ u z) Complex.I with hb
  -- Pointwise operator-norm bound `‖∇u z‖ ≤ ‖a z‖ + ‖b z‖`.
  have hptw : ∀ z : ℂ, ‖fderiv ℝ u z‖ ≤ ‖a z‖ + ‖b z‖ := by
    intro z
    apply ContinuousLinearMap.opNorm_le_bound
    · positivity
    · intro w
      -- Decompose `w = w.re • 1 + w.im • I` in `ℂ`.
      have hdecomp : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      have hmap : (fderiv ℝ u z) w = w.re • a z + w.im • b z := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, map_smul]
      rw [hmap]
      calc ‖w.re • a z + w.im • b z‖
          ≤ ‖w.re • a z‖ + ‖w.im • b z‖ := norm_add_le _ _
        _ = |w.re| * ‖a z‖ + |w.im| * ‖b z‖ := by
            rw [Complex.real_smul, Complex.real_smul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖w‖ * ‖a z‖ + ‖w‖ * ‖b z‖ := by
            gcongr
            · exact abs_re_le_norm w
            · exact abs_im_le_norm w
        _ = (‖a z‖ + ‖b z‖) * ‖w‖ := by ring
  -- `eLpNorm (∇u) 1 ≤ eLpNorm (z ↦ ‖a z‖ + ‖b z‖) 1` by monotonicity, then the `L¹`
  -- triangle inequality splits the majorant into the two directional `L¹` norms.
  have hcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hma : AEStronglyMeasurable a volume :=
    (hcont.clm_apply continuous_const).aestronglyMeasurable
  have hmb : AEStronglyMeasurable b volume :=
    (hcont.clm_apply continuous_const).aestronglyMeasurable
  calc eLpNorm (fderiv ℝ u) 1 volume
      ≤ eLpNorm (fun z => ‖a z‖ + ‖b z‖) 1 volume := eLpNorm_mono_real (by fun_prop) hptw
    _ = eLpNorm ((fun z => ‖a z‖) + (fun z => ‖b z‖)) 1 volume := by rfl
    _ ≤ eLpNorm (fun z => ‖a z‖) 1 volume + eLpNorm (fun z => ‖b z‖) 1 volume :=
        eLpNorm_add_le le_rfl
    _ = eLpNorm a 1 volume + eLpNorm b 1 volume := by
        rw [eLpNorm_norm _ hma, eLpNorm_norm _ hmb]

private lemma eLpNorm_real_smul_convolution_one_le (ρ : ℂ → ℝ) (g : ℂ → ℂ)
    (hρ : MemLp ρ 1 volume) (hg : MemLp g 1 volume) :
    eLpNorm (MeasureTheory.convolution ρ g (ContinuousLinearMap.lsmul ℝ ℝ) volume) 1 volume
      ≤ eLpNorm ρ 1 volume * eLpNorm g 1 volume := by
  let ρc : ℂ → ℂ := fun z => (ρ z : ℂ)
  have hρc : MemLp ρc 1 volume := hρ.ofReal
  have hnorm : eLpNorm ρc 1 volume = eLpNorm ρ 1 volume :=
    eLpNorm_congr_norm_ae hρc.aestronglyMeasurable hρ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => Complex.norm_real (ρ z))
  have hconv : MeasureTheory.convolution ρ g (ContinuousLinearMap.lsmul ℝ ℝ) volume =
      MeasureTheory.convolution ρc g (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext z
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ρc, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply]
    exact Complex.real_smul.symm
  rw [hconv, ← hnorm]
  exact eLpNorm_convolution_one_le hρc hg

/-- **P3 (`exists_contDiff_approx_W11`).** The one genuinely new analytic node: a
compactly-supported `W^{1,2}` function `u` (given through its weak directional derivatives
`gx` (direction `1`), `gy` (direction `I`), assumed `L¹`) is approximated by a `C¹`
compactly-supported `w` simultaneously in `L²` of the function and with gradient-`L¹` norm
not exceeding `‖gx‖₁ + ‖gy‖₁` (up to `ε`). Proof by `ContDiffBump` mollification `w = η_δ ⋆ u`:
`‖w − u‖_{L²} → 0`; the directional derivatives commute with mollification
(`fderiv_convolution_normed_apply_eq`, `(fderiv w) v = η_δ ⋆ gᵥ`), so by Young
`‖η_δ ⋆ gᵥ‖₁ ≤ ‖gᵥ‖₁`, and `P2` gives `‖∇w‖₁ ≤ ‖gx‖₁ + ‖gy‖₁`. This replaces the entire
`I₁` Riesz / HLS sub-stack. -/
theorem exists_contDiff_approx_W11 {u gx gy : ℂ → ℂ}
    (hu2 : MemLp u 2 volume) (hucs : HasCompactSupport u)
    (hgx : HasWeakDirDeriv 1 gx u Set.univ) (hgy : HasWeakDirDeriv Complex.I gy u Set.univ)
    (hgx1 : MemLp gx 1 volume) (hgy1 : MemLp gy 1 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℂ → ℂ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      eLpNorm (fun z => w z - u z) 2 volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (fderiv ℝ w) 1 volume ≤
        eLpNorm gx 1 volume + eLpNorm gy 1 volume + ENNReal.ofReal ε := by
  classical
  -- Assembly: pick one mollifier of small enough radius.
  -- ====================================================================
  -- A canonical mollifier sequence with `rOut = 2/(n+2) → 0`.
  set φ₀ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩ with hφ₀
  have hφ₀rout : Filter.Tendsto (fun n => (φ₀ n).rOut) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => (φ₀ n).rOut) = fun n : ℕ => (2 : ℝ) / (n + 2) := rfl
    rw [heq]
    exact Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  -- The `L²` convergence of the mollification of `u`, extract one good index `N`.
  have hconvu := convolution_tends_to_L2 hu2 φ₀ hφ₀rout
  have hev : ∀ᶠ n in Filter.atTop,
      eLpNorm (MeasureTheory.convolution ((φ₀ n).normed volume) u
        (ContinuousLinearMap.lsmul ℝ ℝ) volume - u) 2 volume ≤ ENNReal.ofReal ε :=
    ENNReal.tendsto_nhds_zero.mp hconvu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨N, hN⟩ := hev.exists
  -- The chosen mollifier `ρ := (φ₀ N).normed volume` and `w := ρ ⋆ u`.
  set ρ : ℂ → ℝ := (φ₀ N).normed volume with hρdef
  set w : ℂ → ℂ := MeasureTheory.convolution ρ u (ContinuousLinearMap.lsmul ℝ ℝ) volume with hwdef
  have hρ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := (φ₀ N).contDiff_normed
  have hρ_cs : HasCompactSupport ρ := (φ₀ N).hasCompactSupport_normed
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_memLp : MemLp ρ 1 volume := hρ_cont.memLp_of_hasCompactSupport hρ_cs
  -- local integrability of `u`, `gx`, `gy`.
  have hu_li : MeasureTheory.LocallyIntegrable u := hu2.locallyIntegrable (by norm_num)
  have hgx_li : MeasureTheory.LocallyIntegrable gx := hgx1.locallyIntegrable le_rfl
  have hgy_li : MeasureTheory.LocallyIntegrable gy := hgy1.locallyIntegrable le_rfl
  -- (1) `w` is `C¹` and (2) compactly supported.
  have hw_contDiff : ContDiff ℝ 1 w := by
    refine HasCompactSupport.contDiff_convolution_left _ hρ_cs ?_ hu_li
    exact hρ_smooth.of_le (by exact_mod_cast le_top)
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.convolution _ hρ_cs hucs
  refine ⟨w, hw_contDiff, hw_cs, ?_, ?_⟩
  · -- (3) `L²` distance.
    have : (fun z => w z - u z) = w - u := rfl
    rw [this]; exact hN
  · -- (4) gradient `L¹` bound.
    -- `ρ`'s `L¹` mass is `1`.
    have hρ_norm1 : eLpNorm ρ 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hρ_cont.aestronglyMeasurable]
      have hint : Integrable ρ volume :=
        hρ_cont.integrable_of_hasCompactSupport hρ_cs
      have hnn : 0 ≤ᵐ[volume] ρ :=
        Filter.Eventually.of_forall (fun z => (φ₀ N).nonneg_normed z)
      calc ∫⁻ z, ‖ρ z‖ₑ ∂volume
          = ∫⁻ z, ENNReal.ofReal (ρ z) ∂volume := by
            refine lintegral_congr (fun z => ?_)
            rw [Real.eNorm_of_nonneg ((φ₀ N).nonneg_normed z)]
        _ = ENNReal.ofReal (∫ z, ρ z ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
        _ = 1 := by rw [hρdef, (φ₀ N).integral_normed]; simp
    -- Identify the two directional derivatives of `w` with mollifications.
    have hdx : (fun z => (fderiv ℝ w z) 1)
        = MeasureTheory.convolution ρ gx (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext z
      exact fderiv_convolution_eq_of_weakDirDeriv hgx hu_li hgx_li hρ_smooth hρ_cs z
    have hdy : (fun z => (fderiv ℝ w z) Complex.I)
        = MeasureTheory.convolution ρ gy (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext z
      exact fderiv_convolution_eq_of_weakDirDeriv hgy hu_li hgy_li hρ_smooth hρ_cs z
    -- Young `L¹` bounds: `‖ρ ⋆ gx‖₁ ≤ ‖gx‖₁`, `‖ρ ⋆ gy‖₁ ≤ ‖gy‖₁`.
    have hyx : eLpNorm (fun z => (fderiv ℝ w z) 1) 1 volume ≤ eLpNorm gx 1 volume := by
      rw [hdx]
      calc eLpNorm (MeasureTheory.convolution ρ gx (ContinuousLinearMap.lsmul ℝ ℝ) volume) 1 volume
          ≤ eLpNorm ρ 1 volume * eLpNorm gx 1 volume :=
            eLpNorm_real_smul_convolution_one_le ρ gx hρ_memLp hgx1
        _ = eLpNorm gx 1 volume := by rw [hρ_norm1, one_mul]
    have hyy : eLpNorm (fun z => (fderiv ℝ w z) Complex.I) 1 volume ≤ eLpNorm gy 1 volume := by
      rw [hdy]
      calc eLpNorm (MeasureTheory.convolution ρ gy (ContinuousLinearMap.lsmul ℝ ℝ) volume) 1 volume
          ≤ eLpNorm ρ 1 volume * eLpNorm gy 1 volume :=
            eLpNorm_real_smul_convolution_one_le ρ gy hρ_memLp hgy1
        _ = eLpNorm gy 1 volume := by rw [hρ_norm1, one_mul]
    -- Combine with P2 and add the `ε` slack.
    calc eLpNorm (fderiv ℝ w) 1 volume
        ≤ eLpNorm (fun z => (fderiv ℝ w z) 1) 1 volume
            + eLpNorm (fun z => (fderiv ℝ w z) Complex.I) 1 volume :=
          eLpNorm_fderiv_one_le_partials hw_contDiff
      _ ≤ eLpNorm gx 1 volume + eLpNorm gy 1 volume := add_le_add hyx hyy
      _ ≤ eLpNorm gx 1 volume + eLpNorm gy 1 volume + ENNReal.ofReal ε := le_self_add


/-! ## P-cut — an adapted smooth cutoff with the `1/r` gradient bound -/

/-- **P-cut (`exists_cutoff_ball`).** A smooth cutoff `χ` adapted to the ball `ball x r`:
`χ ≡ 1` on `ball x r`, `0 ≤ χ ≤ 1`, support inside `closedBall x (3r/2)`, and the
**scale-correct gradient bound** `‖fderiv ℝ χ z‖ ≤ C / r` for a dimensional constant `C`
(independent of `x, r`). This is the cutoff both N1 (Sobolev–Poincaré) and N3 (Caccioppoli)
test against; Mathlib's `ContDiffBump` provides the plateau/support/smoothness but exposes no
derivative bound, so the `C/r` control is obtained here by rescaling a fixed reference bump
`ψ` (whose continuous compactly-supported `fderiv` is bounded by some `C₀`) along
`z ↦ r⁻¹ • (z − x)`, the chain rule supplying the `r⁻¹` factor. -/
theorem exists_cutoff_ball (x : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, 0 ≤ χ z) ∧ (∀ z, χ z ≤ 1) ∧
      (∀ z ∈ Metric.ball x r, χ z = 1) ∧
      tsupport χ ⊆ Metric.closedBall x (3 * r / 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ C / r := by
  -- Reference bump centred at `0` with `rIn = 1`, `rOut = 3/2`.
  set ψ : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hψdef
  -- The affine rescaling `g z = r⁻¹ • (z - x)` and the cutoff `χ = ψ ∘ g`.
  set g : ℂ → ℂ := fun z => r⁻¹ • (z - x) with hgdef
  set χ : ℂ → ℝ := fun z => ψ (g z) with hχdef
  -- Norm identity for the real rescaling, valid since `r > 0`.
  have hnorm : ∀ w : ℂ, ‖r⁻¹ • w‖ = r⁻¹ * ‖w‖ := by
    intro w
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
  -- Membership translation: `g z ∈ ball 0 s ↔ z ∈ ball x (r*s)` (for `s ≥ 0`).
  have hball : ∀ (s : ℝ), 0 ≤ s →
      ∀ z, g z ∈ Metric.ball (0 : ℂ) s ↔ z ∈ Metric.ball x (r * s) := by
    intro s hs z
    simp only [hgdef, Metric.mem_ball, dist_eq_norm, sub_zero, hnorm]
    rw [inv_mul_lt_iff₀ hr]
  -- Membership translation for closed balls (used for the plateau).
  have hcball : ∀ (s : ℝ), 0 ≤ s →
      ∀ z, g z ∈ Metric.closedBall (0 : ℂ) s ↔ z ∈ Metric.closedBall x (r * s) := by
    intro s hs z
    simp only [hgdef, Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
    rw [inv_mul_le_iff₀ hr]
  -- `g` is smooth.
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  -- `χ` is smooth.
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := ψ.contDiff.comp hg_cd
  -- `g` is differentiable, with constant derivative `r⁻¹ • id`.
  have hg_diff : ∀ z, DifferentiableAt ℝ g z :=
    fun z => (hg_cd.differentiable (by simp)).differentiableAt
  have hfd_g : ∀ z, fderiv ℝ g z = r⁻¹ • (ContinuousLinearMap.id ℝ ℂ) := by
    intro z
    have h1 : HasFDerivAt (fun z : ℂ => z - x) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const x
    exact (h1.const_smul (r⁻¹)).fderiv
  refine ⟨χ, hχ_cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Compact support: `χ` is supported where `g z ∈ support ψ = ball 0 (3/2)`,
    -- a bounded preimage under `g`.
    apply HasCompactSupport.intro (K := Metric.closedBall x (3 * r / 2))
      (isCompact_closedBall _ _)
    intro z hz
    -- If `z ∉ closedBall x (3r/2)` then `g z ∉ closedBall 0 (3/2) ⊇ ball 0 (3/2)`.
    have hznot : z ∉ Metric.closedBall x (r * (3 / 2)) := by
      intro hmem
      exact hz (by simpa [mul_div_assoc, mul_comm] using hmem)
    have hgz : g z ∉ Metric.closedBall (0 : ℂ) (3 / 2) := by
      rw [hcball (3 / 2) (by norm_num)]; exact hznot
    have hgz' : g z ∉ Function.support (⇑ψ) := by
      rw [ψ.support_eq]
      intro hmem
      exact hgz (Metric.ball_subset_closedBall hmem)
    change χ z = 0
    rw [hχdef]
    exact Function.notMem_support.mp hgz'
  · -- `0 ≤ χ`.
    intro z; exact ψ.nonneg
  · -- `χ ≤ 1`.
    intro z; exact ψ.le_one
  · -- Plateau: on `ball x r`, `g z ∈ closedBall 0 1 = closedBall 0 rIn`, so `ψ (g z) = 1`.
    intro z hz
    have hzc : z ∈ Metric.closedBall x (r * 1) := by
      rw [mul_one]; exact Metric.ball_subset_closedBall hz
    have hgz : g z ∈ Metric.closedBall (0 : ℂ) 1 := (hcball 1 (by norm_num) z).mpr hzc
    simpa [hχdef] using ψ.one_of_mem_closedBall (by simpa [hψdef] using hgz)
  · -- Support is inside `closedBall x (3r/2)`: `support χ ⊆ ball x (3r/2)`, and `tsupport`
    -- is its closure, hence inside the closed ball.
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    -- `z ∈ support χ` means `ψ (g z) ≠ 0`, i.e. `g z ∈ support ψ = ball 0 (3/2)`.
    have hχz : χ z ≠ 0 := Function.mem_support.mp hz
    have hgz : g z ∈ Function.support (⇑ψ) := Function.mem_support.mpr hχz
    rw [ψ.support_eq, hball (3 / 2) (by norm_num) z] at hgz
    refine Metric.ball_subset_closedBall ?_
    simpa [mul_div_assoc, mul_comm] using hgz
  · -- Gradient bound `‖fderiv χ z‖ ≤ C₀ / r`.
    -- `fderiv ψ` is continuous (smoothness ≥ 1) with compact support, hence bounded by `C₀`.
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑ψ) := ψ.contDiff
    have hfd_cont : Continuous (fderiv ℝ (⇑ψ)) := hψ_cd.continuous_fderiv (by simp)
    have hfd_cs : HasCompactSupport (fderiv ℝ (⇑ψ)) :=
      HasCompactSupport.fderiv ℝ ψ.hasCompactSupport
    obtain ⟨C₀, hC₀⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
    refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
    intro z
    -- Chain rule and operator-norm submultiplicativity supply the `r⁻¹` factor.
    have hψ_diff : DifferentiableAt ℝ (⇑ψ) (g z) :=
      (hψ_cd.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ χ z = (fderiv ℝ (⇑ψ) (g z)).comp (fderiv ℝ g z) := by
      have hχeq : χ = (⇑ψ) ∘ g := rfl
      rw [hχeq, fderiv_comp z hψ_diff (hg_diff z)]
    rw [hcomp, hfd_g z]
    calc ‖(fderiv ℝ (⇑ψ) (g z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
        ≤ ‖fderiv ℝ (⇑ψ) (g z)‖ * ‖r⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ (⇑ψ) (g z)‖ * r⁻¹ := by
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)]
      _ ≤ max C₀ 0 * r⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (inv_pos.mpr hr))
          exact le_trans (hC₀ (g z)) (le_max_left _ _)
      _ = max C₀ 0 / r := by rw [div_eq_mul_inv]

/-- **P-cut, uniform-constant form (`exists_cutoff_ball_uniform`).** The gradient bound
constant of `exists_cutoff_ball` is in fact **independent of the ball** `(x, r)`: it is the
bound on the Fréchet derivative of a single fixed reference bump. This uniform form hoists
that constant `Cχ` *outside* the `∀ x r` quantifier, which is what the Sobolev–Poincaré node
N1 needs in order to choose its ball-independent constant. -/
theorem exists_cutoff_ball_uniform :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ (x : ℂ) (r : ℝ), 0 < r →
      ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        (∀ z, 0 ≤ χ z) ∧ (∀ z, χ z ≤ 1) ∧
        (∀ z ∈ Metric.ball x r, χ z = 1) ∧
        tsupport χ ⊆ Metric.closedBall x (3 * r / 2) ∧
        ∀ z, ‖fderiv ℝ χ z‖ ≤ Cχ / r := by
  -- Reference bump centred at `0` with `rIn = 1`, `rOut = 3/2`, fixed once.
  set ψ : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hψdef
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑ψ) := ψ.contDiff
  have hfd_cont : Continuous (fderiv ℝ (⇑ψ)) := hψ_cd.continuous_fderiv (by simp)
  have hfd_cs : HasCompactSupport (fderiv ℝ (⇑ψ)) :=
    HasCompactSupport.fderiv ℝ ψ.hasCompactSupport
  obtain ⟨C₀, hC₀⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro x r hr
  -- The affine rescaling `g z = r⁻¹ • (z - x)` and the cutoff `χ = ψ ∘ g`.
  set g : ℂ → ℂ := fun z => r⁻¹ • (z - x) with hgdef
  set χ : ℂ → ℝ := fun z => ψ (g z) with hχdef
  have hnorm : ∀ w : ℂ, ‖r⁻¹ • w‖ = r⁻¹ * ‖w‖ := by
    intro w
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
  have hball : ∀ (s : ℝ), 0 ≤ s →
      ∀ z, g z ∈ Metric.ball (0 : ℂ) s ↔ z ∈ Metric.ball x (r * s) := by
    intro s hs z
    simp only [hgdef, Metric.mem_ball, dist_eq_norm, sub_zero, hnorm]
    rw [inv_mul_lt_iff₀ hr]
  have hcball : ∀ (s : ℝ), 0 ≤ s →
      ∀ z, g z ∈ Metric.closedBall (0 : ℂ) s ↔ z ∈ Metric.closedBall x (r * s) := by
    intro s hs z
    simp only [hgdef, Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
    rw [inv_mul_le_iff₀ hr]
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := ψ.contDiff.comp hg_cd
  have hg_diff : ∀ z, DifferentiableAt ℝ g z :=
    fun z => (hg_cd.differentiable (by simp)).differentiableAt
  have hfd_g : ∀ z, fderiv ℝ g z = r⁻¹ • (ContinuousLinearMap.id ℝ ℂ) := by
    intro z
    have h1 : HasFDerivAt (fun z : ℂ => z - x) (ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).sub_const x
    exact (h1.const_smul (r⁻¹)).fderiv
  refine ⟨χ, hχ_cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro (K := Metric.closedBall x (3 * r / 2))
      (isCompact_closedBall _ _)
    intro z hz
    have hznot : z ∉ Metric.closedBall x (r * (3 / 2)) := by
      intro hmem
      exact hz (by simpa [mul_div_assoc, mul_comm] using hmem)
    have hgz : g z ∉ Metric.closedBall (0 : ℂ) (3 / 2) := by
      rw [hcball (3 / 2) (by norm_num)]; exact hznot
    have hgz' : g z ∉ Function.support (⇑ψ) := by
      rw [ψ.support_eq]
      intro hmem
      exact hgz (Metric.ball_subset_closedBall hmem)
    change χ z = 0
    rw [hχdef]
    exact Function.notMem_support.mp hgz'
  · intro z; exact ψ.nonneg
  · intro z; exact ψ.le_one
  · intro z hz
    have hzc : z ∈ Metric.closedBall x (r * 1) := by
      rw [mul_one]; exact Metric.ball_subset_closedBall hz
    have hgz : g z ∈ Metric.closedBall (0 : ℂ) 1 := (hcball 1 (by norm_num) z).mpr hzc
    simpa [hχdef] using ψ.one_of_mem_closedBall (by simpa [hψdef] using hgz)
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hχz : χ z ≠ 0 := Function.mem_support.mp hz
    have hgz : g z ∈ Function.support (⇑ψ) := Function.mem_support.mpr hχz
    rw [ψ.support_eq, hball (3 / 2) (by norm_num) z] at hgz
    refine Metric.ball_subset_closedBall ?_
    simpa [mul_div_assoc, mul_comm] using hgz
  · intro z
    have hψ_diff : DifferentiableAt ℝ (⇑ψ) (g z) :=
      (hψ_cd.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ χ z = (fderiv ℝ (⇑ψ) (g z)).comp (fderiv ℝ g z) := by
      have hχeq : χ = (⇑ψ) ∘ g := rfl
      rw [hχeq, fderiv_comp z hψ_diff (hg_diff z)]
    rw [hcomp, hfd_g z]
    calc ‖(fderiv ℝ (⇑ψ) (g z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
        ≤ ‖fderiv ℝ (⇑ψ) (g z)‖ * ‖r⁻¹ • (ContinuousLinearMap.id ℝ ℂ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ (⇑ψ) (g z)‖ * r⁻¹ := by
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)]
      _ ≤ max C₀ 0 * r⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (inv_pos.mpr hr))
          exact le_trans (hC₀ (g z)) (le_max_left _ _)
      _ = max C₀ 0 / r := by rw [div_eq_mul_inv]


end NoWanderingDomains
