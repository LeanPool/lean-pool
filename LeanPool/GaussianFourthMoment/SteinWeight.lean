/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/SteinWeight.lean
-/

public import LeanPool.GaussianFourthMoment.IsonormalChainRule
public import LeanPool.GaussianFourthMoment.SteinIndicator
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import LeanPool.GaussianFourthMoment.NourdinPeccati
import LeanPool.GaussianFourthMoment.SteinRegularity
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The Stein weight of an isonormal Gaussian process and normal approximation

For an isonormal Gaussian process over a complete real inner product space `H`, this file constructs
the operator `-D L⁻¹` from the Poincaré inequality and Hilbert space duality, where `D` is the
Malliavin derivative and `L` the Ornstein–Uhlenbeck operator. It defines the Stein weight
`⟪DF, -D L⁻¹ F⟫` and bounds the distance between the law of `F` and the standard Gaussian law by the
distance between the weight and `1`.

## Main declarations

* `ProbabilityTheory.isonormalCenteredDerivRange`, `ProbabilityTheory.isonormalInvDerivCLM`,
  `ProbabilityTheory.isonormalNegDerivPseudoInvOU`: the closed range of the derivative on centered
  elements, the inverse of the derivative on it, and the operator `-D L⁻¹`.
* `ProbabilityTheory.norm_isonormalNegDerivPseudoInvOU_sq_le_variance`,
  `ProbabilityTheory.inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov`,
  `ProbabilityTheory.isonormalNegDerivPseudoInvOU_of_mem_isonormalWienerChaos`: a norm bound, the
  covariance formula, and the value `q⁻¹ • DF` on the chaos of order `q ≠ 0`.
* `ProbabilityTheory.isonormalSteinWeight`, `ProbabilityTheory.integrable_isonormalSteinWeight`,
  `ProbabilityTheory.integral_isonormalSteinWeight_eq_variance`: the Stein weight, its integrability
  and its mean.
* `ProbabilityTheory.integral_mul_comp_eq_integral_deriv_comp_mul_isonormalSteinWeight`: the
  integral of `F * ψ(F)` is the integral of `deriv ψ (F)` times the weight.
* `ProbabilityTheory.isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos`,
  `ProbabilityTheory.memLp_isonormalSteinWeight_two_of_mem_isonormalWienerChaos`: the weight on a
  fixed chaos.
* `ProbabilityTheory.abs_integral_comp_sub_gaussianReal_le_isonormal`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le_sqrt`: bounds for Lipschitz test functions
  and for the `1`-Wasserstein distance.
* `ProbabilityTheory.measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_isonormal`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_sqrt_isonormal`: an identity and bounds for the
  difference of the distribution functions.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Pseudo-Inverse Ornstein–Uhlenbeck Derivative and Malliavin–Stein Weight -/

section PseudoInvOUAndSteinWeight

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω]

private lemma integral_Lp_eq_inner {P : Measure Ω} [IsFiniteMeasure P] (G : Lp ℝ 2 P) :
    ∫ ω, G ω ∂P = inner ℝ (Lp.const 2 P (1 : ℝ)) G := by
  rw [L2.inner_def]
  refine integral_congr_ae ((Lp.coeFn_const 2 P (1 : ℝ)).mono fun ω hω ↦ ?_)
  change G ω = inner ℝ ((Lp.const 2 P (1 : ℝ)) ω) (G ω)
  rw [RCLike.inner_apply, conj_trivial, hω, Function.const_apply, mul_one]

private lemma integrable_Lp {P : Measure Ω} [IsFiniteMeasure P] (G : Lp ℝ 2 P) :
    Integrable G P :=
  (Lp.memLp G).integrable one_le_two

private lemma integral_Lp_add_eq_zero {P : Measure Ω} [IsFiniteMeasure P] {G₁ G₂ : Lp ℝ 2 P}
    (h₁ : ∫ ω, G₁ ω ∂P = 0) (h₂ : ∫ ω, G₂ ω ∂P = 0) :
    ∫ ω, (G₁ + G₂) ω ∂P = 0 := by
  have hadd : (fun ω ↦ (G₁ + G₂) ω) =ᵐ[P] fun ω ↦ G₁ ω + G₂ ω := Lp.coeFn_add G₁ G₂
  rw [integral_congr_ae hadd, integral_add (integrable_Lp G₁) (integrable_Lp G₂),
    h₁, h₂, add_zero]

private lemma integral_Lp_smul_eq_zero {P : Measure Ω} (c : ℝ) {G : Lp ℝ 2 P}
    (h : ∫ ω, G ω ∂P = 0) :
    ∫ ω, (c • G) ω ∂P = 0 := by
  have hsm : (fun ω ↦ (c • G) ω) =ᵐ[P] fun ω ↦ c * G ω := by
    filter_upwards [Lp.coeFn_smul c G] with ω hω
    exact hω
  rw [integral_congr_ae hsm, integral_const_mul, h, mul_zero]

private lemma integral_Lp_sub_mean {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp ℝ 2 P) :
    ∫ ω, (G - Lp.const 2 P (∫ ω', G ω' ∂P)) ω ∂P = 0 := by
  have hsub : (fun a ↦ (G - Lp.const 2 P (∫ ω', G ω' ∂P)) a) =ᵐ[P]
      fun a ↦ G a - (Lp.const 2 P (∫ ω', G ω' ∂P)) a :=
    Lp.coeFn_sub G (Lp.const 2 P (∫ ω', G ω' ∂P))
  have hc : (fun a ↦ (Lp.const 2 P (∫ ω', G ω' ∂P)) a) =ᵐ[P]
      fun _ ↦ ∫ ω', G ω' ∂P := Lp.coeFn_const 2 P (∫ ω', G ω' ∂P)
  rw [integral_congr_ae hsub, integral_sub (integrable_Lp G) (integrable_Lp _),
    integral_congr_ae hc, integral_const, probReal_univ, one_smul, sub_self]

private lemma norm_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Measure Ω} (G : Lp E 2 P) :
    ‖G‖ ^ 2 = ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (G ω))

private lemma norm_sq_eq_variance_of_integral_eq_zero {P : Measure Ω}
    {G : Lp ℝ 2 P} (hG0 : ∫ ω, G ω ∂P = 0) : ‖G‖ ^ 2 = Var[G; P] := by
  rw [variance_eq_integral (Lp.aestronglyMeasurable G).aemeasurable, hG0,
    norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])

omit [CompleteSpace H] in
private lemma eq_of_isonormalDeriv_eq_of_integral_eq_zero {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {G₁ G₂ : Lp ℝ 2 P}
    (h₁ : InIsonormalSobolev W P G₁) (h₂ : InIsonormalSobolev W P G₂)
    (hm₁ : ∫ ω, G₁ ω ∂P = 0) (hm₂ : ∫ ω, G₂ ω ∂P = 0)
    (hD : isonormalDeriv W P G₁ = isonormalDeriv W P G₂) : G₁ = G₂ := by
  have := hW.isProbabilityMeasure
  have hsub : (fun a ↦ (G₁ - G₂) a) =ᵐ[P] fun a ↦ G₁ a - G₂ a := Lp.coeFn_sub G₁ G₂
  have hm : ∫ ω, (G₁ - G₂) ω ∂P = 0 := by
    rw [integral_congr_ae hsub,
      integral_sub (integrable_Lp G₁) (integrable_Lp G₂), hm₁, hm₂, sub_self]
  have hpoinc := (h₁.hasIsonormalDeriv.sub h₂.hasIsonormalDeriv).variance_le_norm_sq hW
  rw [hD, sub_self, norm_zero, sq, mul_zero,
    ← norm_sq_eq_variance_of_integral_eq_zero hm] at hpoinc
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hpoinc (sq_nonneg _))))

/-- The closed range submodule of `isonormalDeriv W P` restricted to centered observables in
`InIsonormalSobolev W P`. -/
def isonormalCenteredDerivRange {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) : Submodule ℝ (Lp H 2 P) where
  carrier := { U : Lp H 2 P |
    ∃ G : Lp ℝ 2 P, InIsonormalSobolev W P G ∧ (∫ ω, G ω ∂P = 0) ∧ isonormalDeriv W P G = U }
  zero_mem' := ⟨0, HasIsonormalDeriv.zero.inIsonormalSobolev,
    by rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]; simp, isonormalDeriv_zero hW⟩
  add_mem' := by
    rintro U₁ U₂ ⟨G₁, h₁, hm₁, rfl⟩ ⟨G₂, h₂, hm₂, rfl⟩
    have := hW.isProbabilityMeasure
    exact ⟨G₁ + G₂, (h₁.hasIsonormalDeriv.add h₂.hasIsonormalDeriv).inIsonormalSobolev,
      integral_Lp_add_eq_zero hm₁ hm₂, isonormalDeriv_add hW h₁ h₂⟩
  smul_mem' := by
    rintro c U ⟨G, h, hm, rfl⟩
    have := hW.isProbabilityMeasure
    exact ⟨c • G, (h.hasIsonormalDeriv.smul c).inIsonormalSobolev,
      integral_Lp_smul_eq_zero c hm, isonormalDeriv_smul hW c G⟩

omit [CompleteSpace H] in
/-- Membership characterization for `ProbabilityTheory.isonormalCenteredDerivRange`. -/
@[simp, grind =]
theorem mem_isonormalCenteredDerivRange_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {U : Lp H 2 P} :
    U ∈ isonormalCenteredDerivRange hW ↔
      ∃ G : Lp ℝ 2 P, InIsonormalSobolev W P G ∧ (∫ ω, G ω ∂P = 0) ∧ isonormalDeriv W P G = U :=
  Iff.rfl

omit [CompleteSpace H] in
/-- `isonormalCenteredDerivRange hW` is a closed subspace of `Lp H 2 P`. -/
theorem isClosed_isonormalCenteredDerivRange {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) :
    IsClosed (isonormalCenteredDerivRange hW : Set (Lp H 2 P)) := by
  have := hW.isProbabilityMeasure
  refine IsSeqClosed.isClosed fun Un U hUn htU ↦ ?_
  choose Gn hGn hmGn hDGn using hUn
  have hcauchy_G : CauchySeq Gn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htU.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_sub : ∫ ω, (Gn m - Gn n) ω ∂P = 0 := by
      rw [integral_Lp_eq_inner, inner_sub_right, ← integral_Lp_eq_inner, ← integral_Lp_eq_inner,
        hmGn m, hmGn n, sub_self]
    have hsq : ‖Gn m - Gn n‖ ^ 2 ≤ ‖Un m - Un n‖ ^ 2 := by
      rw [norm_sq_eq_variance_of_integral_eq_zero hm_sub, ← hDGn m, ← hDGn n,
        ← isonormalDeriv_sub hW (hGn m) (hGn n)]
      exact InIsonormalSobolev.variance_le_norm_isonormalDeriv_sq hW
        ((hGn m).hasIsonormalDeriv.sub (hGn n).hasIsonormalDeriv).inIsonormalSobolev
    have hle : ‖Gn m - Gn n‖ ≤ ‖Un m - Un n‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    rw [dist_eq_norm]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨G, htG⟩ := cauchySeq_tendsto_of_complete hcauchy_G
  have hmG : ∫ ω, G ω ∂P = 0 := by
    have ht_m : Tendsto (fun n ↦ ∫ ω, Gn n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
      simp_rw [integral_Lp_eq_inner]
      exact ((innerSL ℝ (Lp.const 2 P (1 : ℝ))).continuous.tendsto G).comp htG
    exact tendsto_nhds_unique ht_m ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hmGn n).symm)
  have hGU : HasIsonormalDeriv W P G U :=
    HasIsonormalDeriv.of_tendsto
      (fun n ↦ by rw [← hDGn n]; exact (hGn n).hasIsonormalDeriv) htG htU
  exact ⟨G, hGU.inIsonormalSobolev, hmG, hGU.isonormalDeriv_eq hW⟩

/-- `isonormalCenteredDerivRange hW` is complete as a closed subspace of `Lp H 2 P`. -/
instance instCompleteSpaceIsonormalCenteredDerivRange {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) : CompleteSpace (isonormalCenteredDerivRange hW) :=
  (isClosed_isonormalCenteredDerivRange hW).completeSpace_coe

private noncomputable def isonormalInvDerivFun {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (u : isonormalCenteredDerivRange hW) : Lp ℝ 2 P :=
  ((mem_isonormalCenteredDerivRange_iff hW).mp u.property).choose

omit [CompleteSpace H] in
private lemma isonormalInvDerivFun_spec {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (u : isonormalCenteredDerivRange hW) :
    InIsonormalSobolev W P (isonormalInvDerivFun hW u) ∧
      (∫ ω, isonormalInvDerivFun hW u ω ∂P = 0) ∧
      isonormalDeriv W P (isonormalInvDerivFun hW u) = (u : Lp H 2 P) :=
  ((mem_isonormalCenteredDerivRange_iff hW).mp u.property).choose_spec

/-- Bounded inverse Malliavin gradient `D₀⁻¹ : isonormalCenteredDerivRange hW →L[ℝ] Lp ℝ 2 P` of
operator norm at most `1` guaranteed by the Gaussian Poincaré inequality. -/
def isonormalInvDerivCLM {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) : isonormalCenteredDerivRange hW →L[ℝ] Lp ℝ 2 P :=
  LinearMap.mkContinuous
    { toFun := isonormalInvDerivFun hW
      map_add' := fun u v ↦ by
        have := hW.isProbabilityMeasure
        obtain ⟨hGu, hmu, hDu⟩ := isonormalInvDerivFun_spec hW u
        obtain ⟨hGv, hmv, hDv⟩ := isonormalInvDerivFun_spec hW v
        obtain ⟨hGuv, hmuv, hDuv⟩ := isonormalInvDerivFun_spec hW (u + v)
        refine eq_of_isonormalDeriv_eq_of_integral_eq_zero hW hGuv
          (hGu.hasIsonormalDeriv.add hGv.hasIsonormalDeriv).inIsonormalSobolev hmuv
          (integral_Lp_add_eq_zero hmu hmv) ?_
        rw [isonormalDeriv_add hW hGu hGv, hDu, hDv, hDuv]; rfl
      map_smul' := fun c u ↦ by
        have := hW.isProbabilityMeasure
        obtain ⟨hGu, hmu, hDu⟩ := isonormalInvDerivFun_spec hW u
        obtain ⟨hGcu, hmcu, hDcu⟩ := isonormalInvDerivFun_spec hW (c • u)
        refine eq_of_isonormalDeriv_eq_of_integral_eq_zero hW hGcu
          (hGu.hasIsonormalDeriv.smul c).inIsonormalSobolev hmcu
          (integral_Lp_smul_eq_zero c hmu) ?_
        rw [isonormalDeriv_smul hW, hDu, hDcu]; rfl }
    1
    (fun u ↦ by
      have := hW.isProbabilityMeasure
      obtain ⟨hGu, hmu, hDu⟩ := isonormalInvDerivFun_spec hW u
      have hsq : ‖isonormalInvDerivFun hW u‖ ^ 2 ≤ ‖(u : Lp H 2 P)‖ ^ 2 := by
        rw [norm_sq_eq_variance_of_integral_eq_zero hmu, ← hDu]
        exact hGu.variance_le_norm_isonormalDeriv_sq hW
      rw [one_mul]
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq)

/-- Hilbert-space **negative Malliavin derivative of the pseudo-inverse Ornstein–Uhlenbeck
operator** `-D L⁻¹ : Lp ℝ 2 P →L[ℝ] Lp H 2 P`, constructed via Hilbert-space duality on
`isonormalCenteredDerivRange hW`. -/
def isonormalNegDerivPseudoInvOU {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) : Lp ℝ 2 P →L[ℝ] Lp H 2 P :=
  (isonormalCenteredDerivRange hW).subtypeL.comp
    (ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW))

/-- Definitional expansion of `ProbabilityTheory.isonormalNegDerivPseudoInvOU`. -/
theorem isonormalNegDerivPseudoInvOU_def {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) :
    isonormalNegDerivPseudoInvOU hW =
      (isonormalCenteredDerivRange hW).subtypeL.comp
        (ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW)) := by
  rfl

omit [CompleteSpace H] in
private lemma isonormalInvDerivCLM_mk {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {G : Lp ℝ 2 P} (hG : InIsonormalSobolev W P G)
    (hmG : ∫ ω, G ω ∂P = 0) :
    isonormalInvDerivCLM hW ⟨isonormalDeriv W P G, ⟨G, hG, hmG, rfl⟩⟩ = G := by
  let u : isonormalCenteredDerivRange hW := ⟨isonormalDeriv W P G, ⟨G, hG, hmG, rfl⟩⟩
  obtain ⟨hGu, hmu, hDu⟩ := isonormalInvDerivFun_spec hW u
  exact eq_of_isonormalDeriv_eq_of_integral_eq_zero hW hGu hG hmu hmG hDu

/-- `isonormalNegDerivPseudoInvOU hW` vanishes on constant functions in `Lp ℝ 2 P`. -/
@[simp]
theorem isonormalNegDerivPseudoInvOU_const {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) [IsFiniteMeasure P] (c : ℝ) :
    isonormalNegDerivPseudoInvOU hW (Lp.const 2 P c) = 0 := by
  have := hW.isProbabilityMeasure
  rw [isonormalNegDerivPseudoInvOU_def, ContinuousLinearMap.comp_apply]
  suffices h0 : ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) (Lp.const 2 P c) = 0 by
    rw [h0, map_zero]
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, L2.inner_def]
  obtain ⟨_, hmu, _⟩ := isonormalInvDerivFun_spec hW u
  have hcongr : (fun ω ↦ inner ℝ ((isonormalInvDerivCLM hW u) ω) ((Lp.const 2 P c) ω)) =ᵐ[P]
      fun ω ↦ c * isonormalInvDerivFun hW u ω := by
    filter_upwards [Lp.coeFn_const 2 P c] with ω hc
    change inner ℝ (isonormalInvDerivFun hW u ω) ((Lp.const 2 P c) ω) = _
    rw [RCLike.inner_apply, conj_trivial, hc, Function.const_apply]
  rw [integral_congr_ae hcongr, integral_const_mul, hmu, mul_zero]

/-- Energy bound `‖-D L⁻¹ F‖² ≤ Var[F; P]` on general Hilbert spaces. -/
theorem norm_isonormalNegDerivPseudoInvOU_sq_le_variance {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    ‖isonormalNegDerivPseudoInvOU hW F‖ ^ 2 ≤ Var[F; P] := by
  have := hW.isProbabilityMeasure
  let F₀ : Lp ℝ 2 P := F - Lp.const 2 P (∫ ω, F ω ∂P)
  have hF_eq : isonormalNegDerivPseudoInvOU hW F = isonormalNegDerivPseudoInvOU hW F₀ := by
    dsimp only [F₀]; rw [map_sub, isonormalNegDerivPseudoInvOU_const, sub_zero]
  have hmF₀ : ∫ ω, F₀ ω ∂P = 0 := integral_Lp_sub_mean F
  have hvar : ‖F₀‖ ^ 2 = Var[F; P] := by
    rw [norm_sq_eq_variance_of_integral_eq_zero hmF₀,
      variance_eq_integral (Lp.aestronglyMeasurable F₀).aemeasurable,
      variance_eq_integral (Lp.aestronglyMeasurable F).aemeasurable, hmF₀]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F (Lp.const 2 P (∫ ω, F ω ∂P)),
      Lp.coeFn_const 2 P (∫ ω, F ω ∂P)] with ω hsub hc
    change (F₀ ω - 0) ^ 2 = _
    rw [hsub, Pi.sub_apply, hc, Function.const_apply, sub_zero]
  have hop : ‖isonormalInvDerivCLM hW‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hnorm_le : ‖isonormalNegDerivPseudoInvOU hW F₀‖ ≤ ‖F₀‖ := by
    rw [isonormalNegDerivPseudoInvOU_def, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    have hcoe : ‖((ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) F₀ :
        isonormalCenteredDerivRange hW) : Lp H 2 P)‖ =
        ‖ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) F₀‖ := rfl
    rw [hcoe]
    calc ‖ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) F₀‖
        ≤ ‖ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW)‖ * ‖F₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖isonormalInvDerivCLM hW‖ * ‖F₀‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖F₀‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ = ‖F₀‖ := one_mul _
  rw [hF_eq, ← hvar]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- **Fundamental Malliavin–Ornstein–Uhlenbeck covariance identity**: for any
`G ∈ InIsonormalSobolev W P` and any `F ∈ Lp ℝ 2 P`,
`∫ ω, ⟪isonormalDeriv W P G ω, isonormalNegDerivPseudoInvOU hW F ω⟫ ∂P =`
`∫ ω, (G ω - ∫ ω', G ω' ∂P) * F ω ∂P`. -/
theorem inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {G : Lp ℝ 2 P} (hG : InIsonormalSobolev W P G) (F : Lp ℝ 2 P) :
    ∫ ω, inner ℝ (isonormalDeriv W P G ω) (isonormalNegDerivPseudoInvOU hW F ω) ∂P =
      ∫ ω, (G ω - ∫ ω', G ω' ∂P) * F ω ∂P := by
  have := hW.isProbabilityMeasure
  let G₀ : Lp ℝ 2 P := G - Lp.const 2 P (∫ ω, G ω ∂P)
  have hG₀ : InIsonormalSobolev W P G₀ :=
    (hG.hasIsonormalDeriv.sub (HasIsonormalDeriv.const _)).inIsonormalSobolev
  have hmG₀ : ∫ ω, G₀ ω ∂P = 0 := integral_Lp_sub_mean G
  have hDG₀ : isonormalDeriv W P G₀ = isonormalDeriv W P G := by
    rw [isonormalDeriv_sub hW hG (HasIsonormalDeriv.const _).inIsonormalSobolev,
      isonormalDeriv_const hW, sub_zero]
  let u : isonormalCenteredDerivRange hW := ⟨isonormalDeriv W P G₀, ⟨G₀, hG₀, hmG₀, rfl⟩⟩
  have hlhs : ∫ ω, inner ℝ (isonormalDeriv W P G ω) (isonormalNegDerivPseudoInvOU hW F ω) ∂P =
      inner ℝ u (ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) F) := by
    rw [← L2.inner_def, ← hDG₀, isonormalNegDerivPseudoInvOU_def, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]; rfl
  rw [hlhs, ContinuousLinearMap.adjoint_inner_right, isonormalInvDerivCLM_mk hW hG₀ hmG₀,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub G (Lp.const 2 P (∫ ω, G ω ∂P)),
    Lp.coeFn_const 2 P (∫ ω, G ω ∂P)] with ω hsub hc
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hc, Function.const_apply, mul_comm]

/-- Centered form of `inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov`: when
`∫ ω, F ω ∂P = 0`, `∫ ω, ⟪DG ω, (-D L⁻¹ F) ω⟫ ∂P = ∫ ω, G ω * F ω ∂P`. -/
theorem inner_isonormalDeriv_isonormalNegDerivPseudoInvOU
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {G F : Lp ℝ 2 P} (hG : InIsonormalSobolev W P G) (hmean : ∫ ω, F ω ∂P = 0) :
    ∫ ω, inner ℝ (isonormalDeriv W P G ω) (isonormalNegDerivPseudoInvOU hW F ω) ∂P =
      ∫ ω, G ω * F ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov hW hG F]
  have heq : (fun ω ↦ (G ω - ∫ ω', G ω' ∂P) * F ω) =
      fun ω ↦ G ω * F ω - (∫ ω', G ω' ∂P) * F ω := funext fun _ ↦ sub_mul _ _ _
  have hint1 : Integrable (fun ω ↦ G ω * F ω) P := (Lp.memLp G).integrable_mul (Lp.memLp F)
  have hint2 : Integrable (fun ω ↦ (∫ ω', G ω' ∂P) * F ω) P := (integrable_Lp F).const_mul _
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun heq ω), integral_sub hint1 hint2,
    integral_const_mul, hmean, mul_zero, sub_zero]

/-- On a fixed positive-order Wiener chaos (`q ≠ 0`), `-D L⁻¹ F = q⁻¹ • D F`. -/
theorem isonormalNegDerivPseudoInvOU_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q) :
    isonormalNegDerivPseudoInvOU hW F = (q : ℝ)⁻¹ • isonormalDeriv W P F := by
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  have hF_sob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF
  have hmF := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq_pos hF
  have hmem_rhs : (q : ℝ)⁻¹ • isonormalDeriv W P F ∈ isonormalCenteredDerivRange hW :=
    (isonormalCenteredDerivRange hW).smul_mem (q : ℝ)⁻¹ ⟨F, hF_sob, hmF, rfl⟩
  let u_lhs : isonormalCenteredDerivRange hW :=
    ContinuousLinearMap.adjoint (isonormalInvDerivCLM hW) F
  let u_rhs : isonormalCenteredDerivRange hW := ⟨(q : ℝ)⁻¹ • isonormalDeriv W P F, hmem_rhs⟩
  suffices hu : u_lhs = u_rhs from congrArg Subtype.val hu
  refine ext_inner_left ℝ fun v ↦ ?_
  obtain ⟨G, hG, hmG, hDG⟩ := v.property
  have h1 : inner ℝ v u_lhs = inner ℝ (v : Lp H 2 P) (isonormalNegDerivPseudoInvOU hW F) := rfl
  have h2 : inner ℝ v u_rhs = inner ℝ (v : Lp H 2 P) ((q : ℝ)⁻¹ • isonormalDeriv W P F) := rfl
  rw [h1, L2.inner_def, ← hDG, inner_isonormalDeriv_isonormalNegDerivPseudoInvOU hW hG hmF,
    h2, ← hDG, inner_smul_right,
    hW.inner_isonormalDeriv_of_mem_isonormalWienerChaos hF hG.hasIsonormalDeriv,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq), one_mul, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    change G ω * F ω = inner ℝ (G ω) (F ω)
    rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- The Hilbert-space **Malliavin–Stein weight**
`isonormalSteinWeight hW F ω = ⟪isonormalDeriv W P F ω, isonormalNegDerivPseudoInvOU hW F ω⟫_H`. -/
def isonormalSteinWeight {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) (ω : Ω) : ℝ :=
  inner ℝ (isonormalDeriv W P F ω) (isonormalNegDerivPseudoInvOU hW F ω)

/-- Definitional expansion of `ProbabilityTheory.isonormalSteinWeight`. -/
theorem isonormalSteinWeight_def {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    isonormalSteinWeight hW F =
      fun ω ↦ inner ℝ (isonormalDeriv W P F ω) (isonormalNegDerivPseudoInvOU hW F ω) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.isonormalSteinWeight`. -/
@[simp, grind =]
theorem isonormalSteinWeight_apply {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) (ω : Ω) :
    isonormalSteinWeight hW F ω =
      inner ℝ (isonormalDeriv W P F ω) (isonormalNegDerivPseudoInvOU hW F ω) := by
  rfl

/-- `isonormalSteinWeight hW F` is always integrable under `P`. -/
theorem integrable_isonormalSteinWeight {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (F : Lp ℝ 2 P) :
    Integrable (isonormalSteinWeight hW F) P :=
  L2.integrable_inner (isonormalDeriv W P F) (isonormalNegDerivPseudoInvOU hW F)

/-- Expectation identity `∫ ω, isonormalSteinWeight hW F ω ∂P = Var[F; P]` for any
`F ∈ InIsonormalSobolev W P`. -/
theorem integral_isonormalSteinWeight_eq_variance {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) :
    ∫ ω, isonormalSteinWeight hW F ω ∂P = Var[F; P] := by
  have := hW.isProbabilityMeasure
  rw [isonormalSteinWeight_def, inner_isonormalDeriv_isonormalNegDerivPseudoInvOU_cov hW hF F,
    variance_eq_integral (Lp.aestronglyMeasurable F).aemeasurable]
  have hzero : ∫ ω, (F ω - ∫ ω', F ω' ∂P) * (∫ ω', F ω' ∂P) ∂P = 0 := by
    rw [integral_mul_const, integral_sub (integrable_Lp F) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  have h1 : Integrable (fun ω ↦ (F ω - ∫ ω', F ω' ∂P) * F ω) P :=
    ((Lp.memLp F).sub (memLp_const _)).integrable_mul (Lp.memLp F)
  have h2 : Integrable (fun ω ↦ (F ω - ∫ ω', F ω' ∂P) * ∫ ω', F ω' ∂P) P :=
    ((integrable_Lp F).sub (integrable_const _)).mul_const _
  rw [← sub_zero (∫ ω, (F ω - ∫ ω', F ω' ∂P) * F ω ∂P), ← hzero, ← integral_sub h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- **Malliavin–Stein `C¹_b` covariance identity** on general Hilbert spaces: for centered
`F ∈ InIsonormalSobolev W P` and `ψ ∈ C¹_b(ℝ)`,
`∫ ω, F ω * ψ (F ω) ∂P = ∫ ω, deriv ψ (F ω) * isonormalSteinWeight hW F ω ∂P`. -/
theorem integral_mul_comp_eq_integral_deriv_comp_mul_isonormalSteinWeight
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    ∫ ω, F ω * ψ (F ω) ∂P = ∫ ω, deriv ψ (F ω) * isonormalSteinWeight hW F ω ∂P := by
  have := hW.isProbabilityMeasure
  have hchain := hF.hasIsonormalDeriv.comp_contDiff_bounded_deriv hW hψ hB
  let G : Lp ℝ 2 P := (memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F)).toLp
    (fun ω ↦ ψ (F ω))
  have hcov := inner_isonormalDeriv_isonormalNegDerivPseudoInvOU hW hchain.inIsonormalSobolev hmean
  rw [hchain.isonormalDeriv_eq hW] at hcov
  have hlhs : ∫ ω, inner ℝ
      (((memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable F) (Lp.memLp (isonormalDeriv W P F))).toLp
        (fun ω ↦ deriv ψ (F ω) • isonormalDeriv W P F ω)) ω)
      (isonormalNegDerivPseudoInvOU hW F ω) ∂P =
      ∫ ω, deriv ψ (F ω) * isonormalSteinWeight hW F ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
      (Lp.aestronglyMeasurable F) (Lp.memLp (isonormalDeriv W P F))).coeFn_toLp] with ω hω
    rw [hω, real_inner_smul_left, isonormalSteinWeight_apply]
  have hrhs : ∫ ω, G ω * F ω ∂P = ∫ ω, F ω * ψ (F ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB
      (Lp.memLp F)).coeFn_toLp] with ω hω
    rw [hω, mul_comm]
  rw [← hrhs, ← hcov, hlhs]

/-- On a fixed positive-order Wiener chaos (`q ≠ 0`),
`isonormalSteinWeight hW F =ᵐ[P] fun ω ↦ q⁻¹ * ‖isonormalDeriv W P F ω‖ ^ 2`. -/
theorem isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q) :
    isonormalSteinWeight hW F =ᵐ[P] fun ω ↦ (q : ℝ)⁻¹ * ‖isonormalDeriv W P F ω‖ ^ 2 := by
  filter_upwards [Lp.coeFn_smul (q : ℝ)⁻¹ (isonormalDeriv W P F)] with ω hsm
  rw [isonormalSteinWeight_apply, isonormalNegDerivPseudoInvOU_of_mem_isonormalWienerChaos hW hq hF,
    hsm, Pi.smul_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- For `F ∈ isonormalWienerChaos W P q` (`q ≠ 0`) with `InIsonormalSobolevFour W P F`, the
Malliavin–Stein weight `isonormalSteinWeight hW F` belongs to `L²(P)`. -/
theorem memLp_isonormalSteinWeight_two_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {q : ℕ} (hq : q ≠ 0) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hF4 : InIsonormalSobolevFour W P F) :
    MemLp (isonormalSteinWeight hW F) 2 P := by
  have hsq : MemLp (fun ω ↦ ‖isonormalDeriv W P F ω‖ ^ 2) 2 P := by
    have hrpow := (inIsonormalSobolevFour_iff.mp hF4).2.2.norm_rpow_div (q := 2)
      (.inr two_ne_zero) ENNReal.ofNat_ne_top
    have hp : ((4 : ℝ≥0∞) / 2) = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    rw [hp] at hrpow
    exact hrpow.congr_norm
      ((Lp.aestronglyMeasurable (isonormalDeriv W P F)).norm.pow 2)
      (Eventually.of_forall fun ω ↦ by simp)
  exact (hsq.const_mul (q : ℝ)⁻¹).ae_eq
    (isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW hq hF).symm

end PseudoInvOUAndSteinWeight

/-! ### 2. Nourdin–Peccati `1`-Wasserstein and Kolmogorov Stein Bounds -/

section NourdinPeccatiBounds

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω]

/-- `L¹ ≤ L²` Cauchy–Schwarz bound for `1 - isonormalSteinWeight hW F` when
`MemLp (isonormalSteinWeight hW F) 2 P`. -/
theorem integral_abs_one_sub_isonormalSteinWeight_le_sqrt
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) :
    ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P ≤
      Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) := by
  have := hW.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ |1 - isonormalSteinWeight hW F ω|
  have hg_lp : MemLp g 2 P := ((memLp_const (1 : ℝ)).sub hW2).abs
  have hvar := variance_nonneg g P
  rw [variance_eq_sub hg_lp] at hvar
  have hsq_le : (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P := by
    have heq : ∫ ω, (g ^ 2) ω ∂P = ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g, Pi.pow_apply]; exact sq_abs _)
    linarith
  have hnn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  simpa only [g, Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq_le

/-- **Malliavin–Stein bound for `L`-Lipschitz test functions**: for centered
`F ∈ InIsonormalSobolev W P` and `L`-Lipschitz `h : ℝ → ℝ`,
`|(∫ ω, h (F ω) ∂P) - ∫ z, h z ∂N(0, 1)| ≤`
`  √(2 / π) * L * ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P`. -/
theorem abs_integral_comp_sub_gaussianReal_le_isonormal
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    |(∫ ω, h (F ω) ∂P) - ∫ z, h z ∂(gaussianReal 0 1)| ≤
      Real.sqrt (2 / Real.pi) * L * ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P := by
  have := hW.isProbabilityMeasure
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  let K : ℝ := Real.sqrt (2 / Real.pi) * L
  have hf_deriv : ∀ y, |deriv f y| ≤ K :=
    abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hh
  have hFm : AEMeasurable F P := (Lp.aestronglyMeasurable F).aemeasurable
  have hmF : TauCeti.HasFiniteMoment 1 (P.map F) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hFm 0]
    exact (memLp_congr_eNorm (Lp.aestronglyMeasurable F)
      (measurable_edist_left.comp_aemeasurable hFm).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp ((Lp.memLp F).mono_exponent one_le_two)
  have hh_F : Integrable (fun ω ↦ h (F ω)) P :=
    (integrable_map_measure hh.continuous.aestronglyMeasurable hFm).mp
      (hmF.integrable_of_lipschitzWith hh)
  have hfF_lp : MemLp (fun ω ↦ f (F ω)) 2 P :=
    memLp_comp_of_contDiff_bounded_deriv_isonormal hf_c1 ⟨K, hf_deriv⟩ (Lp.memLp F)
  have hint_Ff : Integrable (fun ω ↦ F ω * f (F ω)) P := (Lp.memLp F).integrable_mul hfF_lp
  have hint_df : Integrable (fun ω ↦ deriv f (F ω)) P :=
    Integrable.of_bound
      ((hf_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)) K
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_deriv (F ω))
  have hint_W := integrable_isonormalSteinWeight hW F
  have hint_dfW : Integrable (fun ω ↦ deriv f (F ω) * isonormalSteinWeight hW F ω) P :=
    (hint_W.norm.const_mul K).mono'
      (((hf_c1.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F)).mul hint_W.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf_deriv (F ω)) (abs_nonneg _))
  have hint_diff : Integrable (fun ω ↦ deriv f (F ω) * (1 - isonormalSteinWeight hW F ω)) P :=
    (hint_df.sub hint_dfW).congr (Eventually.of_forall fun ω ↦ by
      change deriv f (F ω) - deriv f (F ω) * isonormalSteinWeight hW F ω = _
      ring)
  have hcov := integral_mul_comp_eq_integral_deriv_comp_mul_isonormalSteinWeight hW hF hmean
    hf_c1 ⟨K, hf_deriv⟩
  have hstein : ∀ y, deriv f y - y * f y = h y - ∫ z, h z ∂(gaussianReal 0 1) := fun y ↦ by
    rw [← normalSteinOp_apply]; exact normalSteinOp_normalSteinSol_of_lipschitzWith hh y
  have hstein_int : (∫ ω, h (F ω) ∂P) - ∫ z, h z ∂(gaussianReal 0 1) =
      ∫ ω, deriv f (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P := by
    have hconst : ∫ z, h z ∂(gaussianReal 0 1) =
        ∫ _ : Ω, (∫ z, h z ∂(gaussianReal 0 1)) ∂P := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst, ← integral_sub hh_F (integrable_const _)]
    simp_rw [fun ω ↦ (hstein (F ω)).symm]
    rw [integral_sub hint_df hint_Ff, hcov, ← integral_sub hint_df hint_dfW]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hint_abs : Integrable (fun ω ↦ |1 - isonormalSteinWeight hW F ω|) P :=
    ((integrable_const (1 : ℝ)).sub hint_W).abs
  rw [hstein_int, ← Real.norm_eq_abs]
  calc ‖∫ ω, deriv f (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P‖
      ≤ ∫ ω, ‖deriv f (F ω) * (1 - isonormalSteinWeight hW F ω)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, K * |1 - isonormalSteinWeight hW F ω| ∂P :=
        integral_mono hint_diff.norm (hint_abs.const_mul K) fun ω ↦ by
          dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hf_deriv (F ω)) (abs_nonneg _)
    _ = K * ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P := integral_const_mul K _

/-- **Nourdin–Peccati `1`-Wasserstein bound on general Hilbert spaces** (sharp `√(2/π)` constant):
`d_W(P.map F, N(0, 1)) ≤ √(2/π) * ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P`. -/
theorem wassersteinEDist_one_isonormal_le
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P) := by
  have := hW.isProbabilityMeasure
  have hFm : AEMeasurable F P := (Lp.aestronglyMeasurable F).aemeasurable
  have hmF : TauCeti.HasFiniteMoment 1 (P.map F) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hFm 0]
    exact (memLp_congr_eNorm (Lp.aestronglyMeasurable F)
      (measurable_edist_left.comp_aemeasurable hFm).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mp ((Lp.memLp F).mono_exponent one_le_two)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmF hasFiniteMoment_one_gaussianReal]
  refine iSup₂_le fun h hlip ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
  rw [integral_map hFm hlip.continuous.aestronglyMeasurable]
  simpa using abs_integral_comp_sub_gaussianReal_le_isonormal hW hF hmean hlip

/-- `L²`-discrepancy `1`-Wasserstein bound on general Hilbert spaces when
`MemLp (isonormalSteinWeight hW F) 2 P`. -/
theorem wassersteinEDist_one_isonormal_le_sqrt
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P)) :=
  (wassersteinEDist_one_isonormal_le hW hF hmean).trans <| ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left (integral_abs_one_sub_isonormalSteinWeight_le_sqrt hW hW2)
      (Real.sqrt_nonneg _)

/-- **Exact Malliavin–Stein indicator identity on general Hilbert spaces**: for any centered
`F ∈ InIsonormalSobolev W P` and any threshold `z : ℝ`,
`P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z =`
`∫ ω, steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P`. -/
theorem measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) (z : ℝ) :
    P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z =
      ∫ ω, steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P := by
  have := hW.isProbabilityMeasure
  let hn : ℕ → ℝ → ℝ := fun n u ↦ max 0 (min 1 (1 - ((n + 1 : ℕ) : ℝ) * (u - z)))
  have hcont_n : ∀ n, Continuous (hn n) := fun n ↦ by dsimp only [hn]; fun_prop
  have hmem_n : ∀ n u, 0 ≤ hn n u ∧ hn n u ≤ 1 := fun n u ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hint_γ : ∀ n, Integrable (hn n) (gaussianReal 0 1) := fun n ↦
    Integrable.of_bound (hcont_n n).aestronglyMeasurable 1
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem_n n u).1]; exact (hmem_n n u).2)
  have hint_P : ∀ n, Integrable (fun ω ↦ hn n (F ω)) P := fun n ↦
    Integrable.of_bound ((hcont_n n).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)) 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem_n n (F ω)).1]; exact (hmem_n n (F ω)).2)
  let ψn : ℕ → ℝ → ℝ := fun n ↦ normalSteinSol (hn n)
  have hψ_c1 : ∀ n, ContDiff ℝ 1 (ψn n) := fun n ↦
    contDiff_one_normalSteinSol (hcont_n n) (hint_γ n)
  have hψ_bd : ∀ n x, |deriv (ψn n) x| ≤ 2 := fun n x ↦ by
    simpa using abs_deriv_normalSteinSol_le_of_mem_Icc (hcont_n n) (hmem_n n) x
  have hstep : ∀ n, (∫ ω, hn n (F ω) ∂P) - ∫ v, hn n v ∂(gaussianReal 0 1) =
      ∫ ω, deriv (ψn n) (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P := fun n ↦ by
    have hψF_lp : MemLp (fun ω ↦ ψn n (F ω)) 2 P :=
      memLp_comp_of_contDiff_bounded_deriv_isonormal (hψ_c1 n) ⟨2, hψ_bd n⟩ (Lp.memLp F)
    have hint_Fψ : Integrable (fun ω ↦ F ω * ψn n (F ω)) P := (Lp.memLp F).integrable_mul hψF_lp
    have hint_dψ : Integrable (fun ω ↦ deriv (ψn n) (F ω)) P :=
      Integrable.of_bound
        (((hψ_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F)) 2
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hψ_bd n (F ω))
    have hint_W := integrable_isonormalSteinWeight hW F
    have hint_dψW : Integrable (fun ω ↦ deriv (ψn n) (F ω) * isonormalSteinWeight hW F ω) P :=
      (hint_W.norm.const_mul 2).mono'
        ((((hψ_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable F)).mul hint_W.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          simp only [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψ_bd n (F ω)) (abs_nonneg _))
    have hcov := integral_mul_comp_eq_integral_deriv_comp_mul_isonormalSteinWeight hW hF hmean
      (hψ_c1 n) ⟨2, hψ_bd n⟩
    have hstein : ∀ x, deriv (ψn n) x - x * ψn n x =
        hn n x - ∫ v, hn n v ∂(gaussianReal 0 1) := fun x ↦ by
      rw [← normalSteinOp_apply]; exact normalSteinOp_normalSteinSol (hcont_n n) (hint_γ n) x
    have hconst : ∫ v, hn n v ∂(gaussianReal 0 1) =
        ∫ _ : Ω, (∫ v, hn n v ∂(gaussianReal 0 1)) ∂P := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst, ← integral_sub (hint_P n) (integrable_const _)]
    simp_rw [fun ω ↦ (hstein (F ω)).symm]
    rw [integral_sub hint_dψ hint_Fψ, hcov, ← integral_sub hint_dψ hint_dψW]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hlim_pt : ∀ u : ℝ, Tendsto (fun n ↦ hn n u) atTop
      (𝓝 ((Set.Iic z).indicator (1 : ℝ → ℝ) u)) := fun u ↦ by
    by_cases huz : u ≤ z
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr huz), Pi.one_apply]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have h1 : 1 ≤ 1 - ((n + 1 : ℕ) : ℝ) * (u - z) := by
        nlinarith [sub_nonpos.mpr huz, (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))]
      dsimp only [hn]; rw [min_eq_left h1, max_eq_right zero_le_one]
    · have hzu : 0 < u - z := sub_pos.mpr (lt_of_not_ge huz)
      rw [Set.indicator_of_notMem (by simpa using huz)]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (u - z))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hnN ↦ ?_
      have hle0 : 1 - ((n + 1 : ℕ) : ℝ) * (u - z) ≤ 0 := by
        have h1 : 1 / (u - z) ≤ ((n + 1 : ℕ) : ℝ) :=
          hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hnN)
        have h2 := (div_le_iff₀ hzu).mp h1
        linarith
      dsimp only [hn]; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hlim_γ : Tendsto (fun n ↦ ∫ v, hn n v ∂(gaussianReal 0 1)) atTop
      (𝓝 (cdf (gaussianReal 0 1) z)) := by
    rw [← integral_indicator_Iic_one_gaussianReal z]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hint_γ n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem_n n v).1]; exact (hmem_n n v).2)
      (Eventually.of_forall hlim_pt)
  have hlim_P : Tendsto (fun n ↦ ∫ ω, hn n (F ω) ∂P) atTop
      (𝓝 (P.real {ω | F ω ≤ z})) := by
    have hind_eq : P.real {ω | F ω ≤ z} =
        ∫ ω, (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) ∂P := by
      have hpre : ((Set.Iic z).indicator (1 : ℝ → ℝ) ∘ F) =
          {ω | F ω ≤ z}.indicator (1 : Ω → ℝ) := by
        ext ω; by_cases h : F ω ≤ z <;> simp [h]
      have hnm : NullMeasurableSet {ω | F ω ≤ z} P :=
        (Lp.aestronglyMeasurable F).aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
      change P.real {ω | F ω ≤ z} = ∫ ω, ((Set.Iic z).indicator (1 : ℝ → ℝ) ∘ F) ω ∂P
      rw [hpre, MeasureTheory.integral_indicator₀ hnm, Pi.one_def, setIntegral_const,
        smul_eq_mul, mul_one]
    rw [hind_eq]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hint_P n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem_n n (F ω)).1]; exact (hmem_n n (F ω)).2)
      (Eventually.of_forall fun ω ↦ hlim_pt (F ω))
  have hlim_ψ : ∀ x : ℝ, Tendsto (fun n ↦ ψn n x) atTop (𝓝 (steinIndicatorSol z x)) := fun x ↦ by
    change Tendsto (fun n ↦ normalSteinSol (hn n) x) atTop (𝓝 (steinIndicatorSol z x))
    simp_rw [normalSteinSol_eq_inv_gaussianPDFReal_mul_integral]
    rw [steinIndicatorSol_apply, normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
      integral_indicator_Iic_one_gaussianReal z]
    refine Tendsto.const_mul _ ?_
    exact tendsto_integral_of_dominated_convergence (fun u ↦ 2 * gaussianPDFReal 0 1 u)
      (fun n ↦ (((hcont_n n).sub continuous_const).mul
        (by fun_prop : Continuous (gaussianPDFReal 0 1))).aestronglyMeasurable.restrict)
      (((integrable_gaussianPDFReal 0 1).const_mul 2).restrict)
      (fun n ↦ Eventually.of_forall fun u ↦ by
        have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1 u
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
        refine mul_le_mul_of_nonneg_right ?_ hpdf_nn
        have hi0 : 0 ≤ ∫ v, hn n v ∂(gaussianReal 0 1) :=
          integral_nonneg fun v ↦ (hmem_n n v).1
        have hi1 : ∫ v, hn n v ∂(gaussianReal 0 1) ≤ 1 := by
          calc ∫ v, hn n v ∂(gaussianReal 0 1)
              ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
                integral_mono (hint_γ n) (integrable_const 1) fun v ↦ (hmem_n n v).2
            _ = 1 := by rw [integral_const, probReal_univ, one_smul]
        calc |hn n u - ∫ v, hn n v ∂(gaussianReal 0 1)|
            ≤ |hn n u| + |∫ v, hn n v ∂(gaussianReal 0 1)| := abs_sub _ _
          _ = hn n u + ∫ v, hn n v ∂(gaussianReal 0 1) :=
              by rw [abs_of_nonneg (hmem_n n u).1, abs_of_nonneg hi0]
          _ ≤ 1 + 1 := add_le_add (hmem_n n u).2 hi1
          _ = 2 := by norm_num)
      (Eventually.of_forall fun u ↦ ((hlim_pt u).sub hlim_γ).mul tendsto_const_nhds)
  have hlim_dψ : ∀ x : ℝ, Tendsto (fun n ↦ deriv (ψn n) x) atTop
      (𝓝 (steinIndicatorDeriv z x)) := fun x ↦ by
    have hd_eq : ∀ n, deriv (ψn n) x =
        x * ψn n x + (hn n x - ∫ v, hn n v ∂(gaussianReal 0 1)) :=
      fun n ↦ deriv_normalSteinSol (hcont_n n) (hint_γ n) x
    have htarget : steinIndicatorDeriv z x =
        x * steinIndicatorSol z x +
          ((Set.Iic z).indicator (1 : ℝ → ℝ) x - cdf (gaussianReal 0 1) z) := by
      linarith [steinIndicatorDeriv_sub_mul_steinIndicatorSol z x]
    simp_rw [hd_eq]; rw [htarget]
    exact ((hlim_ψ x).const_mul x).add ((hlim_pt x).sub hlim_γ)
  have hint_W := integrable_isonormalSteinWeight hW F
  have hlim_rhs : Tendsto
      (fun n ↦ ∫ ω, deriv (ψn n) (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P) atTop
      (𝓝 (∫ ω, steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * |1 - isonormalSteinWeight hW F ω|)
      (fun n ↦ ((((hψ_c1 n).continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable F)).mul
        ((integrable_const 1).sub hint_W).aestronglyMeasurable))
      ((((integrable_const (1 : ℝ)).sub hint_W).abs).const_mul 2)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψ_bd n (F ω)) (abs_nonneg _))
      (Eventually.of_forall fun ω ↦ (hlim_dψ (F ω)).mul tendsto_const_nhds)
  exact tendsto_nhds_unique (hlim_P.sub hlim_γ) (hlim_rhs.congr fun n ↦ (hstep n).symm)

/-- **Nourdin–Peccati Kolmogorov (Berry–Esseen) bound on general Hilbert spaces**:
for any centered `F ∈ InIsonormalSobolev W P` and any `z : ℝ`,
`|P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P`. -/
theorem abs_measureReal_le_sub_cdf_le_isonormal
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) (z : ℝ) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P := by
  have := hW.isProbabilityMeasure
  rw [measureReal_le_sub_cdf_eq_integral_isonormalSteinWeight hW hF hmean z, ← Real.norm_eq_abs]
  have hint_W := integrable_isonormalSteinWeight hW F
  have hint_abs : Integrable (fun ω ↦ |1 - isonormalSteinWeight hW F ω|) P :=
    ((integrable_const (1 : ℝ)).sub hint_W).abs
  have hint_prod : Integrable
      (fun ω ↦ steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω)) P :=
    hint_abs.mono'
      (((measurable_steinIndicatorDeriv z).comp_aemeasurable
        (Lp.aestronglyMeasurable F).aemeasurable).aestronglyMeasurable.mul
        ((integrable_const 1).sub hint_W).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |steinIndicatorDeriv z (F ω)| * |1 - isonormalSteinWeight hW F ω|
            ≤ 1 * |1 - isonormalSteinWeight hW F ω| :=
              mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F ω)) (abs_nonneg _)
          _ = |1 - isonormalSteinWeight hW F ω| := one_mul _)
  calc ‖∫ ω, steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω) ∂P‖
      ≤ ∫ ω, ‖steinIndicatorDeriv z (F ω) * (1 - isonormalSteinWeight hW F ω)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P :=
        integral_mono hint_prod.norm hint_abs fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          calc |steinIndicatorDeriv z (F ω)| * |1 - isonormalSteinWeight hW F ω|
              ≤ 1 * |1 - isonormalSteinWeight hW F ω| :=
                mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F ω)) (abs_nonneg _)
            _ = |1 - isonormalSteinWeight hW F ω| := one_mul _

/-- `L²`-discrepancy Kolmogorov bound on general Hilbert spaces when
`MemLp (isonormalSteinWeight hW F) 2 P`. -/
theorem abs_measureReal_le_sub_cdf_le_sqrt_isonormal
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) (z : ℝ) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P) :=
  (abs_measureReal_le_sub_cdf_le_isonormal hW hF hmean z).trans
    (integral_abs_one_sub_isonormalSteinWeight_le_sqrt hW hW2)

end NourdinPeccatiBounds

end ProbabilityTheory
