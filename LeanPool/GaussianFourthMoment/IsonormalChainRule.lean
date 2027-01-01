/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/ChainRule.lean
-/

public import LeanPool.GaussianFourthMoment.IsonormalDerivative

import LeanPool.GaussianFourthMoment.HermiteSobolev
import LeanPool.GaussianFourthMoment.SkorokhodChainRule
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Chain rule and Wiener chaos for the isonormal Malliavin derivative

For an isonormal Gaussian process, this file proves the chain rule for the Malliavin derivative with
`C¹` functions of bounded derivative. Over a complete space `H`, it proves that each Wiener chaos is
in the domain of the derivative and gives the inner product of the derivatives of two elements, one
of which is in a fixed chaos. It also defines the condition that an element of the domain and its
derivative have fourth moments.

## Main declarations

* `ProbabilityTheory.memLp_comp_of_contDiff_bounded_deriv_isonormal`,
  `ProbabilityTheory.memLp_deriv_comp_smul_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.HasIsonormalDeriv.comp_contDiff_bounded_deriv`: square-integrability and the
  chain rule.
* `ProbabilityTheory.IsIsonormalProcess.isCylindricalObservable_hermite`: the derivative of
  `H_q (W h)` for a unit vector `h`.
* `ProbabilityTheory.IsIsonormalProcess.inIsonormalSobolev_of_mem_isonormalWienerChaos`,
  `ProbabilityTheory.IsIsonormalProcess.inner_isonormalDeriv_of_mem_isonormalWienerChaos`: a chaos
  is in the domain of the derivative, and `⟪DG, DF⟫ = q * ⟪G, F⟫` for `F` in the chaos of order `q`.
* `ProbabilityTheory.InIsonormalSobolevFour`, `ProbabilityTheory.inIsonormalSobolevFour_iff`:
  elements of the domain with finite fourth moments of the function and of its derivative.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Hilbert-Space Malliavin Chain Rule, Chaos Dirichlet Identity, and `𝔻^{1,4}` -/

section ChainRuleAndSobolev

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

private lemma norm_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Measure Ω} (G : Lp E 2 P) :
    ‖G‖ ^ 2 = ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (G ω))

private lemma coeFn_smulRight_compLp {P : Measure Ω} (v : H) (G : Lp ℝ 2 P) :
    ⇑((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).compLp G) =ᵐ[P] fun ω ↦ G ω • v := by
  filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).coeFn_compLp G] with ω hω
  rw [hω, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]

/-- `L²(P)` stability under composition with `ψ ∈ C¹_b(ℝ)`. -/
theorem memLp_comp_of_contDiff_bounded_deriv_isonormal {P : Measure Ω} [IsFiniteMeasure P]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : Ω → ℝ} (hF : MemLp F 2 P) : MemLp (fun ω ↦ ψ (F ω)) 2 P := by
  obtain ⟨B₀, hB₀⟩ := hB
  let M : ℝ≥0 := Real.toNNReal (max B₀ 0)
  have hlip : LipschitzWith M (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _),
        Real.norm_eq_abs, deriv_sub_const]
      exact (hB₀ y).trans (le_max_left _ _)
  exact ((hlip.comp_memLp (sub_self (ψ 0)) hF).add (memLp_const (ψ 0))).ae_eq
    (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]; exact sub_add_cancel _ _)

/-- `L²(P; H)` stability of `ω ↦ deriv ψ (F ω) • G ω` for `ψ ∈ C¹_b(ℝ)` and `G ∈ L²(P; H)`. -/
theorem memLp_deriv_comp_smul_of_contDiff_bounded_deriv {P : Measure Ω}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : Ω → ℝ} {G : Ω → H} (hF : AEStronglyMeasurable F P) (hG : MemLp G 2 P) :
    MemLp (fun ω ↦ deriv ψ (F ω) • G ω) 2 P := by
  obtain ⟨B₀, hB₀⟩ := hB
  refine hG.norm.of_le_mul (c := max B₀ 0)
    (((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable hF).smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((hB₀ (F ω)).trans (le_max_left _ _)) (norm_nonneg _)

/-- **Chain rule on `𝔻^{1,2}(W, P)`** for bounded-derivative `C¹(ℝ)` functions `ψ`. -/
theorem HasIsonormalDeriv.comp_contDiff_bounded_deriv {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (hFG : HasIsonormalDeriv W P F DF) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    HasIsonormalDeriv W P
      ((have := hW.isProbabilityMeasure
        memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F)).toLp
        (fun ω ↦ ψ (F ω)))
      ((memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp
        (fun ω ↦ deriv ψ (F ω) • DF ω)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨B₀, hB₀⟩ := id hB
  let M : ℝ := max B₀ 0
  have hM_nn : 0 ≤ M := le_max_right B₀ 0
  have hM : ∀ y, |deriv ψ y| ≤ M := fun y ↦ (hB₀ y).trans (le_max_left B₀ 0)
  have hlip : LipschitzWith (Real.toNNReal M) (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero) fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn,
        Real.norm_eq_abs, deriv_sub_const]
      exact hM y
  have hcyl_chain : ∀ {F₁ : Lp ℝ 2 P} {DF₁ : Lp H 2 P}, IsCylindricalObservable W P F₁ DF₁ →
      HasIsonormalDeriv W P
        ((memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F₁)).toLp
          (fun ω ↦ ψ (F₁ ω)))
        ((memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable F₁) (Lp.memLp DF₁)).toLp
          (fun ω ↦ deriv ψ (F₁ ω) • DF₁ ω)) := by
    intro F₁ DF₁ hcyl₁
    obtain ⟨m, e, g, he, hg, hF₁, hDF₁⟩ := isCylindricalObservable_iff.mp hcyl₁
    have hmp := hW.measurePreserving_orthonormal_pi he
    have hg_c1 : ContDiff ℝ 1 g := hg.contDiff.of_le (by simp)
    have hmd := hasMalliavinDerivative_comp_contDiff_of_contDiff hg_c1
      hg.memLp_two_pi_gaussianReal (fun i ↦ hg.memLp_coordPartial_two_pi_gaussianReal i) hψ hB
    have hpb := HasIsonormalDeriv.comp_orthonormal_pi hW he hmd
    have heqF : Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω) hmp
        ((memLp_comp_of_contDiff_bounded_deriv hψ hB hg.memLp_two_pi_gaussianReal).toLp
          (fun x ↦ ψ (g x))) =
        (memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F₁)).toLp
          (fun ω ↦ ψ (F₁ ω)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving
        ((memLp_comp_of_contDiff_bounded_deriv hψ hB hg.memLp_two_pi_gaussianReal).toLp
          (fun x ↦ ψ (g x))) hmp,
        hmp.quasiMeasurePreserving.ae_eq_comp
          (memLp_comp_of_contDiff_bounded_deriv hψ hB hg.memLp_two_pi_gaussianReal).coeFn_toLp,
        (memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F₁)).coeFn_toLp,
        hF₁] with ω h1 h2 h3 hF₁ω
      have h2' : ((memLp_comp_of_contDiff_bounded_deriv hψ hB hg.memLp_two_pi_gaussianReal).toLp
          (fun x ↦ ψ (g x))) (fun i ↦ W (e i) ω) = ψ (g (fun i ↦ W (e i) ω)) := h2
      rw [h1, Function.comp_apply, h2', h3, hF₁ω]
    have heqDF : (∑ i : Fin m, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).compLp
        (Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω) hmp
          ((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
            hg_c1.continuous.aestronglyMeasurable
            (hg.memLp_coordPartial_two_pi_gaussianReal i)).toLp
            (fun x ↦ deriv ψ (g x) * coordPartial i g x)))) =
        (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable F₁) (Lp.memLp DF₁)).toLp
          (fun ω ↦ deriv ψ (F₁ ω) • DF₁ ω) := by
      let term : Fin m → Lp H 2 P := fun i ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).compLp
          (Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω) hmp
            ((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
              hg_c1.continuous.aestronglyMeasurable
              (hg.memLp_coordPartial_two_pi_gaussianReal i)).toLp
              (fun x ↦ deriv ψ (g x) * coordPartial i g x)))
      change ∑ i : Fin m, term i = _
      apply Lp.ext
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, (term i) ω =
          (deriv ψ (g (fun j ↦ W (e j) ω)) * coordPartial i g (fun j ↦ W (e j) ω)) • e i :=
        ae_all_iff.mpr fun i ↦ by
          filter_upwards [coeFn_smulRight_compLp (e i) _,
            Lp.coeFn_compMeasurePreserving
              ((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
                hg_c1.continuous.aestronglyMeasurable
                (hg.memLp_coordPartial_two_pi_gaussianReal i)).toLp
                (fun x ↦ deriv ψ (g x) * coordPartial i g x)) hmp,
            hmp.quasiMeasurePreserving.ae_eq_comp
              (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
                hg_c1.continuous.aestronglyMeasurable
                (hg.memLp_coordPartial_two_pi_gaussianReal i)).coeFn_toLp] with ω h1 h2 h3
          have h3' : ((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
              hg_c1.continuous.aestronglyMeasurable
              (hg.memLp_coordPartial_two_pi_gaussianReal i)).toLp _) (fun j ↦ W (e j) ω) =
              deriv ψ (g (fun j ↦ W (e j) ω)) * coordPartial i g (fun j ↦ W (e j) ω) := h3
          rw [h1, h2, Function.comp_apply, h3']
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, hall,
        (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable F₁) (Lp.memLp DF₁)).coeFn_toLp, hF₁, hDF₁]
        with ω hsum ht hto hF₁ω hDF₁ω
      rw [hsum, hto, hF₁ω, hDF₁ω, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ht i, mul_smul]
    rwa [heqF, heqDF] at hpb
  obtain ⟨Fn, DFn, hcyl, htF, htDF⟩ := hasIsonormalDeriv_iff.mp hFG
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp htF).exists_seq_tendsto_ae
  let Fk : ℕ → Lp ℝ 2 P := fun k ↦ Fn (ns k)
  let DFk : ℕ → Lp H 2 P := fun k ↦ DFn (ns k)
  have htFk : Tendsto Fk atTop (𝓝 F) := htF.comp hns_mono.tendsto_atTop
  have htDFk : Tendsto DFk atTop (𝓝 DF) := htDF.comp hns_mono.tendsto_atTop
  let Φ : Lp ℝ 2 P → Lp ℝ 2 P :=
    fun G ↦ hlip.compLp (sub_self (ψ 0)) G + Lp.const 2 P (ψ 0)
  have hΦ_eq : ∀ G : Lp ℝ 2 P,
      (memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp G)).toLp
        (fun ω ↦ ψ (G ω)) = Φ G := fun G ↦ by
    apply Lp.ext
    filter_upwards [(memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp G)).coeFn_toLp,
      Lp.coeFn_add (hlip.compLp (sub_self (ψ 0)) G) (Lp.const 2 P (ψ 0)),
      hlip.coeFn_compLp (sub_self (ψ 0)) G, Lp.coeFn_const 2 P (ψ 0)] with ω h1 hadd hc h0
    change _ = Φ G ω
    rw [h1, hadd, Pi.add_apply, hc, Function.comp_apply, h0, Function.const_apply, sub_add_cancel]
  have hlim_ψF : Tendsto
      (fun k ↦ (memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp (Fk k))).toLp
        (fun ω ↦ ψ (Fk k ω))) atTop
      (𝓝 ((memLp_comp_of_contDiff_bounded_deriv_isonormal hψ hB (Lp.memLp F)).toLp
        (fun ω ↦ ψ (F ω)))) := by
    simp_rw [hΦ_eq]
    exact (((hlip.lipschitzWith_compLp (p := 2) (sub_self (ψ 0))).continuous.add
      continuous_const).tendsto F).comp htFk
  let U : Lp H 2 P := (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable F) (Lp.memLp DF)).toLp (fun ω ↦ deriv ψ (F ω) • DF ω)
  let Uk : ℕ → Lp H 2 P := fun k ↦ (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k))).toLp (fun ω ↦ deriv ψ (Fk k ω) • DFk k ω)
  have hlim_U : Tendsto Uk atTop (𝓝 U) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hAk_lp : ∀ k, MemLp (fun ω ↦ deriv ψ (Fk k ω) • (DFk k ω - DF ω)) 2 P := fun k ↦
      memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable (Fk k)) ((Lp.memLp (DFk k)).sub (Lp.memLp DF))
    let Ak : ℕ → Lp H 2 P := fun k ↦ (hAk_lp k).toLp _
    have hBk_lp : ∀ k, MemLp (fun ω ↦ (deriv ψ (Fk k ω) - deriv ψ (F ω)) • DF ω) 2 P := fun k ↦
      ((memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp DF)).sub
        (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable F) (Lp.memLp DF))).ae_eq
        (Eventually.of_forall fun ω ↦ (sub_smul _ _ _).symm)
    let Bk : ℕ → Lp H 2 P := fun k ↦ (hBk_lp k).toLp _
    have hsplit : ∀ k, Uk k - U = Ak k + Bk k := fun k ↦ by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Uk k) U, Lp.coeFn_add (Ak k) (Bk k),
        (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable (Fk k)) (Lp.memLp (DFk k))).coeFn_toLp,
        (memLp_deriv_comp_smul_of_contDiff_bounded_deriv hψ hB
          (Lp.aestronglyMeasurable F) (Lp.memLp DF)).coeFn_toLp,
        (hAk_lp k).coeFn_toLp, (hBk_lp k).coeFn_toLp] with ω hsub hadd h1 h2 h3 h4
      rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, h1, h2, h3, h4, smul_sub, sub_smul]; abel
    have hA_lim : Tendsto (fun k ↦ ‖Ak k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htDFk).const_mul M)
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
      filter_upwards [(hAk_lp k).coeFn_toLp, Lp.coeFn_sub (DFk k) DF] with ω h1 hsub
      change ‖Ak k ω‖ ≤ M * ‖(DFk k - DF) ω‖
      rw [h1, hsub, Pi.sub_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    have hB_sq : Tendsto (fun k ↦ ‖Bk k‖ ^ 2) atTop (𝓝 0) := by
      have hDCT : Tendsto (fun k ↦ ∫ ω, ‖(deriv ψ (Fk k ω) - deriv ψ (F ω)) • DF ω‖ ^ 2 ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun ω ↦ (2 * M) ^ 2 * ‖DF ω‖ ^ 2)
          (fun k ↦ ((hBk_lp k).integrable_norm_pow two_ne_zero).aestronglyMeasurable)
          ((((Lp.memLp DF).integrable_norm_pow two_ne_zero).const_mul ((2 * M) ^ 2)))
          (fun k ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            have hdiff_le : |deriv ψ (Fk k ω) - deriv ψ (F ω)| ≤ 2 * M := by
              calc |deriv ψ (Fk k ω) - deriv ψ (F ω)|
                  ≤ |deriv ψ (Fk k ω)| + |deriv ψ (F ω)| := abs_sub _ _
                _ ≤ M + M := add_le_add (hM (Fk k ω)) (hM (F ω))
                _ = 2 * M := by ring
            have hsq_le : |deriv ψ (Fk k ω) - deriv ψ (F ω)| ^ 2 ≤ (2 * M) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
            rw [sq_abs] at hsq_le
            exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _))
          (hns_ae.mono fun ω hω ↦ by
            have hd0 : Tendsto (fun k ↦ deriv ψ (Fk k ω)) atTop (𝓝 (deriv ψ (F ω))) :=
              (hψ.continuous_deriv le_rfl).continuousAt.tendsto.comp hω
            have hd : Tendsto (fun k ↦ deriv ψ (Fk k ω) - deriv ψ (F ω)) atTop (𝓝 0) := by
              simpa [sub_self] using hd0.sub (tendsto_const_nhds (x := deriv ψ (F ω)))
            simpa using (hd.smul_const (DF ω)).norm.pow 2)
      rw [integral_zero] at hDCT
      refine hDCT.congr' (Eventually.of_forall fun k ↦ ?_)
      change _ = ‖Bk k‖ ^ 2
      rw [norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(hBk_lp k).coeFn_toLp] with ω hω
      rw [hω]
    have hB_lim : Tendsto (fun k ↦ ‖Bk k‖) atTop (𝓝 0) := by
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hB_sq
      rw [Function.comp_def, Real.sqrt_zero] at hsq
      exact hsq.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    have h_sum_lim : Tendsto (fun k ↦ ‖Ak k‖ + ‖Bk k‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hA_lim.add hB_lim
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by rw [hsplit k]; exact norm_add_le _ _) h_sum_lim
  exact HasIsonormalDeriv.of_tendsto (fun k ↦ hcyl_chain (hcyl (ns k))) hlim_ψF hlim_U

/-- Every unit-direction Hermite polynomial `ω ↦ aeval (W h ω) (hermite q)` (`‖h‖ = 1`) is a
smooth cylindrical observable with Malliavin derivative `q * H_{q-1}(W h) • h`. -/
theorem IsIsonormalProcess.isCylindricalObservable_hermite {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {h : H} (hh : ‖h‖ = 1) (q : ℕ) :
    IsCylindricalObservable W P
      ((hW.memLp_two_aeval_hermite q h).toLp (fun ω ↦ aeval (W h ω) (hermite q)))
      ((q : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
        ((hW.memLp_two_aeval_hermite (q - 1) h).toLp
          (fun ω ↦ aeval (W h ω) (hermite (q - 1))))) := by
  have he : Orthonormal ℝ (fun _ : Fin 1 ↦ h) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [Subsingleton.elim i j, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      real_inner_self_eq_norm_sq, hh, one_pow]
  let sqf : ℝ := Real.sqrt (q.factorial : ℝ)
  have hsqf_ne : sqf ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q))
  let g : (Fin 1 → ℝ) → ℝ := fun x ↦ sqf * hermitePiFun (fun _ : Fin 1 ↦ q) x
  have hg_adm : IsAdmissibleObservable g :=
    (isAdmissibleObservable_hermitePiFun (fun _ : Fin 1 ↦ q)).const_mul sqf
  have hg_val : ∀ x : Fin 1 → ℝ, g x = aeval (x 0) (hermite q) := fun x ↦ by
    dsimp only [g, sqf]; rw [hermitePiFun_apply, Fin.prod_univ_one, mul_div_cancel₀ _ hsqf_ne]
  have hcp_val : ∀ x : Fin 1 → ℝ, coordPartial 0 g x =
      (q : ℝ) * aeval (x 0) (hermite (q - 1)) := fun x ↦ by
    dsimp only [g]
    rw [coordPartial_mul_of_differentiableAt 0 (differentiableAt_const sqf)
      ((isAdmissibleObservable_hermitePiFun _).contDiff.differentiable (by simp) x),
      coordPartial_const, zero_mul, zero_add, coordPartial_hermitePiFun]
    rcases q with _ | k
    · simp
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)]
      have hupd : Function.update (fun _ : Fin 1 ↦ k + 1) 0 k = fun _ ↦ k := by
        ext i; rw [Subsingleton.elim i 0]; simp
      change sqf * (Real.sqrt ((k + 1 : ℕ) : ℝ) *
        hermitePiFun (Function.update (fun _ : Fin 1 ↦ k + 1) 0 k) x) =
        ((k + 1 : ℕ) : ℝ) * aeval (x 0) (hermite k)
      rw [hupd, hermitePiFun_apply, Fin.prod_univ_one]
      have hsq_succ : sqf = Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
        dsimp only [sqf]; rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      have hsqk_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
      rw [hsq_succ]
      calc (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ)) *
            (Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (aeval (x 0) (hermite k) / Real.sqrt (k.factorial : ℝ)))
          = (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
              (Real.sqrt (k.factorial : ℝ) *
                (aeval (x 0) (hermite k) / Real.sqrt (k.factorial : ℝ))) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * aeval (x 0) (hermite k) := by
            rw [Real.mul_self_sqrt (by positivity), mul_div_cancel₀ _ hsqk_ne]
  refine isCylindricalObservable_iff.mpr ⟨1, fun _ ↦ h, g, he, hg_adm, ?_, ?_⟩
  · filter_upwards [(hW.memLp_two_aeval_hermite q h).coeFn_toLp] with ω hω
    rw [hω, hg_val]
  · filter_upwards [Lp.coeFn_smul (q : ℝ)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
        ((hW.memLp_two_aeval_hermite (q - 1) h).toLp _)),
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).coeFn_compLp
        ((hW.memLp_two_aeval_hermite (q - 1) h).toLp _),
      (hW.memLp_two_aeval_hermite (q - 1) h).coeFn_toLp] with ω hsm hc hto
    rw [hsm, Pi.smul_apply, hc, hto, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Fin.sum_univ_one, hcp_val, mul_smul]

private lemma chaos_sobolev_and_dirichlet {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    [CompleteSpace H] (hW : IsIsonormalProcess W P) {q : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) :
    InIsonormalSobolev W P F ∧
      ∀ {G : Lp ℝ 2 P} {DG : Lp H 2 P}, HasIsonormalDeriv W P G DG →
        inner ℝ DG (isonormalDeriv W P F) = (q : ℝ) * inner ℝ G F := by
  let S : Set (Lp ℝ 2 P) :=
    { F₀ : Lp ℝ 2 P | ∃ h : H, ‖h‖ = 1 ∧ ⇑F₀ =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }
  have hgen : ∀ F₀ ∈ S, InIsonormalSobolev W P F₀ ∧
      ∀ {G : Lp ℝ 2 P} {DG : Lp H 2 P}, HasIsonormalDeriv W P G DG →
        inner ℝ DG (isonormalDeriv W P F₀) = (q : ℝ) * inner ℝ G F₀ := by
    rintro F₀ ⟨h, hh, hF₀⟩
    have hF₀_eq : F₀ = (hW.memLp_two_aeval_hermite q h).toLp
        (fun ω ↦ aeval (W h ω) (hermite q)) :=
      Lp.ext (hF₀.trans (hW.memLp_two_aeval_hermite q h).coeFn_toLp.symm)
    have hcyl := hW.isCylindricalObservable_hermite hh q
    rw [← hF₀_eq] at hcyl
    refine ⟨hcyl.hasIsonormalDeriv.inIsonormalSobolev, fun {G DG} hGD ↦ ?_⟩
    rw [hcyl.hasIsonormalDeriv.isonormalDeriv_eq hW]
    rcases q with _ | k
    · simp
    · have he : Orthonormal ℝ (fun _ : Fin 1 ↦ h) := by
        rw [orthonormal_iff_ite]; intro i j
        rw [Subsingleton.elim i j, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
          real_inner_self_eq_norm_sq, hh, one_pow]
      have hibp := hGD.integral_inner_cylindrical_eq hW he
        (isAdmissibleObservable_hermitePiFun (fun _ : Fin 1 ↦ k)) h
      have hsqk_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
      have hlhs_ibp : ∫ ω, inner ℝ (DG ω)
          (hermitePiFun (fun _ : Fin 1 ↦ k) (fun _ ↦ W h ω) • h) ∂P =
          (Real.sqrt (k.factorial : ℝ))⁻¹ *
            inner ℝ DG ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
              ((hW.memLp_two_aeval_hermite k h).toLp
                (fun ω ↦ aeval (W h ω) (hermite k)))) := by
        rw [L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).coeFn_compLp
          ((hW.memLp_two_aeval_hermite k h).toLp _),
          (hW.memLp_two_aeval_hermite k h).coeFn_toLp] with ω hc hto
        rw [hc, hto, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          hermitePiFun_apply, Fin.prod_univ_one, real_inner_smul_right, real_inner_smul_right,
          div_eq_mul_inv]
        ring
      have hrhs_ibp : ∫ ω, G ω * (W h ω * hermitePiFun (fun _ : Fin 1 ↦ k) (fun _ ↦ W h ω) -
          ∑ j : Fin 1, coordPartial j (hermitePiFun (fun _ : Fin 1 ↦ k)) (fun _ ↦ W h ω) *
            inner ℝ h h) ∂P =
          (Real.sqrt ((k + 1 : ℕ) : ℝ) / Real.sqrt ((k + 1).factorial : ℝ)) * inner ℝ G F₀ := by
        rw [L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hF₀] with ω hF₀ω
        rw [RCLike.inner_apply, conj_trivial, hF₀ω, Fin.sum_univ_one,
          real_inner_self_eq_norm_sq, hh, one_pow, mul_one]
        have hdiv := classicalSkorokhodDiv_single_hermitePiFun (0 : Fin 1)
          (fun _ : Fin 1 ↦ k) (fun _ ↦ W h ω)
        rw [classicalSkorokhodDiv_apply, Fin.sum_univ_one,
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hdiv
        have hupd : Function.update (fun _ : Fin 1 ↦ k) 0 (k + 1) = fun _ ↦ k + 1 := by
          ext i; rw [Subsingleton.elim i 0]; simp
        rw [hupd, hermitePiFun_apply, Fin.prod_univ_one] at hdiv
        simp only [Fin.isValue, ite_true] at hdiv
        have hdiv' : W h ω * hermitePiFun (fun _ : Fin 1 ↦ k) (fun _ ↦ W h ω) -
            coordPartial 0 (hermitePiFun (fun _ : Fin 1 ↦ k)) (fun _ ↦ W h ω) =
            Real.sqrt ((k + 1 : ℕ) : ℝ) *
              (aeval (W h ω) (hermite (k + 1)) / Real.sqrt ((k + 1).factorial : ℝ)) := by
          rw [hermitePiFun_apply, Fin.prod_univ_one] at hdiv
          rw [hermitePiFun_apply, Fin.prod_univ_one]; exact hdiv
        rw [hdiv']; ring
      rw [hlhs_ibp, hrhs_ibp] at hibp
      have hsq_rel : Real.sqrt ((k + 1).factorial : ℝ) =
          Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      rw [inner_smul_right]
      have hlin := congrArg (fun t ↦ ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) * t) hibp
      calc ((k + 1 : ℕ) : ℝ) *
            inner ℝ DG ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
              ((hW.memLp_two_aeval_hermite k h).toLp _))
          = ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) *
              ((Real.sqrt (k.factorial : ℝ))⁻¹ *
                inner ℝ DG ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
                  ((hW.memLp_two_aeval_hermite k h).toLp _))) := by
              rw [← mul_assoc, mul_assoc (((k + 1 : ℕ) : ℝ)), mul_inv_cancel₀ hsqk_ne, mul_one]
        _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) *
              ((Real.sqrt ((k + 1 : ℕ) : ℝ) / Real.sqrt ((k + 1).factorial : ℝ)) *
                inner ℝ G F₀) := hlin
        _ = ((k + 1 : ℕ) : ℝ) * inner ℝ G F₀ := by rw [hsq_rel]; field_simp [hsqk_ne]
  have hspan : ∀ F₁ ∈ Submodule.span ℝ S, InIsonormalSobolev W P F₁ ∧
      ∀ {G : Lp ℝ 2 P} {DG : Lp H 2 P}, HasIsonormalDeriv W P G DG →
        inner ℝ DG (isonormalDeriv W P F₁) = (q : ℝ) * inner ℝ G F₁ := fun F₁ hF₁ ↦ by
    refine Submodule.span_induction (fun x hx ↦ hgen x hx)
      ⟨HasIsonormalDeriv.zero.inIsonormalSobolev, fun _ ↦ by
        rw [isonormalDeriv_zero hW, inner_zero_right, inner_zero_right, mul_zero]⟩
      (fun x y _ _ hx hy ↦ ⟨(hx.1.hasIsonormalDeriv.add hy.1.hasIsonormalDeriv).inIsonormalSobolev,
        fun hGD ↦ by
          rw [isonormalDeriv_add hW hx.1 hy.1, inner_add_right, hx.2 hGD, hy.2 hGD,
            inner_add_right, mul_add]⟩)
      (fun c x _ hx ↦ ⟨(hx.1.hasIsonormalDeriv.smul c).inIsonormalSobolev, fun hGD ↦ by
        rw [isonormalDeriv_smul hW, inner_smul_right, hx.2 hGD, inner_smul_right]; ring⟩) hF₁
  have hnorm_span : ∀ F₁ ∈ Submodule.span ℝ S,
      ‖isonormalDeriv W P F₁‖ = Real.sqrt (q : ℝ) * ‖F₁‖ := fun F₁ hF₁ ↦ by
    have hsq : ‖isonormalDeriv W P F₁‖ ^ 2 = (q : ℝ) * ‖F₁‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact (hspan F₁ hF₁).2 (hspan F₁ hF₁).1.hasIsonormalDeriv
    calc ‖isonormalDeriv W P F₁‖ = Real.sqrt (‖isonormalDeriv W P F₁‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((q : ℝ) * ‖F₁‖ ^ 2) := by rw [hsq]
      _ = Real.sqrt (q : ℝ) * ‖F₁‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq (norm_nonneg _)]
  rw [isonormalWienerChaos_def] at hF
  obtain ⟨Fn, hFn_mem, htFn⟩ := mem_closure_iff_seq_limit.mp hF
  have hcauchy_DF : CauchySeq (fun n ↦ isonormalDeriv W P (Fn n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htFn.cauchySeq
      (ε / (Real.sqrt (q : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← isonormalDeriv_sub hW (hspan _ (hFn_mem m)).1 (hspan _ (hFn_mem n)).1,
      hnorm_span _ ((Submodule.span ℝ S).sub_mem (hFn_mem m) (hFn_mem n))]
    have hdist : ‖Fn m - Fn n‖ < ε / (Real.sqrt (q : ℝ) + 1) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc Real.sqrt (q : ℝ) * ‖Fn m - Fn n‖
        ≤ (Real.sqrt (q : ℝ) + 1) * ‖Fn m - Fn n‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Real.sqrt (q : ℝ) + 1) * (ε / (Real.sqrt (q : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨DF, htDF⟩ := cauchySeq_tendsto_of_complete hcauchy_DF
  have hFDF : HasIsonormalDeriv W P F DF :=
    HasIsonormalDeriv.of_tendsto (fun n ↦ (hspan _ (hFn_mem n)).1.hasIsonormalDeriv) htFn htDF
  refine ⟨hFDF.inIsonormalSobolev, fun {G DG} hGD ↦ ?_⟩
  rw [hFDF.isonormalDeriv_eq hW]
  have hlim_l : Tendsto (fun n ↦ inner ℝ DG (isonormalDeriv W P (Fn n))) atTop
      (𝓝 (inner ℝ DG DF)) := ((innerSL ℝ DG).continuous.tendsto DF).comp htDF
  have hlim_r : Tendsto (fun n ↦ (q : ℝ) * inner ℝ G (Fn n)) atTop
      (𝓝 ((q : ℝ) * inner ℝ G F)) :=
    (((innerSL ℝ G).continuous.tendsto F).comp htFn).const_mul (q : ℝ)
  exact tendsto_nhds_unique hlim_l (hlim_r.congr fun n ↦ ((hspan _ (hFn_mem n)).2 hGD).symm)

/-- Every element `F ∈ isonormalWienerChaos W P q` over a complete real Hilbert space `H` lies in
`InIsonormalSobolev W P`. -/
theorem IsIsonormalProcess.inIsonormalSobolev_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} [CompleteSpace H] (hW : IsIsonormalProcess W P)
    {q : ℕ} {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q) :
    InIsonormalSobolev W P F :=
  (chaos_sobolev_and_dirichlet hW hF).1

/-- **Wiener-chaos Dirichlet eigenfunction identity**: for any `F ∈ isonormalWienerChaos W P q` and
any `HasIsonormalDeriv W P G DG`, `⟪DG, isonormalDeriv W P F⟫ = q * ⟪G, F⟫`. -/
theorem IsIsonormalProcess.inner_isonormalDeriv_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} [CompleteSpace H] (hW : IsIsonormalProcess W P)
    {q : ℕ} {F G : Lp ℝ 2 P} {DG : Lp H 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hGD : HasIsonormalDeriv W P G DG) :
    inner ℝ DG (isonormalDeriv W P F) = (q : ℝ) * inner ℝ G F :=
  (chaos_sobolev_and_dirichlet hW hF).2 hGD

/-- Four-moment Malliavin–Sobolev regularity `InIsonormalSobolevFour W P F`: membership in
`InIsonormalSobolev W P` together with `4`-integrability of `F` and `isonormalDeriv W P F`. -/
def InIsonormalSobolevFour (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) : Prop :=
  InIsonormalSobolev W P F ∧ MemLp F 4 P ∧ MemLp (isonormalDeriv W P F) 4 P

/-- Definitional characterization of `ProbabilityTheory.InIsonormalSobolevFour`. -/
@[grind =]
theorem inIsonormalSobolevFour_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {F : Lp ℝ 2 P} :
    InIsonormalSobolevFour W P F ↔
      InIsonormalSobolev W P F ∧ MemLp F 4 P ∧ MemLp (isonormalDeriv W P F) 4 P :=
  Iff.rfl

end ChainRuleAndSobolev

end ProbabilityTheory
