/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Smooth parameter dependence of a fixed interval integral

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the smooth axis
reparametrizations in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of Lemma 2.3, lines 265–267. DAG node: `G09B_SmoothFixedIntervalIntegral`.

This is the general Banach-valued integration step used by the explicit axis factors
and logarithmic primitives. All regularity assumptions are local to an open set
containing the full parameter/time cylinder. Finite orders, infinite smoothness and
the first derivative formula all use the original parameter domain.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Hilbert16.SmoothFixedIntervalIntegral

/-- Integrating over the fixed unit interval preserves parameter regularity.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; agent-written analytic details for
the authorized corrected forward-passage route in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09B_SmoothFixedIntervalIntegral`.

The three clauses respectively assert all finite orders, infinite smoothness, and
the C¹ derivative formula with integrability of the operator-valued integrand.
The last equality identifies the parameter-fiber differential with the joint
differential composed with the first-coordinate injection. All integrals use real
volume. No condition on the total extension outside Ω is needed.

Proof:
1. Fix p₀∈U. Apply generalized_tube_lemma to the compact sets {p₀} and [0,1]
   inside Ω to obtain open V₀,T with p₀∈V₀, [0,1]⊆T and V₀×T⊆Ω.
   Choose ε>0 with ball(p₀,ε)⊆V₀∩U, put δ=ε/2, K=closedBall(p₀,δ),
   and S=ball(p₀,δ). Then S is a neighborhood of p₀, K⊆V₀∩U, and
   K×[0,1]⊆Ω is compact. The instance FiniteDimensional.proper_real and
   isCompact_closedBall supply compactness for the arbitrary finite-dimensional Q.
2. For any map g continuous on Ω, each time fiber with parameter in V₀∩U is
   continuous on [0,1]. ContinuousOn.intervalIntegrable_of_Icc gives its interval
   integrability, and IntervalIntegrable.aestronglyMeasurable_restrict_uIoc gives
   AE strong measurability for volume restricted to (0,1]. Apply this also to
   continuous-linear-map-valued g and to constant real dominating functions.
   No separability of the whole Banach codomain or global measurability is used.
3. For C⁰ input, IsCompact.exists_bound_of_continuousOn bounds ‖f‖ on K×[0,1]
   by some nonnegative C₀. Thus the constant bound holds for every p∈S and
   t∈[0,1]. Step 2 gives eventual restricted measurability and integrability of
   the constant bound. For each t∈[0,1], openness of Ω and joint continuity
   give ordinary continuity of the parameter slice at p₀. These pointwise time
   facts imply the required AE assertions on (0,1]. Apply
   intervalIntegral.continuousAt_of_dominated_interval to obtain continuity of
   J(p)=∫₀¹ f(p,t) dt at p₀. For every p₀∈U this proves C⁰ regularity on U.
4. For C¹ input let L(z)=(fderiv ℝ f z).comp i, where i(v)=(v,0).
   ContDiffOn.fderiv_of_isOpen and ContDiffOn.clm_comp make L continuous on Ω.
   At (p,t)∈Ω, f is differentiable in the ordinary ambient sense. The affine
   map q↦(q,t) has derivative i, so HasFDerivAt.comp gives derivative L(p,t)
   for q↦f(q,t) at p. Uniqueness gives the last equality in the statement.
   The operator space Q→L[ℝ]B is complete since B is complete.
5. Bound ‖L‖ on K×[0,1] by C₁≥0. Apply
   intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le with S and
   constant bound C₁. Its seven premises are: S is a neighborhood; eventual
   restricted measurability of f from step 2; integrability of f(p₀,·) from
   step 2; restricted measurability of L(p₀,·) from step 2; the bound on L
   for every p∈S and t∈(0,1]; integrability of the constant bound; and the
   slice HasFDerivAt assertion from step 4 for all those p,t. Pointwise time
   bounds and derivatives imply the required AE assertions. The result gives
   HasFDerivAt J (∫₀¹ L(p₀,t) dt) p₀. Separately, step 2 makes L(p₀,·)
   interval integrable. The equality in step 4, on the entire [0,1], transfers
   both integrability and the integral formula to the parameter-fiber fderiv.
6. Induct on n, with the claim generalized over every real Banach codomain B
   and every allowed f,U,Ω. Step 3 is the base. For C^(n+1) input, step 5
   gives differentiability of J on U. ContDiffOn.fderiv_of_isOpen followed by
   ContDiffOn.clm_comp makes L a C^n map on Ω. Apply the induction hypothesis
   with Banach codomain Q→L[ℝ]B to obtain C^n regularity of ∫₀¹ L(p,t) dt
   on the same U. Step 5 identifies this function with fderiv ℝ J on U.
   Transfer regularity by equality on U and use
   contDiffOn_succ_iff_fderiv_of_isOpen to conclude C^(n+1). The analytic
   side condition in that criterion is vacuous for finite natural n.
7. If f is C∞, contDiffOn_infty supplies every finite order. Step 6 proves
   every finite order of J on the original U, and contDiffOn_infty gives C∞
   there. The local compact sets were only proof devices at individual points;
   no intersection of shrinking domains is needed. Step 5 independently gives
   the stated C¹ integrability and derivative conclusions.

Empty U and zero-dimensional Q are allowed; B may be infinite-dimensional and
nonseparable. For f(p,t)=b₀ the integral is b₀ and the parameter differential is
zero. For real parameters, f(p,t)=(t*p) • b₀ gives J(p)=(p/2) • b₀, checking
the choice of differentiated variable. The C⁰ example f(p,t)=|p| • b₀ shows why
the derivative conclusion has its own C¹ premise. No bound uniform over U is asserted.
-/
theorem smooth_fixed_interval_integral
    {Q B : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (U : Set Q) (Ω : Set (Q × ℝ)) (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hUΩ : U ×ˢ Icc (0 : ℝ) 1 ⊆ Ω) (f : Q × ℝ → B) :
    (∀ n : ℕ, ContDiffOn ℝ n f Ω →
      ContDiffOn ℝ n (fun p ↦ ∫ t in (0 : ℝ)..1, f (p, t)) U) ∧
    (ContDiffOn ℝ ∞ f Ω →
      ContDiffOn ℝ ∞ (fun p ↦ ∫ t in (0 : ℝ)..1, f (p, t)) U) ∧
    (ContDiffOn ℝ 1 f Ω → ∀ p ∈ U,
      IntervalIntegrable (fun t ↦ fderiv ℝ (fun q ↦ f (q, t)) p) volume 0 1 ∧
      HasFDerivAt (fun q ↦ ∫ t in (0 : ℝ)..1, f (q, t))
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun q ↦ f (q, t)) p) p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun q ↦ f (q, t)) p =
        (fderiv ℝ f (p, t)).comp (ContinuousLinearMap.inl ℝ Q ℝ))) := by
  -- The original Type* binders name the universes of Q and B as u_1 and u_2.
  -- The cylinder hypothesis lets us choose compact parameter balls directly inside U.
  have htime {E : Type (max u_1 u_2)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Q × ℝ → E) (hg : ContinuousOn g Ω) {p : Q} (hp : p ∈ U) :
      IntervalIntegrable (fun t ↦ g (p, t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ hUΩ ⟨hp, ht⟩)
  have hbound {E : Type (max u_1 u_2)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Q × ℝ → E) (hg : ContinuousOn g Ω) {p : Q} (hp : p ∈ U) :
      ∃ K : Set Q, K ∈ nhds p ∧ K ⊆ U ∧
        ∃ C : ℝ, ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ‖g (q, t)‖ ≤ C := by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    have hKU : Metric.closedBall p (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hrU
    have hcomp := (isCompact_closedBall p (r / 2)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hg.mono (fun z hz ↦ hUΩ ⟨hKU hz.1, hz.2⟩))
    exact ⟨Metric.closedBall p (r / 2), Metric.closedBall_mem_nhds _ (by positivity),
      hKU, C, fun q hq t ht ↦ hC (q, t) ⟨hq, ht⟩⟩
  have hI : ∀ {t : ℝ}, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  have hcontinuous {E : Type (max u_1 u_2)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Q × ℝ → E) (hg : ContinuousOn g Ω) :
      ContinuousOn (fun p ↦ ∫ t in (0 : ℝ)..1, g (p, t)) U := by
    intro p hp
    obtain ⟨K, hK, hKU, C, hC⟩ := hbound g hg hp
    apply ContinuousAt.continuousWithinAt
    apply intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ C)
    · exact Filter.Eventually.mono hK fun q hq ↦
        (htime g hg (hKU hq)).aestronglyMeasurable_restrict_uIoc
    · exact Filter.Eventually.mono hK fun q hq ↦
        Filter.Eventually.of_forall fun t ht ↦ hC q hq t (hI ht)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t ht ↦
        (hg.continuousAt (hΩ.mem_nhds (hUΩ ⟨hp, hI ht⟩))).comp
          (continuous_id.prodMk continuous_const).continuousAt
  have hderivative {E : Type (max u_1 u_2)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (g : Q × ℝ → E) (hg : ContDiffOn ℝ 1 g Ω) :
      ∀ p ∈ U,
        IntervalIntegrable
          (fun t ↦ (fderiv ℝ g (p, t)).comp (ContinuousLinearMap.inl ℝ Q ℝ)) volume 0 1 ∧
        HasFDerivAt (fun q ↦ ∫ t in (0 : ℝ)..1, g (q, t))
          (∫ t in (0 : ℝ)..1,
            (fderiv ℝ g (p, t)).comp (ContinuousLinearMap.inl ℝ Q ℝ)) p ∧
        ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun q ↦ g (q, t)) p =
          (fderiv ℝ g (p, t)).comp (ContinuousLinearMap.inl ℝ Q ℝ) := by
    let L : Q × ℝ → Q →L[ℝ] E := fun z ↦
      (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ Q ℝ)
    have hL : ContinuousOn L Ω :=
      ((hg.fderiv_of_isOpen hΩ (show (0 : ℕ∞ω) + 1 ≤ 1 by norm_num)).clm_comp
        contDiffOn_const).continuousOn
    have hd : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (fun q ↦ g (q, t)) (L (q, t)) q := by
      intro q hq t ht
      exact ((hg.contDiffAt (hΩ.mem_nhds (hUΩ ⟨hq, ht⟩))).differentiableAt
        (by norm_num)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q t)
    intro p hp
    obtain ⟨K, hK, hKU, C, hC⟩ := hbound L hL hp
    refine ⟨htime L hL hp, ?_, fun t ht ↦ (hd p hp t ht).fderiv⟩
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun q t ↦ L (q, t)) (bound := fun _ ↦ C) hK
    · exact Filter.Eventually.mono hK fun q hq ↦
        (htime g hg.continuousOn (hKU hq)).aestronglyMeasurable_restrict_uIoc
    · exact htime g hg.continuousOn hp
    · exact (htime L hL hp).aestronglyMeasurable_restrict_uIoc
    · exact Filter.Eventually.of_forall fun t ht q hq ↦ hC q hq t (hI ht)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t ht q hq ↦ hd q (hKU hq) t (hI ht)
  -- This universe is closed under forming Q →L[ℝ] E, so induction applies to derivatives.
  have hfinite : ∀ (n : ℕ) {E : Type (max u_1 u_2)} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (g : Q × ℝ → E), ContDiffOn ℝ n g Ω →
      ContDiffOn ℝ n (fun p ↦ ∫ t in (0 : ℝ)..1, g (p, t)) U := by
    intro n
    induction n with
    | zero =>
      intro E _ _ _ g hg
      exact contDiffOn_zero.mpr (hcontinuous g hg.continuousOn)
    | succ n ih =>
      intro E _ _ _ g hg
      have hg1 : ContDiffOn ℝ 1 g Ω := hg.of_le (by exact_mod_cast Nat.succ_pos n)
      let L : Q × ℝ → Q →L[ℝ] E := fun z ↦
        (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ Q ℝ)
      have hL : ContDiffOn ℝ n L Ω :=
        (hg.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
      have hJL := ih L hL
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨?_, by simp, ?_⟩
      · exact fun p hp ↦ (hderivative g hg1 p hp).2.1.differentiableAt.differentiableWithinAt
      · exact hJL.congr fun p hp ↦ (hderivative g hg1 p hp).2.1.fderiv
  -- Lift only the codomain to remove the universe restriction of the local induction.
  have hfiniteB : ∀ n : ℕ, ContDiffOn ℝ n f Ω →
      ContDiffOn ℝ n (fun p ↦ ∫ t in (0 : ℝ)..1, f (p, t)) U := by
    intro n hf
    let e : ULift.{u_1} B ≃L[ℝ] B := ContinuousLinearEquiv.ulift
    have hh := hfinite n (e.symm ∘ f) (e.symm.contDiff.comp_contDiffOn hf)
    have hh' := e.contDiff.comp_contDiffOn hh
    convert hh' using 1
    funext p
    exact ((LinearIsometryEquiv.ulift ℝ B : ULift.{u_1} B ≃ₗᵢ[ℝ] B).toLinearIsometry
      ).intervalIntegral_comp_comm (fun t ↦ e.symm (f (p, t)))
  refine ⟨hfiniteB, ?_, ?_⟩
  · intro hf
    exact contDiffOn_infty.mpr fun n ↦ hfiniteB n (contDiffOn_infty.mp hf n)
  · intro hf p hp
    let L : Q × ℝ → Q →L[ℝ] B := fun z ↦
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ Q ℝ)
    have hL : ContinuousOn L Ω :=
      ((hf.fderiv_of_isOpen hΩ (show (0 : ℕ∞ω) + 1 ≤ 1 by norm_num)).clm_comp
        contDiffOn_const).continuousOn
    have hft : ∀ q ∈ U, IntervalIntegrable (fun t ↦ f (q, t)) volume 0 1 := by
      intro q hq
      exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ hUΩ ⟨hq, ht⟩))
    have hs : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (fun q ↦ f (q, t)) (L (q, t)) q := by
      intro q hq t ht
      exact ((hf.contDiffAt (hΩ.mem_nhds (hUΩ ⟨hq, ht⟩))).differentiableAt
        (by norm_num)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q t)
    have he := fun t ht ↦ (hs p hp t ht).fderiv
    have hi := htime L hL hp
    obtain ⟨K, hK, hKU, C, hC⟩ := hbound L hL hp
    have hd : HasFDerivAt (fun q ↦ ∫ t in (0 : ℝ)..1, f (q, t))
        (∫ t in (0 : ℝ)..1, L (p, t)) p := by
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := fun q t ↦ L (q, t)) (bound := fun _ ↦ C) hK
      · exact Filter.Eventually.mono hK fun q hq ↦
          (hft q (hKU hq)).aestronglyMeasurable_restrict_uIoc
      · exact hft p hp
      · exact hi.aestronglyMeasurable_restrict_uIoc
      · exact Filter.Eventually.of_forall fun t ht q hq ↦ hC q hq t (hI ht)
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun t ht q hq ↦ hs q (hKU hq) t (hI ht)
    have hei : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun q ↦ f (q, t)) p) =
        ∫ t in (0 : ℝ)..1,
          (fderiv ℝ f (p, t)).comp (ContinuousLinearMap.inl ℝ Q ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact he t (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)
    refine ⟨hi.congr (fun t ht ↦ (he t (hI ht)).symm), ?_, he⟩
    rw [hei]
    exact hd

end Hilbert16.SmoothFixedIntervalIntegral
