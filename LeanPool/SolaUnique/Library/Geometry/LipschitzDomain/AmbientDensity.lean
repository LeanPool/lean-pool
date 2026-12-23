/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import LeanPool.SolaUnique.Library.Common.Sobolev.MollifierSequence
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Ambient smooth approximation on a bounded Lipschitz domain

For `w ∈ W^{1,r}(Ω)`, `1 ≤ r < ∞`, on a bounded Lipschitz open set, `exists_ambient_smooth_approx`
gives smooth compactly supported `φ j` on `ℝⁿ` whose graph elements converge in `W^{1,r}(ℝⁿ)` to an
extension `wExt` of `w`, whose restrictions converge to `w` in `W^{1,r}(Ω)`, and which keep every
essential amplitude bound `|w| ≤ b` of `w` everywhere.

Route: `wExt = Eop w` with the extension operator of `exists_reflection_extension`; its value,
cut off to the compact set `K` outside which it vanishes a.e., is mollified by the normalized bump
`ρ_j` of radius `1 / (j + 1)`. The mollification is smooth with compact support, its derivative is
the mollification of the weak gradient (`fderiv_mollifyAtLevel`, with `X9_weak_whole`), the
mollifications converge in `Lʳ(ℝⁿ)` (`eventually_eLpNorm_mollifyAtLevel_sub_le`, `X9_grad_err`),
and a
probability kernel keeps the amplitude bound that the extension inherits from `w`
`X9_abs_conv_le`. The gradient of `wExt` restricts to that of `w` on `Ω` by uniqueness of weak
gradients (`weakGradient_ae_eq`, in `X9_restrict_grad`).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace PLaplace

section X9Helpers

open Set Metric ContinuousLinearMap
open scoped ENNReal Convolution

variable {n : ℕ}

/-- The mollification `ρ_k ⋆ v`. -/
noncomputable def X9_conv (k : ℕ) (v : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ := mollifyAtLevel k v

/-- On `⊤ : Opens`, the restricted measure is Lebesgue measure: a.e. equalities transfer. -/
theorem X9_ae_eq_top {E : Type*} {f g : (Fin n → ℝ) → E}
    (h : f =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))] g) :
    f =ᵐ[volume] g := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

theorem X9_ae_eq_top' {E : Type*} {f g : (Fin n → ℝ) → E} (h : f =ᵐ[volume] g) :
    f =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))] g := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

theorem X9_memLp_top {E : Type*} [NormedAddCommGroup E] {f : (Fin n → ℝ) → E} {p : ℝ≥0∞}
    (h : MemLp f p
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))) :
    MemLp f p volume := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

theorem X9_eLpNorm_top {E : Type*} [NormedAddCommGroup E] (f : (Fin n → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm f p
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) =
      eLpNorm f p volume := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

theorem X9_aestronglyMeasurable_top {E : Type*} [NormedAddCommGroup E] {f : (Fin n → ℝ) → E}
    (h : AEStronglyMeasurable f
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))) :
    AEStronglyMeasurable f volume := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h

theorem X9_integral_top (f : (Fin n → ℝ) → ℝ) :
    ∫ x in ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)), f x = ∫ x, f x := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- A mollification with the probability kernel `ρ_k` keeps an a.e. amplitude bound,
everywhere. -/
theorem X9_abs_conv_le (k : ℕ) {v : (Fin n → ℝ) → ℝ} {b : ℝ}
    (hv : ∀ᵐ t ∂volume, |v t| ≤ b) (x : Fin n → ℝ) : |X9_conv k v x| ≤ b := by
  have hint : Integrable (fun t => mollifierAtLevel n k (x - t) * b) volume :=
    ((integrable_mollifierAtLevel k).comp_sub_left x).mul_const b
  have h := norm_integral_le_of_norm_le hint (μ := volume)
    (f := fun t => mollifierAtLevel n k (x - t) • v t) (by
      filter_upwards [hv] with t ht
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg (mollifierAtLevel_nonneg k _)]
      exact mul_le_mul_of_nonneg_left ht (mollifierAtLevel_nonneg k _))
  rw [integral_mul_const, integral_sub_left_eq_self (mollifierAtLevel n k) volume x,
    integral_mollifierAtLevel, one_mul] at h
  change |(mollifierAtLevel n k ⋆[lsmul ℝ ℝ, volume] v) x| ≤ b
  rw [convolution_lsmul_swap, ← Real.norm_eq_abs]
  exact h

/-- Convergence in `Lᵖ` from eventual smallness of the `eLpNorm` of representatives of the
differences. -/
theorem X9_tendsto_Lp {E : Type*} [NormedAddCommGroup E] {μ : Measure (Fin n → ℝ)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → Lp E p μ} {b : Lp E p μ}
    {F : ℕ → (Fin n → ℝ) → E} (hF : ∀ j, ⇑(a j - b) =ᵐ[μ] F j)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, eLpNorm (F j) p μ ≤ ENNReal.ofReal η) :
    Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Lp.norm_def,
    eLpNorm_congr_ae (hF j)]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hj).trans_lt (half_lt_self hε)

/-- The graph element of a smooth compactly supported function on an open set. -/
theorem X9_graph (Ω' : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) [Fact (1 ≤ r)]
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ s : SobolevSpace Ω' r, s.value =ᵐ[volume.restrict (Ω' : Set (Fin n → ℝ))] f ∧
      ∀ᵐ x ∂(volume.restrict (Ω' : Set (Fin n → ℝ))),
        s.grad x = WithLp.toLp 2 (fun i => fderiv ℝ f x (Pi.single i 1)) := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n),
      F = fun x => WithLp.toLp 2 (fun i => fderiv ℝ f x (Pi.single i 1)) := ⟨_, rfl⟩
  have hFC : Continuous F := by
    rw [hF]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hFc : HasCompactSupport F := by
    refine (hfc.fderiv (𝕜 := ℝ)).mono' fun x hx => subset_tsupport _ ?_
    intro h
    apply hx
    rw [hF]
    simp [h]
    rfl
  have hfp : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω' : Set (Fin n → ℝ))) :=
    (hf.continuous.memLp_of_hasCompactSupport (μ := volume) hfc).restrict _
  have hFp : MemLp F (ENNReal.ofReal r) (volume.restrict (Ω' : Set (Fin n → ℝ))) :=
    (hFC.memLp_of_hasCompactSupport (μ := volume) hFc).restrict _
  have hW : HasWeakGradient Ω' ⇑(hfp.toLp f) (fun x i => (hFp.toLp F) x i) := by
    refine hasWeakGradient_congr_components hfp.coeFn_toLp.symm (fun i => ?_)
      (hasWeakGradient_of_contDiffOn hf.contDiffOn)
    filter_upwards [hFp.coeFn_toLp] with x hx
    rw [hx, hF]
  refine ⟨⟨WithLp.toLp (ENNReal.ofReal r) (hfp.toLp f, hFp.toLp F), hW⟩, hfp.coeFn_toLp, ?_⟩
  filter_upwards [hFp.coeFn_toLp] with x hx
  exact hx.trans (congrFun hF x)

/-- The whole-space weak derivatives of a modification of the value of `wExt ∈ W^{1,r}(ℝⁿ)`. -/
theorem X9_weak_whole {r : ℝ} [Fact (1 ≤ r)]
    (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r) {V : (Fin n → ℝ) → ℝ}
    (hUV : (⇑wExt.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] V) (i : Fin n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, V x * fderiv ℝ ψ x (Pi.single i 1) = -∫ x, wExt.grad x i * ψ x := by
  have hw2 : HasWeakGradient ⊤ (⇑wExt.value) (fun x i => wExt.grad x i) := wExt.2
  obtain ⟨-, -, h⟩ := hw2 i ψ hψ hψc (by simp)
  rw [X9_integral_top, X9_integral_top] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hUV] with x hx
  rw [hx]

/-- The test identity giving that the gradient of the extension restricts to that of `w`. -/
theorem X9_restrict_test {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
    {V : (Fin n → ℝ) → ℝ}
    (hEv : wExt.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value)
    (hUV : (⇑wExt.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] V) (i : Fin n)
    (ψ : (Fin n → ℝ) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∫ x in (Ω : Set (Fin n → ℝ)), wExt.grad x i * ψ x =
      ∫ x in (Ω : Set (Fin n → ℝ)), w.grad x i * ψ x := by
  have hw1 : HasWeakGradient Ω (⇑w.value) (fun x i => w.grad x i) := w.2
  obtain ⟨-, -, h1⟩ := hw1 i ψ hψ hψc hψΩ
  have hψ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψΩ h)
  have hdψ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → fderiv ℝ ψ x (Pi.single i 1) = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport
      (f := fun x => fderiv ℝ ψ x (Pi.single i 1))
      fun h => hx (hψΩ (tsupport_directionalDerivative_subset ψ _ h))
  have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), wExt.grad x i * ψ x = ∫ x, wExt.grad x i * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hψ0 x hx]
  have e2 : ∫ x, V x * fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in (Ω : Set (Fin n → ℝ)), V x * fderiv ℝ ψ x (Pi.single i 1) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hdψ0 x hx]).symm
  have e3 : ∫ x in (Ω : Set (Fin n → ℝ)), V x * fderiv ℝ ψ x (Pi.single i 1) =
      ∫ x in (Ω : Set (Fin n → ℝ)), w.value x * fderiv ℝ ψ x (Pi.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hEv, ae_restrict_of_ae hUV] with x hx hx'
    rw [← hx', hx]
  rw [e1, ← neg_neg (∫ x, wExt.grad x i * ψ x), ← X9_weak_whole wExt hUV i ψ hψ hψc, e2, e3,
    h1, neg_neg]

/-- The gradient of the extension restricts to that of `w` on `Ω`. -/
theorem X9_restrict_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
    {V : (Fin n → ℝ) → ℝ}
    (hEv : wExt.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value)
    (hUV : (⇑wExt.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] V) :
    (⇑wExt.grad : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑w.grad := by
  have hr : 1 ≤ r := Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hGp : ∀ i, MemLp (fun x => wExt.grad x i) (ENNReal.ofReal r) volume := fun i =>
    X9_memLp_top ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp wExt.grad))
  have hwg : ∀ i, MemLp (fun x => w.grad x i) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp w.grad)
  have h := weakGradient_ae_eq (Ω := Ω) (G := fun x i => wExt.grad x i)
    (H := fun x i => w.grad x i)
    (fun i => ((hGp i).locallyIntegrable hp1).locallyIntegrableOn _)
    (fun i => IntegrableOn.locallyIntegrableOn (MemLp.integrable hp1 (hwg i)))
    (fun i ψ hψ hψc hψΩ => X9_restrict_test w wExt hEv hUV i ψ hψ hψc hψΩ)
  filter_upwards [h] with x hx
  exact PiLp.ext fun i => congrFun hx i

/-- The gradient error of the mollifications in `Lʳ(ℝⁿ; ℝⁿ)`. -/
theorem X9_grad_err {r : ℝ} [Fact (1 ≤ r)]
    (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r) {V : (Fin n → ℝ) → ℝ}
    (hVl : LocallyIntegrable V volume) (hUV : (⇑wExt.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] V)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, eLpNorm (fun x => WithLp.toLp 2
        (fun i => fderiv ℝ (X9_conv j V) x (Pi.single i 1)) - wExt.grad x)
      (ENNReal.ofReal r) volume ≤ ENNReal.ofReal η := by
  have hr : 1 ≤ r := Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hGm : ∀ i, StronglyMeasurable (fun x => wExt.grad x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable wExt.grad)
  have hGp : ∀ i, MemLp (fun x => wExt.grad x i) (ENNReal.ofReal r) volume := fun i =>
    X9_memLp_top ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp wExt.grad))
  have hη' : 0 < η / (n + 1) := by positivity
  filter_upwards [eventually_all.mpr fun i =>
    eventually_eLpNorm_mollifyAtLevel_sub_le hr (hGm i) (hGp i) hη'] with j hj
  have hmeas : AEStronglyMeasurable (fun x => WithLp.toLp 2
      (fun i => fderiv ℝ (X9_conv j V) x (Pi.single i 1)) - wExt.grad x) volume := by
    refine AEStronglyMeasurable.sub ?_
      (X9_aestronglyMeasurable_top (Lp.aestronglyMeasurable wExt.grad))
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      ((contDiff_mollifyAtLevel j hVl).continuous_fderiv (by simp)).clm_apply
        continuous_const)).aestronglyMeasurable
  refine (eLpNorm_euclidean_le_sum hp1 hmeas).trans ?_
  calc _ = ∑ i, eLpNorm (X9_conv j (fun x => wExt.grad x i) - fun x => wExt.grad x i)
        (ENNReal.ofReal r) volume := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        ext x
        rw [PiLp.sub_apply, PiLp.toLp_apply, Pi.sub_apply]
        simp only [X9_conv]
        rw [fderiv_mollifyAtLevel (H := fun x => wExt.grad x i) j hVl i (X9_weak_whole wExt hUV
            i) x]
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (η / (n + 1)) := Finset.sum_le_sum fun i _ => hj i
    _ = ENNReal.ofReal (n * (η / (n + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The assembly: the target `exists_ambient_smooth_approx`. -/
theorem X9_main (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ)
      (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (s : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (t : ℕ → SobolevSpace Ω r),
      (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        (s j).value =ᵐ[volume] φ j ∧
        (fun x => WithLp.ofLp ((s j).grad x)) =ᵐ[volume]
          (fun x i => fderiv ℝ (φ j) x (Pi.single i 1)) ∧
        (t j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j ∧
        (fun x => WithLp.ofLp ((t j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
      wExt.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      Tendsto s atTop (𝓝 wExt) ∧ Tendsto t atTop (𝓝 w) ∧
      ∀ b : ℝ, 0 ≤ b → (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |w.value x| ≤ b) →
        ∀ j x, |φ j x| ≤ b := by
  have hr : 1 ≤ r := Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  obtain ⟨Eop, K, hK, hE⟩ := exists_reflection_extension Ω hb hΩ r
  obtain ⟨hEv, hEK, -, hEab, -, -⟩ := hE w
  generalize Eop w = wExt at hEv hEK hEab
  -- the value of the extension, cut off to `K`
  obtain ⟨V, hVdef⟩ : ∃ V : (Fin n → ℝ) → ℝ, V = K.indicator ⇑wExt.value := ⟨_, rfl⟩
  have hUV : (⇑wExt.value : (Fin n → ℝ) → ℝ) =ᵐ[volume] V := by
    filter_upwards [hEK] with x hx
    rw [hVdef]
    by_cases h : x ∈ K
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hx h]
  have hVm : StronglyMeasurable V := by
    rw [hVdef]
    exact (Lp.stronglyMeasurable wExt.value).indicator hK.isClosed.measurableSet
  have hVp : MemLp V (ENNReal.ofReal r) volume :=
    (X9_memLp_top (Lp.memLp wExt.value)).ae_eq hUV
  have hVl : LocallyIntegrable V volume := hVp.locallyIntegrable hp1
  have hVc : HasCompactSupport V := HasCompactSupport.intro hK fun x hx => by
    rw [hVdef]
    exact Set.indicator_of_notMem hx _
  -- the mollifications and their graph elements
  have hφC : ∀ j, ContDiff ℝ ∞ (X9_conv j V) := fun j => contDiff_mollifyAtLevel j hVl
  have hφc : ∀ j, HasCompactSupport (X9_conv j V) := fun j => by
    unfold X9_conv
    exact (hasCompactSupport_mollifierAtLevel j).convolution (lsmul ℝ ℝ) hVc
  choose s hsv hsg using fun j => X9_graph ⊤ r (hφC j) (hφc j)
  choose t htv htg using fun j => X9_graph Ω r (hφC j) (hφc j)
  have hgradΩ := X9_restrict_grad hb w wExt hEv hUV
  have hVerr : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      eLpNorm (X9_conv j V - V) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal η :=
    fun η hη => eventually_eLpNorm_mollifyAtLevel_sub_le hr hVm hVp hη
  -- the four convergences
  have hsV : Tendsto (fun j => (s j).value) atTop (𝓝 wExt.value) := by
    refine X9_tendsto_Lp (F := fun j => X9_conv j V - V) (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (s j).value wExt.value, hsv j, X9_ae_eq_top' hUV]
        with x hx hx' hx''
      simp only [hx, Pi.sub_apply, hx', hx'']
    · filter_upwards [hVerr η hη] with j hj
      rwa [X9_eLpNorm_top]
  have hsG : Tendsto (fun j => (s j).grad) atTop (𝓝 wExt.grad) := by
    refine X9_tendsto_Lp (F := fun j x => WithLp.toLp 2
      (fun i => fderiv ℝ (X9_conv j V) x (Pi.single i 1)) - wExt.grad x)
      (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (s j).grad wExt.grad, hsg j] with x hx hx'
      simp only [hx, Pi.sub_apply, hx']
    · filter_upwards [X9_grad_err wExt hVl hUV hη] with j hj
      rwa [X9_eLpNorm_top]
  have htV : Tendsto (fun j => (t j).value) atTop (𝓝 w.value) := by
    refine X9_tendsto_Lp (F := fun j => X9_conv j V - V) (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (t j).value w.value, htv j, hEv, ae_restrict_of_ae hUV]
        with x hx hx' hx'' hx'''
      simp only [hx, Pi.sub_apply, hx', ← hx'', hx''']
    · filter_upwards [hVerr η hη] with j hj
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hj
  have htG : Tendsto (fun j => (t j).grad) atTop (𝓝 w.grad) := by
    refine X9_tendsto_Lp (F := fun j x => WithLp.toLp 2
      (fun i => fderiv ℝ (X9_conv j V) x (Pi.single i 1)) - wExt.grad x)
      (fun j => ?_) (fun η hη => ?_)
    · filter_upwards [Lp.coeFn_sub (t j).grad w.grad, htg j, hgradΩ] with x hx hx' hx''
      simp only [hx, Pi.sub_apply, hx', hx'']
    · filter_upwards [X9_grad_err wExt hVl hUV hη] with j hj
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hj
  refine ⟨fun j => X9_conv j V, wExt, s, t, fun j => ⟨hφC j, hφc j, X9_ae_eq_top (hsv j), ?_,
    htv j, ?_⟩, hEv, ?_, ?_, ?_⟩
  · refine X9_ae_eq_top ?_
    filter_upwards [hsg j] with x hx
    rw [hx]
  · filter_upwards [htg j] with x hx
    rw [hx]
  · rw [tendsto_subtype_rng]
    exact (WithLp.prod_continuous_toLp (ENNReal.ofReal r) _ _).tendsto
      (wExt.value, wExt.grad) |>.comp (hsV.prodMk_nhds hsG)
  · rw [tendsto_subtype_rng]
    exact (WithLp.prod_continuous_toLp (ENNReal.ofReal r) _ _).tendsto
      (w.value, w.grad) |>.comp (htV.prodMk_nhds htG)
  · -- the amplitude bound
    intro b hb0 hwb j x
    have h := hEab (-b) b (by filter_upwards [hwb] with y hy; exact abs_le.mp hy)
    rw [min_eq_left (by linarith : -b ≤ 0), max_eq_left hb0] at h
    refine X9_abs_conv_le j ?_ x
    filter_upwards [h] with y hy
    rw [hVdef]
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK]
      exact abs_le.mpr hy
    · rw [Set.indicator_of_notMem hyK, abs_zero]
      exact hb0

end X9Helpers

/-- For `w ∈ W^{1,r}(Ω)` on a bounded Lipschitz open set there are ambient smooth compactly
supported `φ j` and an extension `wExt ∈ W^{1,r}(ℝⁿ)` of `w` such that the graph elements of the
`φ j` converge to `wExt` in `W^{1,r}(ℝⁿ)` and their restrictions converge to `w` in `W^{1,r}(Ω)`,
and every essential bound `|w| ≤ b` on `Ω` holds for every `φ j` everywhere. -/
theorem exists_ambient_smooth_approx {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ)
      (wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (s : ℕ → SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) r)
      (t : ℕ → SobolevSpace Ω r),
      (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        (s j).value =ᵐ[volume] φ j ∧
        (fun x => WithLp.ofLp ((s j).grad x)) =ᵐ[volume]
          (fun x i => fderiv ℝ (φ j) x (Pi.single i 1)) ∧
        (t j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j ∧
        (fun x => WithLp.ofLp ((t j).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
      wExt.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      Tendsto s atTop (𝓝 wExt) ∧ Tendsto t atTop (𝓝 w) ∧
      ∀ b : ℝ, 0 ≤ b → (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |w.value x| ≤ b) →
        ∀ j x, |φ j x| ≤ b := by
  exact X9_main Ω hb hΩ r w

end PLaplace

end
