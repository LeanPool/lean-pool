/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.SmoothCase.Solution

/-!
# The smooth-case solution as a homeomorphism, and its inverse

The `C¹` principal solution of a smooth compactly supported coefficient is a
homeomorphism of the plane, and its inverse is the principal solution of the
explicit coefficient `ν = −(μ∘g)·(∂f∘g)/conj(∂f∘g)`, of no larger dilatation
and compactly supported in the image of `supp μ`.

* `isHomeomorph_of_contDiffOne_principalSolution` — the homeomorphism.
* `IsPrincipalSolution.inverse_principalSolution_of_contDiff` — the inverse.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ContDiff ENNReal NNReal Topology

namespace NoWanderingDomains

/-- **A nondegenerate `C¹` principal solution is a homeomorphism of the plane**
(AIM Theorem 5.2.4). The inverse function theorem makes the solution a local
homeomorphism and the principal normalization makes it proper. Its compact,
discrete fibers are finite, so it is a covering of the plane. Uniqueness of
lifts over the simply connected plane then makes the covering one-to-one. -/
theorem isHomeomorph_of_contDiffOne_principalSolution {b : BeltramiCoeff}
    {f : ℂ → ℂ} (hf : IsPrincipalSolution b f) (hf1 : ContDiff ℝ 1 f)
    (hdet : ∀ z : ℂ, 0 < (fderiv ℝ f z).det) :
    IsHomeomorph f := by
  classical
  have hcont : Continuous f := hf1.continuous
  have hdecay : Tendsto (fun z => f z - z) (cocompact ℂ) (𝓝 0) :=
    hf.tendsto_sub_id_cocompact
  -- ===== 1. `f` is a local homeomorphism (inverse function theorem). =====
  have hlocal : IsLocalHomeomorph f := by
    intro z
    have hsd : HasStrictFDerivAt f (fderiv ℝ f z) z :=
      hf1.hasStrictFDerivAt one_ne_zero
    have hAdet : LinearMap.det ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 :=
      (hdet z).ne'
    set eqv : ℂ ≃L[ℝ] ℂ :=
      (LinearMap.equivOfDetNeZero ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
        hAdet).toContinuousLinearEquiv with heqv
    have hcoe : (eqv : ℂ →L[ℝ] ℂ) = fderiv ℝ f z := by
      ext w
      simp [heqv]
    have hsd' : HasStrictFDerivAt f ((eqv : ℂ →L[ℝ] ℂ)) z := by
      rw [hcoe]; exact hsd
    exact ⟨hsd'.toOpenPartialHomeomorph f, hsd'.mem_toOpenPartialHomeomorph_source,
      (hsd'.toOpenPartialHomeomorph_coe).symm⟩
  -- The principal normalization controls the norm at infinity.
  have hnormf : Tendsto (fun z : ℂ => ‖f z‖) (cocompact ℂ) atTop := by
    have h1 : Tendsto (fun z : ℂ => ‖f z - z‖) (cocompact ℂ) (𝓝 0) := by
      simpa using hdecay.norm
    have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖f z - z‖ < 1 :=
      h1.eventually_lt_const one_pos
    have hz1 : Tendsto (fun z : ℂ => ‖z‖ - 1) (cocompact ℂ) atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (cocompact ℂ) (-1 : ℝ) tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono' (cocompact ℂ) ?_ hz1
    filter_upwards [hev] with z hz
    have h2 : ‖z‖ ≤ ‖f z‖ + ‖f z - z‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (f z) (f z - z)
    linarith
  have hcoc : Tendsto f (cocompact ℂ) (cocompact ℂ) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [hnormf.eventually (eventually_gt_atTop r)] with z hz
    exact fun hmem => absurd (mem_closedBall_zero_iff.mp (hr hmem)) (not_le.mpr hz)
  have hproper : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr ⟨hcont, hcoc⟩
  have hcov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ ?_
    · intro w _
      exact (hproper.isCompact_preimage isCompact_singleton).finite
        (IsDiscrete.of_openPartialHomeomorph f Set.Subset.rfl (fun z _ => by
          obtain ⟨e, he, heq⟩ := hlocal z
          exact ⟨e, he, heq.symm⟩))
    · simpa [← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hlocal
  obtain ⟨g, ⟨hg0, hfg⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) (f 0) 0 rfl
  let F : C(ℂ, ℂ) := ⟨f, hcont⟩
  obtain ⟨lift, _, hunique⟩ := hcov.existsUnique_continuousMap_lifts F 0 0 rfl
  have hidentity : ContinuousMap.id ℂ = lift := hunique _ ⟨rfl, rfl⟩
  have hcompose : g.comp F = lift := hunique _ ⟨hg0, funext fun z => congrFun hfg (f z)⟩
  have hleft : Function.LeftInverse g f := fun z =>
    DFunLike.congr_fun (hcompose.trans hidentity.symm) z
  exact ⟨hcont, hlocal.isOpenMap, hleft.injective, fun w => ⟨g w, congrFun hfg w⟩⟩

private lemma wirtinger_id (z : ℂ) : dz (fun w : ℂ => w) z = 1 ∧ dzbar (fun w : ℂ => w) z = 0 := by
  have hfd : fderiv ℝ (fun w : ℂ => w) z = ContinuousLinearMap.id ℝ ℂ := fderiv_fun_id
  constructor
  · rw [dz, hfd]
    simp only [ContinuousLinearMap.id_apply]
    linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  · rw [dzbar, hfd]
    simp only [ContinuousLinearMap.id_apply]
    linear_combination ((1 / 2 : ℂ)) * Complex.I_mul_I

private lemma continuous_wirtinger {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (dz f) ∧ Continuous (dzbar f) := by
  have hd := (contDiff_one_iff_fderiv.mp hf).2
  have hx := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp hd
  have hy := ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp hd
  exact ⟨continuous_const.mul (hx.sub (continuous_const.mul hy)),
    continuous_const.mul (hx.add (continuous_const.mul hy))⟩

private lemma ae_wirtinger_of_normalized_cauchy {f h : ℂ → ℂ} {p : ℝ≥0∞} {R : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hp : 2 < p) (hp' : p ≠ ⊤) (hmem : MemLp h p volume)
    (hsupp : ∀ z, R < ‖z‖ → h z = 0) (hrepr : ∀ z, f z = z + cauchyTransform h z) :
    ∀ᵐ z ∂(volume : Measure ℂ), dz f z = 1 + beurling h z ∧ dzbar f z = h z := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_of_lt (lt_trans ENNReal.one_lt_two hp)
  have hPhfun : cauchyTransform h = fun z => f z - z := by
    funext z; rw [hrepr z]; ring
  have hPhC1 : ContDiff ℝ 1 (cauchyTransform h) := by
    rw [hPhfun]; exact hf1.sub contDiff_id
  have hwg₀ := hasWeakGradient_cauchyTransform hp hp' hmem hsupp
  have hShmem : MemLp (beurling h) p volume := memLp_beurling_of_memLp hp hp' hmem
  have hfdPh_cont : Continuous (fun z => fderiv ℝ (cauchyTransform h) z) :=
    (contDiff_one_iff_fderiv.mp hPhC1).2
  have hclx_cont : Continuous (fun z => (fderiv ℝ (cauchyTransform h) z) 1) :=
    ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp hfdPh_cont
  have hcly_cont : Continuous (fun z => (fderiv ℝ (cauchyTransform h) z) Complex.I) :=
    ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp hfdPh_cont
  have haex := HasWeakDirDeriv.ae_eq isOpen_univ
    (HasWeakDirDeriv.of_contDiffOn isOpen_univ hPhC1.contDiffOn) hwg₀.1
    (locallyIntegrableOn_univ.mpr hclx_cont.locallyIntegrable)
    (locallyIntegrableOn_univ.mpr ((hShmem.add hmem).locallyIntegrable hp1))
  have haey := HasWeakDirDeriv.ae_eq isOpen_univ
    (HasWeakDirDeriv.of_contDiffOn isOpen_univ hPhC1.contDiffOn) hwg₀.2
    (locallyIntegrableOn_univ.mpr hcly_cont.locallyIntegrable)
    (locallyIntegrableOn_univ.mpr
      (((hShmem.sub hmem).const_mul Complex.I).locallyIntegrable hp1))
  have hff : f = fun w => w + cauchyTransform h w := funext hrepr
  filter_upwards [haex, haey] with z hx hy
  have hx' : (fderiv ℝ (cauchyTransform h) z) 1 = beurling h z + h z :=
    hx (Set.mem_univ z)
  have hy' : (fderiv ℝ (cauchyTransform h) z) Complex.I
      = Complex.I * (beurling h z - h z) := hy (Set.mem_univ z)
  have hidd : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiable_id.differentiableAt
  have hPd : DifferentiableAt ℝ (cauchyTransform h) z :=
    hPhC1.differentiable one_ne_zero z
  have hdzbarfz : dzbar f z = h z := by
    rw [hff, dzbar_add hidd hPd, (wirtinger_id z).2, zero_add, dzbar, hx', hy']
    linear_combination ((1 / 2 : ℂ) * (beurling h z - h z)) * Complex.I_mul_I
  have hdzfz : dz f z = 1 + beurling h z := by
    rw [hff, dz_add hidd hPd, (wirtinger_id z).1, dz, hx', hy']
    linear_combination (-(1 / 2 : ℂ) * (beurling h z - h z)) * Complex.I_mul_I
  exact ⟨hdzfz, hdzbarfz⟩

private lemma inverse_wirtinger {f g : ℂ → ℂ} (hf1 : ContDiff ℝ 1 f)
    (hg1 : ContDiff ℝ 1 g) (hdet : ∀ z, (fderiv ℝ f z).det ≠ 0) (hfg : ∀ w, f (g w) = w) :
    (∀ w, dz g w = (starRingEnd ℂ) (dz f (g w)) / ((fderiv ℝ f (g w)).det : ℂ)) ∧
    (∀ w, dzbar g w = -(dzbar f (g w)) / ((fderiv ℝ f (g w)).det : ℂ)) := by
  have hJC : ∀ z, dz f z * (starRingEnd ℂ) (dz f z)
      - dzbar f z * (starRingEnd ℂ) (dzbar f z) = ((fderiv ℝ f z).det : ℂ) := by
    intro z
    rw [Complex.mul_conj, Complex.mul_conj, det_fderiv_eq_wirtinger,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hDneC : ∀ z, ((fderiv ℝ f z).det : ℂ) ≠ 0 :=
    fun z => Complex.ofReal_ne_zero.mpr (hdet z)
  have hdifff : ∀ z, DifferentiableAt ℝ f z := hf1.differentiable one_ne_zero
  have hdiffg : ∀ w, DifferentiableAt ℝ g w := hg1.differentiable one_ne_zero
  have hcompid : (fun x : ℂ => f (g x)) = fun x : ℂ => x := funext hfg
  have hchain1 : ∀ w, dz f (g w) * dz g w
      + dzbar f (g w) * (starRingEnd ℂ) (dzbar g w) = 1 := by
    intro w
    have h0 := dz_comp (hdiffg w) (hdifff (g w))
    rw [hcompid, (wirtinger_id w).1] at h0
    exact h0.symm
  have hchain2 : ∀ w, dz f (g w) * dzbar g w
      + dzbar f (g w) * (starRingEnd ℂ) (dz g w) = 0 := by
    intro w
    have h0 := dzbar_comp (hdiffg w) (hdifff (g w))
    rw [hcompid, (wirtinger_id w).2] at h0
    exact h0.symm
  have hdzg : ∀ w, dz g w
      = (starRingEnd ℂ) (dz f (g w)) / ((fderiv ℝ f (g w)).det : ℂ) := by
    intro w
    have h1 := hchain1 w
    have h2 := hchain2 w
    have hD := hJC (g w)
    have hDne := hDneC (g w)
    have hconj2 : (starRingEnd ℂ) (dz f (g w)) * (starRingEnd ℂ) (dzbar g w)
        + (starRingEnd ℂ) (dzbar f (g w)) * dz g w = 0 := by
      have h3 := congrArg (starRingEnd ℂ) h2
      simpa [map_add, map_mul] using h3
    rw [eq_div_iff hDne]
    linear_combination (starRingEnd ℂ) (dz f (g w)) * h1
      - dzbar f (g w) * hconj2 - dz g w * hD
  have hdzbarg : ∀ w, dzbar g w
      = -(dzbar f (g w)) / ((fderiv ℝ f (g w)).det : ℂ) := by
    intro w
    have h1 := hchain1 w
    have h2 := hchain2 w
    have hD := hJC (g w)
    have hDne := hDneC (g w)
    have hconj1 : (starRingEnd ℂ) (dz f (g w)) * (starRingEnd ℂ) (dz g w)
        + (starRingEnd ℂ) (dzbar f (g w)) * dzbar g w = 1 := by
      have h3 := congrArg (starRingEnd ℂ) h1
      simpa [map_add, map_mul] using h3
    rw [eq_div_iff hDne]
    linear_combination (starRingEnd ℂ) (dz f (g w)) * h2
      - dzbar f (g w) * hconj1 - dzbar g w * hD
  exact ⟨hdzg, hdzbarg⟩

private lemma principal_of_normalized_beltrami {b : BeltramiCoeff} {g : ℂ → ℂ}
    (hg1 : ContDiff ℝ 1 g) (hbelt : ∀ z, dzbar g z = b.μ z * dz g z)
    (hcs : HasCompactSupport b.μ) (hdecay : Tendsto (fun z => g z - z) (cocompact ℂ) (𝓝 0)) :
    IsPrincipalSolution b g := by
  obtain ⟨R, hR⟩ : ∃ r : ℝ, tsupport b.μ ⊆ Metric.closedBall 0 r :=
    hcs.isCompact.isBounded.subset_closedBall 0
  have hvan : ∀ z, R < ‖z‖ → dzbar g z = 0 := by
    intro z hz
    have hμ : b.μ z = 0 := by
      by_contra hne
      exact hz.not_ge (mem_closedBall_zero_iff.1
        (hR (subset_tsupport _ (Function.mem_support.mpr hne))))
    rw [hbelt, hμ, zero_mul]
  have hfield_cs : HasCompactSupport (dzbar g) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) ?_
    intro z hz
    exact hvan z (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.2 h)))
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hmem : MemLp (dzbar g) 4 volume :=
    (continuous_wirtinger hg1).2.memLp_of_hasCompactSupport hfield_cs
  have hfield (z : ℂ) : dzbar (fun w => g w - w) z = dzbar g z := by
    have hdiff : DifferentiableAt ℝ g z := hg1.differentiable one_ne_zero z
    have hsub := hdiff.hasFDerivAt.sub (hasFDerivAt_id z)
    have hsub' : HasFDerivAt (fun w => g w - w)
        (fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ) z := hsub
    rw [dzbar, hsub'.fderiv]
    simp only [sub_apply, ContinuousLinearMap.id_apply, dzbar]
    linear_combination (-(1 / 2 : ℂ)) * Complex.I_mul_I
  have heq := eq_cauchyTransform_of_dzbar hp hp' (hg1.sub contDiff_id) hmem hvan hfield hdecay
  have hrepr : ∀ z, g z = z + cauchyTransform (dzbar g) z := by
    intro z
    have hz : g z - z = cauchyTransform (dzbar g) z := heq z
    linear_combination hz
  refine ⟨4, dzbar g, R, hp, hp', hmem, hvan, ?_, hrepr⟩
  filter_upwards [ae_wirtinger_of_normalized_cauchy hg1 hp hp' hmem hvan hrepr] with z hz
  rw [hbelt, hz.1]
  ring

/-- **The inverse of the smooth-case principal solution is a principal
solution** (Ahlfors–Bers Lemma 11). If `f` is a `C¹` homeomorphic principal
solution for a smooth compactly supported coefficient, its inverse
`g = f⁻¹` is the principal solution of the explicit coefficient

`ν(w) = −μ(g w)·∂f(g w) / conj (∂f(g w))`

(chain rule for `C¹` diffeomorphisms: `∂g = conj(∂f)/J ∘ g`,
`∂Barg = −∂Barf/J ∘ g`). Since `|ν| = |μ ∘ g|` pointwise, the dilatation does not
grow, and `ν` is supported in the compact image `f '' supp μ` — the two
uniformities the measurable-case endgame consumes. -/
theorem IsPrincipalSolution.inverse_principalSolution_of_contDiff
    {b : BeltramiCoeff} {f : ℂ → ℂ} (hf : IsPrincipalSolution b f)
    (hμs : ContDiff ℝ ∞ b.μ) (hμc : HasCompactSupport b.μ)
    (hf1 : ContDiff ℝ 1 f) (hdet : ∀ z : ℂ, 0 < (fderiv ℝ f z).det)
    (hhom : IsHomeomorph f) :
    ∃ ν : BeltramiCoeff,
      (∀ w : ℂ, ν.μ w = -(b.μ ((hhom.homeomorph f).symm w)
          * dz f ((hhom.homeomorph f).symm w)
          / (starRingEnd ℂ) (dz f ((hhom.homeomorph f).symm w)))) ∧
      eLpNormEssSup ν.μ volume ≤ eLpNormEssSup b.μ volume ∧
      HasCompactSupport ν.μ ∧
      (∀ w : ℂ, ν.μ w ≠ 0 → w ∈ f '' tsupport b.μ) ∧
      IsPrincipalSolution ν ⇑(hhom.homeomorph f).symm := by
  classical
  set G := hhom.homeomorph f with hGdef
  set g : ℂ → ℂ := ⇑G.symm with hgdef
  have hGcoe : ⇑G = f := by
    funext a
    rw [hGdef]
    exact IsHomeomorph.homeomorph_apply f hhom a
  have hcont : Continuous f := hf1.continuous
  have hgc : Continuous g := by rw [hgdef]; exact G.symm.continuous
  have hfg : ∀ w, f (g w) = w := by
    intro w
    rw [hgdef, ← hGcoe]
    exact G.apply_symm_apply w
  set k : ℝ := (eLpNormEssSup b.μ volume).toReal with hkdef
  have hkfin : eLpNormEssSup b.μ volume ≠ ⊤ := (b.bound.trans_le le_top).ne
  have hμ_ae : ∀ᵐ z ∂(volume : Measure ℂ), ‖b.μ z‖ ≤ k := by
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), ‖b.μ z‖ₑ ≤ eLpNormEssSup b.μ volume :=
      ae_le_eLpNormEssSup
    filter_upwards [h1] with z hz
    rw [← ofReal_norm] at hz
    have h3 := ENNReal.toReal_mono hkfin hz
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h3
  have hμpt : ∀ z, ‖b.μ z‖ ≤ k := by
    by_contra hcon
    obtain ⟨z₀, hz₀⟩ := not_forall.mp hcon
    rw [not_le] at hz₀
    have hopen : IsOpen {z : ℂ | k < ‖b.μ z‖} :=
      isOpen_lt continuous_const hμs.continuous.norm
    have hnull : volume {z : ℂ | k < ‖b.μ z‖} = 0 := by
      have h2 := hμ_ae
      rw [MeasureTheory.ae_iff] at h2
      have hset : {z : ℂ | ¬ ‖b.μ z‖ ≤ k} = {z : ℂ | k < ‖b.μ z‖} := by
        ext z; simp [not_le]
      rwa [hset] at h2
    exact absurd hnull (hopen.measure_pos volume ⟨z₀, hz₀⟩).ne'
  have ⟨hdzf_cont, hdzbarf_cont⟩ := continuous_wirtinger hf1
  have hdzf_ne : ∀ z, dz f z ≠ 0 := by
    intro z hz
    have h1 := hdet z
    rw [det_fderiv_eq_wirtinger, hz] at h1
    simp only [norm_zero] at h1
    nlinarith [sq_nonneg ‖dzbar f z‖]
  have hconj_ne : ∀ z, (starRingEnd ℂ) (dz f z) ≠ 0 := by
    intro z hz
    rw [starRingEnd_apply, star_eq_zero] at hz
    exact hdzf_ne z hz
  have hg1 : ContDiff ℝ 1 g := by
    have hcle : ∀ a : ℂ, ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f a := by
      intro a
      have hAdet : LinearMap.det ((fderiv ℝ f a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 :=
        (hdet a).ne'
      refine ⟨(LinearMap.equivOfDetNeZero ((fderiv ℝ f a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
          hAdet).toContinuousLinearEquiv, ?_⟩
      ext v
      simp
    choose eqv heqv using hcle
    have hfd : ∀ a : ℂ, HasFDerivAt (⇑G) ((eqv a : ℂ →L[ℝ] ℂ)) a := by
      intro a
      rw [hGcoe, heqv a]
      exact (hf1.differentiable one_ne_zero a).hasFDerivAt
    have hGC1 : ContDiff ℝ 1 ⇑G := by rw [hGcoe]; exact hf1
    rw [hgdef]
    exact G.contDiff_symm hfd hGC1
  have ⟨hdzg, hdzbarg⟩ := inverse_wirtinger hf1 hg1 (fun z => (hdet z).ne') hfg
  have hbelt : ∀ z, dzbar f z = b.μ z * dz f z := by
    obtain ⟨p, h, R, hp, hp', hmem, hvan, heq, hrepr⟩ := hf
    have hAE : (dzbar f) =ᵐ[volume] (fun z => b.μ z * dz f z) := by
      filter_upwards [ae_wirtinger_of_normalized_cauchy hf1 hp hp' hmem hvan hrepr, heq]
        with z hz heqz
      rw [hz.1, hz.2, heqz]
      ring
    exact congrFun ((Continuous.ae_eq_iff_eq volume hdzbarf_cont
      (hμs.continuous.mul hdzf_cont)).mp hAE)
  set μν : ℂ → ℂ :=
    fun w => -(b.μ (g w) * dz f (g w) / (starRingEnd ℂ) (dz f (g w))) with hμνdef
  have hμν_cont : Continuous μν := by
    rw [hμνdef]
    refine Continuous.neg (Continuous.div₀ ?_ ?_ ?_)
    · exact (hμs.continuous.comp hgc).mul (hdzf_cont.comp hgc)
    · exact Complex.continuous_conj.comp (hdzf_cont.comp hgc)
    · intro w
      exact hconj_ne (g w)
  have hμν_norm : ∀ w, ‖μν w‖ = ‖b.μ (g w)‖ := by
    intro w
    rw [hμνdef]
    rw [norm_neg, norm_div, norm_mul, RCLike.norm_conj, mul_div_assoc,
      div_self (norm_ne_zero_iff.mpr (hdzf_ne (g w))), mul_one]
  have hμν_essSup : eLpNormEssSup μν volume ≤ eLpNormEssSup b.μ volume := by
    have h1 : ∀ᵐ w ∂(volume : Measure ℂ), ‖μν w‖ ≤ k :=
      Filter.Eventually.of_forall (fun w => (hμν_norm w) ▸ hμpt (g w))
    have h2 := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure ℂ)) h1
    rwa [hkdef, ENNReal.ofReal_toReal hkfin] at h2
  have himg_cpt : IsCompact (f '' tsupport b.μ) := hμc.isCompact.image hcont
  have hgw_supp : ∀ w, w ∉ f '' tsupport b.μ → b.μ (g w) = 0 := by
    intro w hw
    by_contra hne
    exact hw ⟨g w, subset_tsupport _ (Function.mem_support.mpr hne), hfg w⟩
  have hμν_zero : ∀ w, w ∉ f '' tsupport b.μ → μν w = 0 := by
    intro w hw
    rw [hμνdef]
    simp only [hgw_supp w hw, zero_mul, zero_div, neg_zero]
  refine ⟨⟨μν, hμν_cont.measurable, lt_of_le_of_lt hμν_essSup b.bound⟩,
    fun w => rfl, hμν_essSup, ?_, ?_, ?_⟩
  · exact HasCompactSupport.intro himg_cpt hμν_zero
  · intro w hw
    by_contra hmem
    exact hw (hμν_zero w hmem)
  · have hbeltg : ∀ w, dzbar g w = μν w * dz g w := by
      intro w
      have hca := hconj_ne (g w)
      have hD := Complex.ofReal_ne_zero.mpr (hdet (g w)).ne'
      rw [hdzbarg w, hdzg w, hbelt (g w)]
      simp only [hμνdef]
      field_simp
    have hdecay : Tendsto (fun z => f z - z) (cocompact ℂ) (𝓝 0) :=
      hf.tendsto_sub_id_cocompact
    have hgproper : Tendsto g (cocompact ℂ) (cocompact ℂ) := by
      have h1 : IsProperMap g := by
        rw [hgdef]
        exact G.symm.isProperMap
      exact (isProperMap_iff_tendsto_cocompact.mp h1).2
    have ht1 : Tendsto (fun w => g w - w) (cocompact ℂ) (𝓝 0) := by
      have h3 : Tendsto (fun z => -(f z - z)) (cocompact ℂ) (𝓝 0) := by
        have h4 := hdecay.neg
        rwa [neg_zero] at h4
      have h2 : Tendsto ((fun z => -(f z - z)) ∘ g) (cocompact ℂ) (𝓝 0) :=
        h3.comp hgproper
      refine h2.congr ?_
      intro w
      simp only [Function.comp_apply]
      rw [hfg w]
      ring
    exact principal_of_normalized_beltrami hg1 hbeltg
      (HasCompactSupport.intro himg_cpt hμν_zero) ht1

end NoWanderingDomains
