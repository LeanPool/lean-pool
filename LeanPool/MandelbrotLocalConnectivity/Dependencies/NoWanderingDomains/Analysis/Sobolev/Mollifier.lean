/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.Sobolev.WeakDeriv
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Approximation by smooth convolution on the complex plane -/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal Real Pointwise

namespace NoWanderingDomains

private lemma convolution_tends_to_smooth (φ : ℕ → ContDiffBump (0 : ℂ))
    (hφrout : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    ∀ (h : ℂ → ℂ), HasCompactSupport h → ContDiff ℝ (⊤ : ℕ∞) h →
    Filter.Tendsto (fun n => eLpNorm
      (MeasureTheory.convolution ((φ n).normed volume) h
        (ContinuousLinearMap.lsmul ℝ ℝ) volume - h) 2 volume)
      Filter.atTop (nhds 0) := by
  intro h hh_supp hh_smooth
  obtain ⟨M, hM⟩ := hh_smooth.continuous.bounded_above_of_compact_support hh_supp
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (h 0)) (hM 0)
  set Kset : Set ℂ := Metric.cthickening 1 (tsupport h) with hKdef
  have hKcompact : IsCompact Kset := hh_supp.isCompact.cthickening
  have hKmeas : MeasurableSet Kset := hKcompact.measurableSet
  have hKfin : volume Kset < ⊤ := hKcompact.measure_lt_top
  have htsupp_sub : tsupport h ⊆ Kset := Metric.self_subset_cthickening _
  set Cn : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution ((φ n).normed volume)
    h (ContinuousLinearMap.lsmul ℝ ℝ) volume with hCn
  have hCn_cont : ∀ n, Continuous (Cn n) := fun n =>
    HasCompactSupport.continuous_convolution_left _ ((φ n).hasCompactSupport_normed)
      ((φ n).contDiff_normed (n := 0)).continuous hh_smooth.continuous.locallyIntegrable
  have hptwise : ∀ x, Filter.Tendsto (fun n => Cn n x) Filter.atTop (nhds (h x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous hφrout hh_smooth.continuous x
  have hCnbd : ∀ n x, ‖Cn n x‖ ≤ M := by
    intro n x
    set ρ := (φ n).normed volume with hρ
    have hρnn : ∀ t, 0 ≤ ρ t := (φ n).nonneg_normed
    rw [hCn]; simp only; rw [MeasureTheory.convolution_def]
    calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ρ t) (h (x - t)) ∂volume‖
        ≤ ∫ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (ρ t) (h (x - t))‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, ρ t * M ∂volume := by
          have hint : Integrable ρ volume :=
            ((φ n).contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
              ((φ n).hasCompactSupport_normed)
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall (fun t => norm_nonneg _)) (hint.mul_const M)
          refine Filter.Eventually.of_forall (fun t => ?_)
          simp only [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (hρnn t)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρnn t)
      _ = (∫ t, ρ t ∂volume) * M := by rw [integral_mul_const]
      _ = M := by rw [(φ n).integral_normed]; ring
  have hMh : ∀ y, ‖h y‖ ≤ M := hM
  have hsupp_in_K : ∀ᶠ n in Filter.atTop, Function.support (Cn n) ⊆ Kset := by
    have hev : ∀ᶠ n in Filter.atTop, (φ n).rOut ≤ 1 := by
      have := hφrout.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [this] with n hn using hn
    filter_upwards [hev] with n hrout1
    have haddsub : Metric.closedBall (0 : ℂ) (φ n).rOut + tsupport h ⊆ Kset := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [Metric.mem_closedBall, dist_zero_right] at ha
      refine Metric.mem_cthickening_of_dist_le (a + b) b 1 (tsupport h) hb ?_
      rw [dist_eq_norm]; simp only [add_sub_cancel_right]; exact le_trans ha hrout1
    have hsub := MeasureTheory.support_convolution_subset (μ := volume)
      (L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ))
      (f := (φ n).normed volume) (g := h)
    refine hsub.trans (le_trans ?_ haddsub)
    apply Set.add_subset_add _ (subset_tsupport h)
    intro z hz
    have h1 : z ∈ tsupport ((φ n).normed volume) := subset_tsupport _ hz
    rwa [(φ n).tsupport_normed_eq] at h1
  have : MeasureTheory.IsFiniteMeasure (volume.restrict Kset) := by
    constructor; rw [MeasureTheory.Measure.restrict_apply_univ]; exact hKfin
  set D : ℕ → ℂ → ℂ := fun n => Cn n - h with hD
  have hrestrict : ∀ᶠ n in Filter.atTop,
      eLpNorm (D n) 2 volume = eLpNorm (D n) 2 (volume.restrict Kset) := by
    filter_upwards [hsupp_in_K] with n hn
    have hDsupp : Function.support (D n) ⊆ Kset := by
      intro x hx
      simp only [hD, Pi.sub_apply, Function.mem_support, ne_eq] at hx
      by_contra hxK
      have h1 : Cn n x = 0 := Function.notMem_support.mp (fun hc => hxK (hn hc))
      have h2 : h x = 0 := Function.notMem_support.mp
        (fun hc => hxK (htsupp_sub (subset_tsupport h hc)))
      rw [h1, h2, sub_zero] at hx; exact hx rfl
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hKmeas.nullMeasurableSet,
      Set.indicator_eq_self.mpr hDsupp]
  have hgoal : Filter.Tendsto (fun n => eLpNorm (D n) 2 (volume.restrict Kset))
      Filter.atTop (nhds 0) := by
    have hui : MeasureTheory.UnifIntegrable Cn 2 (volume.restrict Kset) := by
      refine MeasureTheory.unifIntegrable_of (by norm_num) (by norm_num)
        (fun n => (hCn_cont n).aestronglyMeasurable) (fun ε hε => ?_)
      refine ⟨(M.toNNReal + 1), fun n => ?_⟩
      have hempty : {x | (M.toNNReal + 1 : ℝ≥0) ≤ ‖Cn n x‖₊} = (∅ : Set ℂ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hb' : ‖Cn n x‖₊ ≤ M.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM0]; exact hCnbd n x
        exact lt_of_le_of_lt hb' (by simp)
      rw [hempty, Set.indicator_empty]; simp
    have hhmem : MemLp h 2 (volume.restrict Kset) :=
      MemLp.of_bound hh_smooth.continuous.aestronglyMeasurable M
        (Filter.Eventually.of_forall hMh)
    exact MeasureTheory.tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (hCn_cont n).aestronglyMeasurable) hhmem hui
      (Filter.Eventually.of_forall hptwise)
  exact Filter.Tendsto.congr' (hrestrict.mono (fun n hn => hn.symm)) hgoal

/-- The normed compactly supported mollifiers converge to the identity in `L²`. -/
lemma convolution_tends_to_L2 : ∀ {g : ℂ → ℂ},
    MemLp g 2 volume → ∀ (φ : ℕ → ContDiffBump (0 : ℂ)),
    Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => eLpNorm
        (MeasureTheory.convolution ((φ n).normed volume) g
          (ContinuousLinearMap.lsmul ℝ ℝ) volume - g) 2 volume)
      Filter.atTop (nhds 0) := by
  intro g hg φ hφrout
  set Cg : ℕ → ℂ → ℂ := fun n => MeasureTheory.convolution ((φ n).normed volume)
    g (ContinuousLinearMap.lsmul ℝ ℝ) volume with hCg
  have hP3 := convolution_tends_to_smooth φ hφrout
  have hP2 : ∀ (u : ℂ → ℂ), MemLp u 2 volume → ∀ (ε : ℝ),
      eLpNorm u 2 volume ≤ ENNReal.ofReal ε → ∀ n,
        eLpNorm (MeasureTheory.convolution ((φ n).normed volume) u
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) 2 volume ≤ ENNReal.ofReal ε := by
    intro u hu ε hclose n
    set ρc : ℂ → ℂ := fun z => (((φ n).normed volume z : ℝ) : ℂ) with hρc
    have hconv_eq : MeasureTheory.convolution ((φ n).normed volume) u
          (ContinuousLinearMap.lsmul ℝ ℝ) volume
        = MeasureTheory.convolution ρc u (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x
      rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
      simp only [hρc, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply]
      exact (Complex.real_smul).symm
    rw [hconv_eq]
    have hρc_memLp : MemLp ρc 1 volume := by
      have hcont : Continuous ρc :=
        Complex.continuous_ofReal.comp ((φ n).contDiff_normed (n := 0)).continuous
      have hsupp : HasCompactSupport ρc :=
        ((φ n).hasCompactSupport_normed).comp_left (g := (fun r : ℝ => (r : ℂ))) (by simp)
      exact hcont.memLp_of_hasCompactSupport hsupp
    have hρc_norm : eLpNorm ρc 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hρc_memLp.aestronglyMeasurable]
      have hint : Integrable ((φ n).normed volume) volume :=
        ((φ n).contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport_normed)
      have hnn : 0 ≤ᵐ[volume] (φ n).normed volume :=
        Filter.Eventually.of_forall (fun z => (φ n).nonneg_normed z)
      calc ∫⁻ z, ‖ρc z‖ₑ ∂volume
          = ∫⁻ z, ENNReal.ofReal ((φ n).normed volume z) ∂volume := by
            refine lintegral_congr (fun z => ?_)
            rw [hρc,
              show ‖(((φ n).normed volume z : ℝ) : ℂ)‖ₑ
                  = ‖(φ n).normed volume z‖ₑ from by
                rw [← eNorm_norm, Complex.norm_real, eNorm_norm],
              Real.eNorm_of_nonneg ((φ n).nonneg_normed z)]
        _ = ENNReal.ofReal (∫ z, (φ n).normed volume z ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
        _ = 1 := by rw [(φ n).integral_normed]; simp
    calc eLpNorm (MeasureTheory.convolution ρc u (ContinuousLinearMap.mul ℂ ℂ)
            volume) 2 volume
        ≤ eLpNorm ρc 1 volume * eLpNorm u 2 volume :=
          eLpNorm_convolution_le hρc_memLp hu
      _ = eLpNorm u 2 volume := by rw [hρc_norm, one_mul]
      _ ≤ ENNReal.ofReal ε := hclose
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · refine Filter.Eventually.of_forall (fun n => ?_)
    rw [htop]; exact le_top
  set δ : ℝ := ε.toReal with hδ
  have hδpos : 0 < δ := ENNReal.toReal_pos hε.ne' htop
  have hδle : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨hh, hh_supp, hh_smooth, hh_close⟩ := hg.exist_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (ε := δ / 3) (by positivity)
  have hh_memLp : MemLp hh 2 volume :=
    hh_smooth.continuous.memLp_of_hasCompactSupport hh_supp
  have hgh_memLp : MemLp (g - hh) 2 volume := hg.sub hh_memLp
  have hP2gh : ∀ n, eLpNorm (MeasureTheory.convolution ((φ n).normed volume)
        (g - hh) (ContinuousLinearMap.lsmul ℝ ℝ) volume) 2 volume
        ≤ ENNReal.ofReal (δ / 3) :=
    hP2 (g - hh) hgh_memLp (δ / 3) hh_close
  have hP3ev : ∀ᶠ n in Filter.atTop,
      eLpNorm (MeasureTheory.convolution ((φ n).normed volume) hh
        (ContinuousLinearMap.lsmul ℝ ℝ) volume - hh) 2 volume
        ≤ ENNReal.ofReal (δ / 3) :=
    (ENNReal.tendsto_nhds_zero.mp (hP3 hh hh_supp hh_smooth) (ENNReal.ofReal (δ / 3))
      (ENNReal.ofReal_pos.mpr (by positivity)))
  have hdecomp : ∀ n, Cg n - g = MeasureTheory.convolution ((φ n).normed volume)
        (g - hh) (ContinuousLinearMap.lsmul ℝ ℝ) volume
      + (MeasureTheory.convolution ((φ n).normed volume) hh
          (ContinuousLinearMap.lsmul ℝ ℝ) volume - hh) + (hh - g) := by
    intro n
    have hce1 : MeasureTheory.ConvolutionExists ((φ n).normed volume) (g - hh)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      refine HasCompactSupport.convolutionExists_left _ ((φ n).hasCompactSupport_normed)
        ((φ n).contDiff_normed (n := 0)).continuous ?_
      exact (hg.locallyIntegrable (by norm_num)).sub hh_smooth.continuous.locallyIntegrable
    have hce2 : MeasureTheory.ConvolutionExists ((φ n).normed volume) hh
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      HasCompactSupport.convolutionExists_left _ ((φ n).hasCompactSupport_normed)
        ((φ n).contDiff_normed (n := 0)).continuous hh_smooth.continuous.locallyIntegrable
    have hsplit : Cg n = MeasureTheory.convolution ((φ n).normed volume)
          (g - hh) (ContinuousLinearMap.lsmul ℝ ℝ) volume
        + MeasureTheory.convolution ((φ n).normed volume) hh
          (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      rw [hCg]; simp only
      rw [← MeasureTheory.ConvolutionExists.distrib_add hce1 hce2]
      congr 1; abel
    rw [hsplit]; abel
  filter_upwards [hP3ev] with n hn3
  rw [hdecomp n]
  have hm1 : AEStronglyMeasurable (MeasureTheory.convolution
      ((φ n).normed volume) (g - hh) (ContinuousLinearMap.lsmul ℝ ℝ)
      volume) volume :=
    (HasCompactSupport.continuous_convolution_left _ ((φ n).hasCompactSupport_normed)
      ((φ n).contDiff_normed (n := 0)).continuous
      ((hg.locallyIntegrable (by norm_num)).sub
        hh_smooth.continuous.locallyIntegrable)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (MeasureTheory.convolution
      ((φ n).normed volume) hh (ContinuousLinearMap.lsmul ℝ ℝ)
      volume - hh) volume :=
    ((HasCompactSupport.continuous_convolution_left _ ((φ n).hasCompactSupport_normed)
      ((φ n).contDiff_normed (n := 0)).continuous
      hh_smooth.continuous.locallyIntegrable).sub hh_smooth.continuous).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (hh - g) volume :=
    (hh_memLp.sub hg).aestronglyMeasurable
  have hkey : eLpNorm (MeasureTheory.convolution ((φ n).normed volume)
        (g - hh) (ContinuousLinearMap.lsmul ℝ ℝ) volume
      + (MeasureTheory.convolution ((φ n).normed volume) hh
          (ContinuousLinearMap.lsmul ℝ ℝ) volume - hh) + (hh - g)) 2
        volume
      ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := by
    refine le_trans (eLpNorm_add_le (by norm_num)) ?_
    refine add_le_add (le_trans (eLpNorm_add_le (by norm_num)) ?_) ?_
    · exact add_le_add (hP2gh n) hn3
    · rw [eLpNorm_sub_comm]; exact hh_close
  refine le_trans hkey ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← hδle]
  apply le_of_eq; congr 1; ring

/-- Smooth compactly supported convolution commutes with weak directional differentiation. -/
lemma fderiv_convolution_eq_of_weakDirDeriv : ∀ {f gv : ℂ → ℂ} {v : ℂ},
    HasWeakDirDeriv v gv f Set.univ →
    MeasureTheory.LocallyIntegrable f → MeasureTheory.LocallyIntegrable gv →
    ∀ {ρ : ℂ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ →
    HasCompactSupport ρ → ∀ (z : ℂ),
      (fderiv ℝ (MeasureTheory.convolution ρ f
          (ContinuousLinearMap.lsmul ℝ ℝ) volume) z) v
        = MeasureTheory.convolution ρ gv (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
  intro f gv v hv hf hgv ρ hρ_smooth hρ_supp z
  have _hgv := hgv
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hρ_one : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) ρ := hρ_smooth.of_le (by exact_mod_cast le_top)
  have hρ_diff : Differentiable ℝ ρ :=
    hρ_one.differentiable (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))
  have hdρ_supp : HasCompactSupport (fderiv ℝ ρ) := hρ_supp.fderiv ℝ
  have hderiv :
      HasFDerivAt (MeasureTheory.convolution ρ f L volume)
        (MeasureTheory.convolution (fderiv ℝ ρ) f (L.precompL ℂ) volume z) z :=
    HasCompactSupport.hasFDerivAt_convolution_left L hρ_supp hρ_one hf z
  rw [hderiv.fderiv]
  have hconvexists :
      MeasureTheory.ConvolutionExistsAt (fderiv ℝ ρ) f z (L.precompL ℂ) volume :=
    (hdρ_supp.convolutionExists_left (L.precompL ℂ)
      (hρ_one.continuous_fderiv (by exact_mod_cast (one_ne_zero : (1 : ℕ∞) ≠ 0))) hf) z
  rw [MeasureTheory.convolution_def,
      ContinuousLinearMap.integral_apply hconvexists.integrable]
  simp only [ContinuousLinearMap.precompL_apply, hL, ContinuousLinearMap.lsmul_apply]
  have hcv :
      (∫ t, ((fderiv ℝ ρ t) v) • f (z - t) ∂volume)
        = ∫ u, ((fderiv ℝ ρ (z - u)) v) • f u ∂volume := by
    have hself := MeasureTheory.integral_sub_left_eq_self
      (fun t => ((fderiv ℝ ρ t) v) • f (z - t)) volume z
    simp only [sub_sub_cancel] at hself
    exact hself.symm
  refine hcv.trans ?_
  set φz : ℂ → ℝ := fun u => ρ (z - u) with hφz
  have hφz_fderiv : ∀ u, (fderiv ℝ φz u) v = -((fderiv ℝ ρ (z - u)) v) := by
    intro u
    have hsub : HasFDerivAt (fun u : ℂ => z - u) (-ContinuousLinearMap.id ℝ ℂ) u := by
      simpa using (hasFDerivAt_id u).const_sub z
    have hcomp : HasFDerivAt φz
        ((fderiv ℝ ρ (z - u)).comp (-ContinuousLinearMap.id ℝ ℂ)) u :=
      (hρ_diff (z - u)).hasFDerivAt.comp u hsub
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hint_eq :
      (∫ u, ((fderiv ℝ ρ (z - u)) v) • f u ∂volume)
        = -∫ u, ((fderiv ℝ φz u) v) • f u ∂volume := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    change ((fderiv ℝ ρ (z - u)) v) • f u = -(((fderiv ℝ φz u) v) • f u)
    rw [hφz_fderiv u]
    rw [show (-(fderiv ℝ ρ (z - u)) v) • f u = -(((fderiv ℝ ρ (z - u)) v) • f u)
      from neg_smul _ _, neg_neg]
  rw [hint_eq]
  have hφz_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φz :=
    hρ_smooth.comp (contDiff_const.sub contDiff_id)
  have hφz_supp : HasCompactSupport φz :=
    hρ_supp.comp_homeomorph (Homeomorph.subLeft z)
  have hwd := hv φz hφz_smooth hφz_supp (Set.subset_univ _)
  rw [hwd, neg_neg]
  rw [MeasureTheory.convolution_def, ← MeasureTheory.integral_sub_left_eq_self
      (fun t => (L (ρ t)) (gv (z - t))) volume z]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only [hφz, sub_sub_cancel, hL, ContinuousLinearMap.lsmul_apply]

end NoWanderingDomains
