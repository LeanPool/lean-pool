/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BrownMarkov
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.WedgeEq
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.AiryProfile
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.FirstHit
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryShift.InitialGaussian
import Mathlib.Analysis.Convolution

/-!
# The hitting part of NQR's limit kernel through the recursion on the sites

NQR's `(S_{−t,x})^* S^{epi(−h₀⁻)}_{−t,x'}` starts the Brownian motion at time `0`; by the Markov
property and the semigroup property of `S` it may be started at the first site instead
(`integral_nqrAiryOp_mul_epi`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.RBM.KernelLimit

open KPZDirectedLandscape KPZIdentification.RBM.LimitKernel

private def klHitTimes (L : List (ℝ × ℝ)) (p : ℝ → ℝ) : Set ℝ :=
  {y | ∃ q ∈ L, q.1 = y ∧ -q.2 ≤ p y}

open Classical in
private theorem klFirst_eq_sInf (t : Ioi (0 : ℝ)) (x u : ℝ) (p : ℝ → ℝ) :
    ∀ L : List (ℝ × ℝ), L.Pairwise (fun p q => p.1 < q.1) →
      klFirst t x u L p = if (klHitTimes L p).Nonempty then
        nqrAiryProfile t (x - sInf (klHitTimes L p)) (p (sInf (klHitTimes L p)) - u) else 0
  | [], _ => by
    rw [ite_eq_right]
    · rfl
    · rintro ⟨y, q, hq, _⟩
      exact List.not_mem_nil hq
  | q :: L, hL => by
    obtain ⟨hq, hL'⟩ := List.pairwise_cons.mp hL
    simp only [klFirst]
    by_cases h : -q.2 ≤ p q.1
    · have hl : IsLeast (klHitTimes (q :: L) p) q.1 := by
        refine ⟨⟨q, List.mem_cons_self, rfl, h⟩, ?_⟩
        rintro y ⟨r, hr, rfl, _⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact le_rfl
        · exact (hq r hr).le
      rw [ite_eq_left h, ite_eq_left hl.nonempty, hl.csInf_eq]
    · have he : klHitTimes (q :: L) p = klHitTimes L p := by
        ext y
        constructor
        · rintro ⟨r, hr, rfl, hy⟩
          rcases List.mem_cons.mp hr with rfl | hr
          · exact absurd hy h
          · exact ⟨r, hr, rfl, hy⟩
        · rintro ⟨r, hr, hy⟩
          exact ⟨r, List.mem_cons_of_mem _ hr, hy⟩
      rw [ite_eq_right h, he, klFirst_eq_sInf t x u p L hL']

open Classical in
theorem pairwise_klSites (h : FiniteWedge) :
    ((klSiteList h).map (klSite h)).Pairwise (fun p q => p.1 < q.1) :=
  List.pairwise_map.mpr ((pairwise_klSiteList h).imp fun hab => neg_lt_neg hab)

open Classical in
private theorem nqrEpiHitIntegrand_eq_klFirst (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x v u : ℝ) (f : C(ℝ, ℝ)) :
    nqrEpiHitIntegrand h t x v u f =
      klFirst t x u ((klSiteList h).map (klSite h)) (fun y => v + f y) := by
  have hs : nqrEpiHitSet h v f =
      klHitTimes ((klSiteList h).map (klSite h)) (fun y => v + f y) := by
    ext y
    constructor
    · rintro ⟨_, s, hs, hy⟩
      refine ⟨klSite h s, List.mem_map_of_mem (mem_klSiteList.mpr s.property), ?_, ?_⟩
      · simp only [klSite, hs, neg_neg]
      · simpa only [klSite, klWedgeHeight_coe] using hy
    · rintro ⟨q, hq, hqy, hy⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
      have hs' := mem_klSiteList.mp hs
      simp only [klSite] at hqy hy
      refine ⟨by linarith [hh ⟨s, hs'⟩], ⟨s, hs'⟩, by linarith, ?_⟩
      rwa [← klWedgeHeight_coe h ⟨s, hs'⟩]
  rw [klFirst_eq_sInf t x u _ _ (pairwise_klSites h), ← hs]
  rfl

open Classical in
theorem klHeat_neg (r ρ : ℝ) : klHeat r (-ρ) = klHeat r ρ := by
  unfold klHeat
  rw [neg_sq]

open Classical in
/-- Semigroup property: heat flow for time `r` moves `x` to `x + r` in `S_{−t,x}`. -/
theorem integral_klHeat_mul_profile (t : Ioi (0 : ℝ)) (x : ℝ) {r : ℝ} (hr : 0 < r) (y u : ℝ) :
    ∫ z, klHeat r (z - y) * nqrAiryProfile t x (z - u) = nqrAiryProfile t (x + r) (y - u) := by
  have h := KPZFixedPoint.packedGaussian_airyKernel t r hr.le x (-y) (-u)
  have e (x z : ℝ) : nqrAiryProfile t x (z - u) = airyKernel t x (-z) (-u) :=
    nqrAiryOp_eq_airyKernel t x z u
  rw [e, ← h, ← integral_congr_ae (Eventually.of_forall fun z =>
    show klHeat r (y - z) * nqrAiryProfile t x (z - u) = _ by rw [← klHeat_neg, neg_sub]),
    ← integral_gaussian_eq_klHeat hr (fun z => nqrAiryProfile t x (z - u)) y]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [e, neg_add, sub_eq_add_neg]

open Classical in
/-- `e^{−cv} min(1, e^{2cv}) ≤ e^{−c|v|}`. -/
theorem exp_mul_klWeight_le {c : ℝ} (v : ℝ) :
    Real.exp (-c * v) * klWeight (2 * c) v ≤ Real.exp (-(c * |v|)) := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    refine (mul_le_mul_of_nonneg_left (klWeight_le_one _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_one, neg_mul]
  · rw [abs_of_nonpos h]
    refine (mul_le_mul_of_nonneg_left (klWeight_le_exp _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring

open Classical in
theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun v : ℝ => Real.exp (-(c * |v|)) := by
  have h := (integrable_exp_neg_abs_sub 0).comp_mul_left' hc.ne'
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_sub, abs_neg, abs_mul, abs_of_pos hc]

open Classical in
private theorem kl_fubini (t : Ioi (0 : ℝ)) (x u : ℝ) {r : ℝ} (hr : 0 < r) {H : ℝ → ℝ}
    (hH : Measurable H)
    (hb : ∀ lam : ℝ, 0 ≤ lam → ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |H v| ≤ C * klWeight lam v) :
    ∫ z, nqrAiryProfile t x (z - u) * ∫ y, klHeat r (z - y) * H y =
      ∫ y, nqrAiryProfile t (x + r) (y - u) * H y := by
  have ht : 0 < t.val := t.property
  set c : ℝ := (|x| + 1) / t.val with hcdef
  have hc : 0 < c := by positivity
  have hcx : 0 < t.val * c + x := by
    rw [hcdef, mul_div_cancel₀ _ ht.ne']
    linarith [neg_abs_le x]
  obtain ⟨C, hC, hS⟩ := exists_nqrAiryProfile_le t hc hcx
  obtain ⟨M, hM, hHb⟩ := hb (2 * c) (by positivity)
  set E := Real.exp (r * (2 * c + 1) ^ 2) / Real.sqrt (4 * Real.pi * r)
  have hE : 0 ≤ E := by positivity
  have hcont := continuous_nqrAiryProfile t x
  have hconv : Integrable (fun p : ℝ × ℝ => Real.exp (-(c * |p.2|)) * Real.exp (-|p.1 - p.2|))
      (volume.prod volume) :=
    (integrable_exp_neg_mul_abs hc).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (by simpa only [zero_sub, abs_neg] using integrable_exp_neg_abs_sub 0)
  have hint : Integrable (fun p : ℝ × ℝ => nqrAiryProfile t x (p.2 - u) *
      (klHeat r (p.2 - p.1) * H p.1)) (volume.prod volume) := by
    refine (hconv.const_mul (C * Real.exp (c * u) * (E * M))).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · exact ((hcont.measurable.comp (by fun_prop)).mul
        (((continuous_klHeat r).measurable.comp (by fun_prop)).mul
          (hH.comp measurable_fst))).aestronglyMeasurable
    · have h1 := kl_conv_pointwise (v := p.2) (y := p.1) (by positivity : 0 ≤ 2 * c) hE hM
        (by rw [abs_of_nonneg (klHeat_nonneg _ _)]; exact klHeat_le hr (2 * c + 1) _) (hHb p.1)
      have h2 := exp_mul_klWeight_le (c := c) p.2
      rw [norm_mul, abs_sub_comm p.1 p.2]
      calc _ ≤ (C * Real.exp (-c * (p.2 - u))) *
            (E * M * klWeight (2 * c) p.2 * Real.exp (-|p.2 - p.1|)) :=
            mul_le_mul (hS _) h1 (norm_nonneg _) (by positivity)
        _ = C * Real.exp (c * u) * (E * M) * ((Real.exp (-c * p.2) * klWeight (2 * c) p.2) *
            Real.exp (-|p.2 - p.1|)) := by
            rw [show -c * (p.2 - u) = c * u + -c * p.2 by ring, Real.exp_add]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap (f := fun y z => nqrAiryProfile t x (z - u) *
    (klHeat r (z - y) * H y)) hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_klHeat_mul_profile t x hr y u, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

open Classical in
/-- The hitting part of NQR's limit kernel, with the Brownian motion started at the first site. -/
theorem integral_nqrAiryOp_mul_epi (h : FiniteWedge) (hh : ∀ y : h.sites, y.val ≤ 0)
    (t : Ioi (0 : ℝ)) (x u x' u' : ℝ) {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hL : (klSiteList h).map (klSite h) = p :: L) (hp : 0 ≤ p.1) :
    ∫ z, nqrAiryOp t x z u * nqrEpiHitKernel h t x' z u' =
      ∫ y, nqrAiryProfile t (x + p.1) (y - u) * klHitLim t x' u' (p :: L) y := by
  have hpair := pairwise_klSites h
  have hk (z : ℝ) : nqrEpiHitKernel h t x' z u' = ∫ f, klFirst t x' u' (p :: L)
      (fun y => z + f y) ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
    unfold nqrEpiHitKernel
    simp_rw [nqrEpiHitIntegrand_eq_klFirst h hh, hL]
  rw [hL] at hpair
  simp only [nqrAiryOp]
  rcases hp.eq_or_lt with h0 | hpos
  · have hz (z : ℝ) : nqrEpiHitKernel h t x' z u' = klHitLim t x' u' (p :: L) z := by
      rw [hk, ← integral_klFirst_eq t x' u' p L hpair z]
      simp only [← h0, sub_zero]
    simp only [hz, ← h0, add_zero]
  · have hz (z : ℝ) : nqrEpiHitKernel h t x' z u' =
        ∫ y, klHeat p.1 (z - y) * klHitLim t x' u' (p :: L) y := by
      have hm := integral_klFirst_markov t x' u' hpos (p :: L) (fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpair).1 r hr).le) z
      simp only [sub_zero] at hm
      rw [hk, hm]
      simp_rw [integral_klFirst_eq t x' u' p L hpair]
    simp only [hz]
    exact kl_fubini t x u hpos (measurable_klHitLim t x' u' _)
      fun lam hlam => exists_klHitLim_le t x' u' hlam _ hpair

end KPZIdentification.RBM.KernelLimit

end
