/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrA
public import LeanPool.MandelbrotLocalConnectivity.MrB

/-! # Metrically quasiconformal maps on open sets: composition, factorization, inverse

* `comp`: the composition of metrically quasiconformal maps is metrically quasiconformal.
* `hol_quot`: if `h` has the Beltrami coefficient of the quasiconformal homeomorphism `D` of the
  plane, then `h ∘ D⁻¹` is holomorphic.
* `factor`: a metrically quasiconformal map with positive Jacobian is `φ ∘ D`, `D` a
  quasiconformal homeomorphism of the plane, `φ` holomorphic and injective.
* `null_image`, `exists_inv`: consequences for null sets and for the inverse map. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.Str
open MLC.Gehr MLC.BersR MLC.Mr
open NoWanderingDomains
open Function (invFunOn)

/-! ## 1. Composition -/

variable {N M : Set ℂ} {h s : ℂ → ℂ} {H L : ℝ}

/-- **composition** -/
theorem comp (hh : MQc N h H) (hs : MQc M s L) (hm : MapsTo s M N) :
    ∃ H', MQc M (fun z => h (s z)) H' :=
  by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨S, -, key⟩ := large H n
  refine
    ⟨S, hs.isOpen, hh.cont.comp hs.cont hm, fun a ha b hb e =>
      hs.inj ha hb (hh.inj (hm ha) (hm hb) e), fun z hz => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (key N h hh (s z) (hm hz))
  obtain ⟨ε, hε, h2⟩ :=
    Metric.eventually_nhds_iff.1
      (((hs.cont.continuousAt (hs.isOpen.mem_nhds hz)).eventually (ball_mem_nhds _ hδ)).and
        (hs.isOpen.mem_nhds hz))
  filter_upwards [hs.met z hz, Ioo_mem_nhdsGT hε] with r hr hrε a b ha hb
  obtain ⟨b1, b2⟩ := h2 (y := b) (by rw [hb]; exact hrε.2)
  have hbz : b ≠ z := dist_pos.1 (by rw [hb]; exact hrε.1)
  have h3 : 0 < dist (s b) (s z) := dist_pos.2 fun e => hbz (hs.inj b2 hz e)
  exact h1 ⟨h3, b1⟩ _ _ ((hr a b ha hb).trans (by gcongr)) rfl

/-- a weakly quasisymmetric map of the plane is metrically quasiconformal -/
lemma of_wq {D : ℂ → ℂ} {S : ℝ} (hc : Continuous D) (hi : Function.Injective D)
    (hq : WQ D S) : MQc univ D S :=
  ⟨isOpen_univ, hc.continuousOn, hi.injOn, fun z _ =>
    by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) a b ha hb
    rw [dist_eq_norm] at ha hb
    rw [dist_eq_norm, dist_eq_norm]
    exact
      hq a b z (fun e => by rw [e, sub_self, norm_zero] at hb; exact hr.ne hb)
        (by rw [ha, hb]; linarith)⟩

/-- an injective holomorphic map is metrically quasiconformal -/
lemma of_hol (hN : IsOpen N) (hd : DifferentiableOn ℂ h N) (hi : InjOn h N) : MQc N h 2 :=
  ⟨hN, hd.continuousOn, hi, fun z hz =>
    by
    have h1 :=
      near_deriv (hd.differentiableAt (hN.mem_nhds hz)).hasDerivAt
        (Koebe.deriv_ne_zero_of_injOn hN hd hi hz)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr a b ha hb
    have a1 := (h2 (y := a) (by rw [ha]; exact hr.2)).2
    have b1 := (h2 (y := b) (by rw [hb]; exact hr.2)).1
    rw [← dist_eq_norm, ← dist_eq_norm, ha] at a1
    rw [← dist_eq_norm, ← dist_eq_norm, hb] at b1
    linarith⟩

lemma mono (hh : MQc N h H) (hM : IsOpen M) (hs : M ⊆ N) : MQc M h H :=
  ⟨hM, hh.cont.mono hs, hh.inj.mono hs, fun z hz => hh.met z (hs hz)⟩

lemma congr {h' : ℂ → ℂ} (hh : MQc N h H) (he : EqOn h' h N) : MQc N h' H :=
  ⟨hh.isOpen, hh.cont.congr he, hh.inj.congr he.symm, fun z hz =>
    by
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hh.isOpen z hz
    filter_upwards [hh.met z hz, Ioo_mem_nhdsGT hε] with r hr hrε a b ha hb
    rw [he hz, he (h2 (mem_ball.2 (by rw [ha]; exact hrε.2))),
      he (h2 (mem_ball.2 (by rw [hb]; exact hrε.2)))]
    exact hr a b ha hb⟩

lemma image_open (hh : MQc N h H) (hM : IsOpen M) (hs : M ⊆ N) : IsOpen (h '' M) :=
  IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hM (hh.cont.mono hs) (hh.inj.mono hs) rfl

/-! ## 2. Quotients at a point -/

/-- the derivative of a local right inverse -/
lemma right_inv_at {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f (s w))
    (hd : (fderiv ℝ f (s w)).det ≠ 0) (hs : ContinuousAt s w)
    (he : ∀ᶠ u in 𝓝 w, f (s u) = u) :
    HasFDerivAt s
      (((fderiv ℝ f (s w)).toContinuousLinearEquivOfDetNeZero hd).symm : ℂ →L[ℝ] ℂ) w :=
  HasFDerivAt.of_local_left_inverse hs
    (by rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hf.hasFDerivAt)
    he

lemma det_symm {A : ℂ →L[ℝ] ℂ} (hd : A.det ≠ 0) :
    ((A.toContinuousLinearEquivOfDetNeZero hd).symm : ℂ →L[ℝ] ℂ).det * A.det = 1 :=
  by
  have h1 :
    (((A.toContinuousLinearEquivOfDetNeZero hd).symm : ℂ →L[ℝ] ℂ).comp A) =
      ContinuousLinearMap.id ℝ ℂ :=
    by ext1 v; exact (A.toContinuousLinearEquivOfDetNeZero hd).symm_apply_apply v
  have h2 : (((A.toContinuousLinearEquivOfDetNeZero hd).symm : ℂ →L[ℝ] ℂ).comp A).det = 1 :=
    by rw [h1]; simp [ContinuousLinearMap.det]
  rw [← h2]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]

lemma det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := by
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

/-- `h ∘ f⁻¹` has positive Jacobian where `h` and `f` do -/
lemma quot_det {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f (s w))
    (hd : 0 < (fderiv ℝ f (s w)).det) (hh : DifferentiableAt ℝ h (s w))
    (hd' : 0 < (fderiv ℝ h (s w)).det) (hs : ContinuousAt s w)
    (he : ∀ᶠ u in 𝓝 w, f (s u) = u) :
    DifferentiableAt ℝ (fun u => h (s u)) w ∧ 0 < (fderiv ℝ (fun u => h (s u)) w).det :=
  by
  have h1 := hh.hasFDerivAt.comp w (right_inv_at hf hd.ne' hs he)
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun u => h (s u)) w = _ := h1.fderiv
  rw [h2, det_comp]
  have h3 := det_symm hd.ne'
  exact mul_pos hd' (pos_of_mul_pos_left (by rw [h3]; exact one_pos) hd.le)

/--
`h ∘ f⁻¹` is complex differentiable where the derivatives of `h` and `f` are proportional -/
lemma quot_hol {f : ℂ → ℂ} {w c : ℂ} (hf : DifferentiableAt ℝ f (s w))
    (hd : 0 < (fderiv ℝ f (s w)).det) (hh : DifferentiableAt ℝ h (s w))
    (hc : ∀ v, fderiv ℝ h (s w) v = c * fderiv ℝ f (s w) v) (hs : ContinuousAt s w)
    (he : ∀ᶠ u in 𝓝 w, f (s u) = u) : HasDerivAt (fun u => h (s u)) c w :=
  by
  have h1 := hh.hasFDerivAt.comp w (right_inv_at hf hd.ne' hs he)
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ h1 ?_
  ext1 v
  have h4 :
    fderiv ℝ f (s w)
        (((fderiv ℝ f (s w)).toContinuousLinearEquivOfDetNeZero hd.ne').symm v) =
      v :=
    ((fderiv ℝ f (s w)).toContinuousLinearEquivOfDetNeZero hd.ne').apply_symm_apply v
  simp only [ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [hc, h4, smul_eq_mul, mul_comm]

/-- equal Beltrami coefficients give proportional derivatives -/
lemma prop_of_coeff {f : ℂ → ℂ} {z m : ℂ} (hd : 0 < (fderiv ℝ f z).det)
    (h1 : dzbar f z = m * dz f z) (h2 : dzbar h z = m * dz h z) :
    ∀ v, fderiv ℝ h z v = dz h z / dz f z * fderiv ℝ f z v := fun v =>
  by
  have ha := dz_ne_zero hd
  rw [← wir_dz h, ← wir_dz f, wir_apply, wir_apply, h1, h2]; field_simp

/-- proportional derivatives give equal Beltrami coefficients -/
lemma coeff_of_prop {f : ℂ → ℂ} {z m c : ℂ} (h1 : dzbar f z = m * dz f z)
    (h2 : ∀ v, fderiv ℝ h z v = c * fderiv ℝ f z v) : dzbar h z = m * dz h z :=
  by
  have e1 : dzbar h z = c * dzbar f z := by simp only [dzbar, h2]; ring
  have e2 : dz h z = c * dz f z := by simp only [dz, h2]; ring
  rw [e1, e2, h1]; ring

lemma dz_hol {z : ℂ} (hh : DifferentiableAt ℂ h z) : dzbar h z = 0 :=
  by
  have h1 :=
    (dz_of (f := h) (a := deriv h z) (b := 0) (z := z)
        ((hh.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
          (by ext v; simp [wir_apply, mul_comm]))).2
  exact h1

lemma hol_of_dz {z : ℂ} (hh : DifferentiableAt ℝ h z) (h0 : dzbar h z = 0) :
    DifferentiableAt ℂ h z :=
  by
  refine
    (hasDerivAt_iff_hasFDerivAt.2
        (hasFDerivAt_of_restrictScalars ℝ (f' :=
          ContinuousLinearMap.toSpanSingleton ℂ (dz h z)) hh.hasFDerivAt
          ?_)).differentiableAt
  ext1 v
  rw [← wir_dz h, wir_apply, h0]; simp [mul_comm]

/-! ## 3. Quasiconformal homeomorphisms of the plane -/

variable {b : BeltramiCoeff}

/-- null sets have null images -/
lemma null_global {D : ℂ → ℂ} (hD : IsQCAnalytic D b) {E : Set ℂ} (hE : volume E = 0) :
    volume (D '' E) = 0 :=
  by
  obtain ⟨p, gx, gy, hp2, hgrad, hgxp, hgyp⟩ := hD.exists_weakGradient_memLpLocOn_gt_two
  exact lusinN_image_null_of_weakGradient hp2 hD.1.1.continuous hgrad hgxp hgyp hE

lemma geometric {D : ℂ → ℂ} (hD : IsQCAnalytic D b) : IsQCGeometric D b.K := by
  have h1 := b.normInf_lt_one
  refine isQCGeometric_of_isQCAnalytic b.one_le_K (le_of_eq ?_) hD
  have : 1 - b.normInf ≠ 0 := by linarith
  rw [BeltramiCoeff.K]; field_simp; ring

lemma mqc_global {D : ℂ → ℂ} (hD : IsQCAnalytic D b) : ∃ H, MQc univ D H := by
  obtain ⟨S, -, hS⟩ := wq_of_analytic hD
  exact ⟨S, of_wq hD.1.1.continuous hD.1.1.injective hS⟩

lemma symm_geometric {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) : IsQCGeometric D.symm K := by
  have h1 := isQCGeometric_inv_of_isQCGeometric hD
  have h2 : ((hD.2.1.isHomeomorph.homeomorph D).symm : ℂ → ℂ) = D.symm := by
    funext w
    apply D.injective
    rw [D.apply_symm_apply]
    exact (hD.2.1.isHomeomorph.homeomorph D).apply_symm_apply w
  rwa [h2] at h1

lemma mqc_symm {D : ℂ ≃ₜ ℂ} (hD : IsQCAnalytic D b) : ∃ H, MQc univ D.symm H := by
  obtain ⟨S, -, hS⟩ := wq_of_geometric b.one_le_K
  exact ⟨S, of_wq D.symm.continuous D.symm.injective (hS _ (symm_geometric (geometric hD)))⟩

/-- **equal coefficients**: `h ∘ D⁻¹` is holomorphic -/
theorem hol_quot {D : ℂ ≃ₜ ℂ} (hD : IsQCAnalytic D b) (hh : MQc N h H)
    (hb : ∀ᵐ z, z ∈ N → dzbar h z = b.μ z * dz h z) :
    DifferentiableOn ℂ (fun w => h (D.symm w)) (D '' N) :=
  by
  obtain ⟨L, hL⟩ := mqc_symm hD
  have hDo : IsOpen (D '' N) := D.isOpenMap _ hh.isOpen
  have hm : MapsTo D.symm (D '' N) N := by rintro _ ⟨z, hz, rfl⟩; rwa [D.symm_apply_apply]
  obtain ⟨H', hH⟩ := comp hh (mono hL hDo (subset_univ _)) hm
  refine hH.holomorphic' hDo Subset.rfl ?_
  rw [ae_restrict_iff' hDo.measurableSet]
  have h1 :
    ∀ᵐ z,
      z ∈ N →
        DifferentiableAt ℝ D z ∧
          0 < (fderiv ℝ D z).det ∧
            dzbar D z = b.μ z * dz D z ∧
              DifferentiableAt ℝ h z ∧ dzbar h z = b.μ z * dz h z :=
    by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hD, hD.1.2, hD.2.2, hh.ae_diff,
      hb] with z a1 a2 a3 a4 a5 hz
    exact ⟨a1, a2, a3, a4 hz, a5 hz⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_global hD (ae_iff.1 h1))] with w hw
    hwN
  obtain ⟨a1, a2, a3, a4, a5⟩ :
    DifferentiableAt ℝ D (D.symm w) ∧
      0 < (fderiv ℝ D (D.symm w)).det ∧
        dzbar D (D.symm w) = b.μ (D.symm w) * dz D (D.symm w) ∧
          DifferentiableAt ℝ h (D.symm w) ∧
            dzbar h (D.symm w) = b.μ (D.symm w) * dz h (D.symm w) :=
    by
    by_contra hcon
    exact hw ⟨D.symm w, fun h => hcon (h (hm hwN)), D.apply_symm_apply w⟩
  exact
    (quot_hol a1 a2 a4 (prop_of_coeff a2 a3 a5) D.symm.continuous.continuousAt
        (Eventually.of_forall D.apply_symm_apply)).differentiableAt

/-- a measurable function that is essentially bounded by `k < 1` is a Beltrami coefficient
-/
lemma exists_beltrami {μ : ℂ → ℂ} {k : ℝ} (hm : Measurable μ) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ k) : ∃ b : BeltramiCoeff, b.μ = μ ∧ b.normInf ≤ k :=
  by
  have h1 : eLpNormEssSup μ volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound hb
  exact
    ⟨⟨μ, hm, h1.trans_lt (by
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hk1)⟩,
      rfl, ENNReal.toReal_le_of_le_ofReal hk0 h1⟩

lemma coeff_meas (h : ℂ → ℂ) : Measurable fun z => dzbar h z / dz h z :=
  by
  have hm : ∀ v : ℂ, Measurable fun z => fderiv ℝ h z v := fun v =>
    measurable_fderiv_apply_const ℝ h v
  exact
    (((hm 1).add ((hm I).const_mul I)).const_mul _).div
      (((hm 1).sub ((hm I).const_mul I)).const_mul _)

/-- the coefficient of a metrically quasiconformal map with positive Jacobian -/
lemma coeff_le (hh : MQc N h H) (hd : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ᵐ z, z ∈ N → ‖dzbar h z‖ ≤ k * ‖dz h z‖ :=
  by
  have hκ : 1 ≤ max H 1 := le_max_right _ _
  refine
    ⟨(max H 1 - 1) / (max H 1 + 1), div_nonneg (by linarith) (by linarith), by
      rw [div_lt_one (by linarith)]; linarith, ?_⟩
  filter_upwards [hh.ae_diff, hd] with z h1 h2 hz
  refine norm_dzbar_le hκ (h2 hz) ?_
  have h3 := sq_norm_le_det hh hz (h1 hz)
  rw [abs_of_pos (h2 hz)] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h2 hz).le)

/-- **factorization** -/
theorem factor (hh : MQc N h H) (hd : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) :
    ∃ (b : BeltramiCoeff) (D : ℂ ≃ₜ ℂ) (φ : ℂ → ℂ),
      IsQCAnalytic D b ∧
        DifferentiableOn ℂ φ (D '' N) ∧ InjOn φ (D '' N) ∧ ∀ z ∈ N, h z = φ (D z) :=
  by
  classical
  obtain ⟨k, hk0, hk1, hk⟩ := coeff_le hh hd
  obtain ⟨b, hb, -⟩ :=
    exists_beltrami (μ := N.indicator fun z => dzbar h z / dz h z)
      ((coeff_meas h).indicator hh.isOpen.measurableSet) hk0 hk1
      (by
        filter_upwards [hk, hd] with z h1 h2
        by_cases hz : z ∈ N
        · rw [indicator_of_mem hz, norm_div,
            div_le_iff₀ (norm_pos_iff.2 (dz_ne_zero (h2 hz)))];
          exact h1 hz
        · rw [indicator_of_notMem hz, norm_zero]; exact hk0)
  obtain ⟨f, hf⟩ := mrmt_exists b
  set D : ℂ ≃ₜ ℂ := hf.1.1.homeomorph f
  have hD : IsQCAnalytic D b := hf
  refine
    ⟨b, D, fun w => h (D.symm w), hD, hol_quot hD hh ?_, ?_, fun z _ => by
      simp only [D.symm_apply_apply]⟩
  · filter_upwards [hd] with z h2 hz
    rw [hb, indicator_of_mem hz, div_mul_cancel₀ _ (dz_ne_zero (h2 hz))]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    simp only [D.symm_apply_apply] at e
    rw [hh.inj hz hz' e]

/-- **null sets have null images** -/
theorem null_image (hh : MQc N h H) (hd : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) {E : Set ℂ}
    (hE : volume E = 0) : volume (h '' (E ∩ N)) = 0 :=
  by
  obtain ⟨b, D, φ, hD, h1, -, h3⟩ := factor hh hd
  have h4 : volume (φ '' (D '' (E ∩ N))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((h1.restrictScalars ℝ).mono (image_mono inter_subset_right))
      (null_global hD (measure_mono_null inter_subset_left hE))
  refine measure_mono_null ?_ h4
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨D z, mem_image_of_mem _ hz, (h3 z hz.2).symm⟩

/-- **the inverse map** -/
theorem exists_inv (hh : MQc N h H) (hd : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) :
    ∃ (g : ℂ → ℂ) (L : ℝ), MQc (h '' N) g L ∧ ∀ z ∈ N, g (h z) = z :=
  by
  obtain ⟨b, D, φ, hD, h1, h2, h3⟩ := factor hh hd
  have hDo : IsOpen (D '' N) := D.isOpenMap _ hh.isOpen
  have him : φ '' (D '' N) = h '' N := by
    rw [image_image]; exact image_congr fun z hz => (h3 z hz).symm
  obtain ⟨g1, g2⟩ := Two.inv_holo hDo h1 h2
  rw [him] at g1 g2
  have hio : IsOpen (h '' N) := image_open hh hh.isOpen Subset.rfl
  have hii : InjOn (invFunOn φ (D '' N)) (h '' N) := fun a ha b hb e => by
    rw [← (g1 a ha).2, ← (g1 b hb).2, e]
  obtain ⟨L, hL⟩ := mqc_symm hD
  obtain ⟨L', hL'⟩ := comp hL (of_hol hio g2 hii) (mapsTo_univ _ _)
  refine ⟨_, L', hL', fun z hz => ?_⟩
  have h4 : invFunOn φ (D '' N) (h z) = D z :=
    h2 (g1 _ (mem_image_of_mem h hz)).1 (mem_image_of_mem D hz)
      (by rw [(g1 _ (mem_image_of_mem h hz)).2, h3 z hz])
  simp only [h4, D.symm_apply_apply]

end MLC.Str
