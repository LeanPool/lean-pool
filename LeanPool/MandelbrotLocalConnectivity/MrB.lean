/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MrA
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.BersRB
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.Existence

/-! # The measurable Riemann mapping theorem for smooth structures

`smoothMRMT : CoverFacts.SmoothMRMT`, from the measurable Riemann mapping theorem of the project
of Li and Luo (`NoWanderingDomains.mrmt_exists`).

Let `g` be smooth on the open set `U`, with positive Jacobian and dilatation at most `κ`, and let
`w` be the quasiconformal map of the plane whose Beltrami coefficient is that of `g` on `U` and
`0` elsewhere.
Near a point of `U` let `s` be the smooth inverse of `g`. Then `φ = w ∘ s` is metrically
quasiconformal (`mqc_comp`), and complex differentiable almost everywhere, because `w` and `g`
have the same coefficient.
So `φ` is holomorphic (`Gehr.MQc.holomorphic'`) and injective. Hence `w = φ ∘ g` is smooth with
positive Jacobian at every point of `U`, and `g ∘ w⁻¹ = φ⁻¹` is holomorphic. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal ComplexConjugate ContDiff

namespace MLC.Mr
open MLC.Slod MLC.Gehr MLC.BersR
open MLC.Pseudo (QR)
open NoWanderingDomains

/-! ## 1. The coefficient of a smooth map -/

lemma dz_ne_zero {g : ℂ → ℂ} {z : ℂ} (h : 0 < (fderiv ℝ g z).det) : dz g z ≠ 0 := fun h0 => by
  rw [BersR.det_eq, h0, norm_zero] at h
  nlinarith [sq_nonneg ‖dzbar g z‖]

/-- the bound of the coefficient by the dilatation -/
lemma norm_dzbar_le {g : ℂ → ℂ} {z : ℂ} {κ : ℝ} (hκ : 1 ≤ κ) (h : 0 < (fderiv ℝ g z).det)
    (hq : QR κ (fderiv ℝ g z)) : ‖dzbar g z‖ ≤ (κ - 1) / (κ + 1) * ‖dz g z‖ :=
  by
  have ha := norm_pos_iff.2 (dz_ne_zero h)
  have hb := norm_nonneg (dzbar g z)
  obtain ⟨v, -, hv, -, hv2, -⟩ := exists_dirs (dz g z) (dzbar g z)
  rw [wir_dz] at hv2
  have h1 : ‖dz g z‖ + ‖dzbar g z‖ ≤ ‖fderiv ℝ g z‖ := by
    rw [← hv2]; simpa [hv] using (fderiv ℝ g z).le_opNorm v
  have h2 : (‖dz g z‖ + ‖dzbar g z‖) ^ 2 ≤ κ * (‖dz g z‖ ^ 2 - ‖dzbar g z‖ ^ 2) := by
    rw [← BersR.det_eq]; exact (pow_le_pow_left₀ (by positivity) h1 2).trans hq
  have h3 : ‖dz g z‖ + ‖dzbar g z‖ ≤ κ * (‖dz g z‖ - ‖dzbar g z‖) :=
    by
    refine le_of_mul_le_mul_left ?_ (show 0 < ‖dz g z‖ + ‖dzbar g z‖ by positivity)
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- the Beltrami coefficient of a smooth map on an open set, extended by `0` -/
theorem exists_coeff {κ : ℝ} {U : Set ℂ} {g : ℂ → ℂ} (hκ : 1 ≤ κ) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hd : ∀ z ∈ U, 0 < (fderiv ℝ g z).det ∧ QR κ (fderiv ℝ g z)) :
    ∃ b : BeltramiCoeff,
      (∀ z ∈ U, dzbar g z = b.μ z * dz g z) ∧
        (∀ z ∉ U, b.μ z = 0) ∧ b.normInf ≤ (κ - 1) / (κ + 1) :=
  by
  classical
  have hk0 : 0 ≤ (κ - 1) / (κ + 1) := div_nonneg (by linarith) (by linarith)
  have hk1 : (κ - 1) / (κ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1 : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have h2 : ∀ v, ContinuousOn (fun z => fderiv ℝ g z v) U := fun v =>
    h1.clm_apply continuousOn_const
  have h3 : ContinuousOn (dz g) U :=
    continuousOn_const.mul ((h2 1).sub (continuousOn_const.mul (h2 I)))
  have h4 : ContinuousOn (dzbar g) U :=
    continuousOn_const.mul ((h2 1).add (continuousOn_const.mul (h2 I)))
  set μ : ℂ → ℂ := U.piecewise (fun z => dzbar g z / dz g z) fun _ => 0 with hμ
  have hμU : ∀ z ∈ U, μ z = dzbar g z / dz g z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hμn : ∀ z ∉ U, μ z = 0 := fun z hz => piecewise_eq_of_notMem _ _ _ hz
  have hbd : ∀ z, ‖μ z‖ ≤ (κ - 1) / (κ + 1) := fun z =>
    by
    by_cases hz : z ∈ U
    · rw [hμU z hz, norm_div, div_le_iff₀ (norm_pos_iff.2 (dz_ne_zero (hd z hz).1))]
      exact norm_dzbar_le hκ (hd z hz).1 (hd z hz).2
    · rw [hμn z hz, norm_zero]; exact hk0
  have hb : eLpNormEssSup μ volume ≤ ENNReal.ofReal ((κ - 1) / (κ + 1)) :=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hbd)
  refine
    ⟨⟨μ,
        (h4.div h3 fun z hz => dz_ne_zero (hd z hz).1).measurable_piecewise
          continuousOn_const hU.measurableSet,
        hb.trans_lt (by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hk1)⟩,
      fun z hz => ?_, hμn, ENNReal.toReal_le_of_le_ofReal hk0 hb⟩
  rw [show (⟨μ, _, _⟩ : BeltramiCoeff).μ z = _ from hμU z hz,
    div_mul_cancel₀ _ (dz_ne_zero (hd z hz).1)]

/-! ## 2. The local form -/

/-- a smooth local inverse with bi-Lipschitz bounds -/
lemma local_inverse {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) (hd : (fderiv ℝ g z₀).det ≠ 0) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (c C : ℝ), (∀ z, e z = g z) ∧ z₀ ∈ e.source ∧ e.source ⊆ U ∧
        0 < c ∧ ∀ a ∈ e.target, ∀ b ∈ e.target, c * ‖a - b‖ ≤ ‖e.symm a - e.symm b‖ ∧ ‖e.symm a -
        e.symm b‖ ≤ C * ‖a - b‖ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ∞ g z₀ := hg.contDiffAt (hU.mem_nhds hz₀)
  set A := (fderiv ℝ g z₀).toContinuousLinearEquivOfDetNeZero hd
  have hA : HasFDerivAt g (A : ℂ →L[ℝ] ℂ) z₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact (hc.differentiableAt
        hn).hasFDerivAt
  set e₀ := hc.toOpenPartialHomeomorph g hA hn with he₀
  have h0 : z₀ ∈ e₀.source := hc.mem_toOpenPartialHomeomorph_source hA hn
  have h1 : g z₀ ∈ e₀.target := hc.image_mem_toOpenPartialHomeomorph_target hA hn
  have h2 : ContDiffAt ℝ ∞ e₀.symm (g z₀) := hc.to_localInverse hA hn
  obtain ⟨K₁, t₁, ht₁, k₁⟩ := (hc.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, k₂⟩ := (h2.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  -- shrink the source
  set V : Set ℂ := interior t₁ ∩ U ∩ (e₀.source ∩ e₀ ⁻¹' interior t₂) with hV
  have hVo : IsOpen V := (isOpen_interior.inter hU).inter (e₀.isOpen_inter_preimage isOpen_interior)
  have hVs : V ⊆ e₀.source := fun z hz => hz.2.1
  refine ⟨e₀.restrOpen V hVo, (K₁ + 1 : ℝ)⁻¹, K₂, fun z => rfl, ?_, ?_, by positivity, ?_⟩
  · rw [e₀.restrOpen_source]
    exact ⟨h0, ⟨mem_interior_iff_mem_nhds.2 ht₁, hz₀⟩, h0, mem_interior_iff_mem_nhds.2 ht₂⟩
  · rw [e₀.restrOpen_source]; exact fun z hz => hz.2.1.2
  · have key : ∀ a ∈ (e₀.restrOpen V hVo).target, a ∈ t₂ ∧ e₀.symm a ∈ t₁ ∧ g (e₀.symm a) = a :=
      fun a ha => by
      have h3 := (e₀.restrOpen V hVo).map_target ha
      have h4 : g (e₀.symm a) = a := (e₀.restrOpen V hVo).right_inv ha
      rw [e₀.restrOpen_source] at h3
      have h5 : e₀.symm a ∈ V := h3.2
      refine ⟨?_, interior_subset h5.1.1, h4⟩
      have h6 : g (e₀.symm a) ∈ interior t₂ := h5.2.2
      rw [h4] at h6; exact interior_subset h6
    intro a ha b hb
    obtain ⟨a1, a2, a3⟩ := key a ha
    obtain ⟨b1, b2, b3⟩ := key b hb
    have h5 := k₁.dist_le_mul _ a2 _ b2
    have h6 := k₂.dist_le_mul _ a1 _ b1
    rw [a3, b3, dist_eq_norm, dist_eq_norm] at h5
    rw [dist_eq_norm, dist_eq_norm] at h6
    refine ⟨?_, h6⟩
    change _ ≤ ‖e₀.symm a - e₀.symm b‖
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (e₀.symm a - e₀.symm b)]

/--
**a quasiconformal map with the coefficient of a smooth map `g` is `φ ∘ g` locally, with `φ`
holomorphic and injective**
-/
theorem local_factor {w : ℂ → ℂ} {b : BeltramiCoeff} (hw : IsQCAnalytic w b) {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hd : ∀ z ∈ U, 0 < (fderiv ℝ g z).det) (hb : ∀ z ∈ U, dzbar g z = b.μ z * dz g z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ (φ : ℂ → ℂ) (N : Set ℂ),
      IsOpen N ∧
        g z₀ ∈ N ∧ DifferentiableOn ℂ φ N ∧ InjOn φ N ∧ ∀ᶠ z in 𝓝 z₀, w z = φ (g z) :=
  by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨e, c, C, he, h0, hs, hc, hL⟩ := local_inverse hU hg hz₀ (hd z₀ hz₀).ne'
  obtain ⟨S, hS, hq⟩ := wq_of_analytic hw
  obtain ⟨H, hM⟩ :=
    mqc_comp hw.1.1.continuous hw.1.1.injective (by linarith) hq e.open_target hc hL
  have hgd : ∀ z ∈ U, DifferentiableAt ℝ g z := fun z hz =>
    (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt hn
  refine
    ⟨fun z => w (e.symm z), e.target, e.open_target, by rw [← he]; exact e.map_source h0,
      hM.holomorphic' e.open_target Subset.rfl ?_, hM.inj, ?_⟩
  · -- almost everywhere the two derivatives are proportional
    have h1 : ∀ᵐ z, DifferentiableAt ℝ w z ∧ dzbar w z = b.μ z * dz w z :=
      (IsQCAnalytic.ae_differentiableAt hw).and hw.2.2
    have h2 :
      volume (g '' ({z | ¬(DifferentiableAt ℝ w z ∧ dzbar w z = b.μ z * dz w z)} ∩ U)) =
        0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun z hz => (hgd z hz.2).differentiableWithinAt)
        (measure_mono_null inter_subset_left (ae_iff.1 h1))
    rw [ae_restrict_iff' e.open_target.measurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz hzt
    set p := e.symm z with hp
    have hpU : p ∈ U := hs (e.map_target hzt)
    have hpz : g p = z := by rw [← he]; exact e.right_inv hzt
    obtain ⟨d1, d2⟩ : DifferentiableAt ℝ w p ∧ dzbar w p = b.μ p * dz w p :=
      by
      by_contra hcon
      exact hz ⟨p, ⟨hcon, hpU⟩, hpz⟩
    have ha := dz_ne_zero (hd p hpU)
    set A := (fderiv ℝ g p).toContinuousLinearEquivOfDetNeZero (hd p hpU).ne' with hA
    have hA1 : HasFDerivAt e (A : ℂ →L[ℝ] ℂ) (e.symm z) := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero,
        show (e : ℂ → ℂ) = g from funext he];
      exact (hgd p hpU).hasFDerivAt
    have h3 := d1.hasFDerivAt.comp z (e.hasFDerivAt_symm hzt hA1)
    refine
      (hasFDerivAt_of_restrictScalars ℝ (f' :=
          ContinuousLinearMap.toSpanSingleton ℂ (dz w p / dz g p)) h3 ?_).differentiableAt
    ext1 v
    have h4 : fderiv ℝ g p (A.symm v) = v := A.apply_symm_apply v
    have h5 : ∀ u, fderiv ℝ w p u = dz w p / dz g p * fderiv ℝ g p u := fun u => by
      rw [← wir_dz w, ← wir_dz g, wir_apply, wir_apply, d2, hb p hpU]; field_simp
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [h5, h4, smul_eq_mul, mul_comm]
  · filter_upwards [e.open_source.mem_nhds h0] with z hz
    rw [← he, e.left_inv hz]

/-! ## 3. The theorem -/

/-- **the measurable Riemann mapping theorem for smooth structures** -/
theorem smoothMRMT : CoverFacts.SmoothMRMT :=
  by
  intro κ U g hκ hU hg hd
  obtain ⟨b, hb, -, -⟩ := exists_coeff hκ hU hg hd
  obtain ⟨f, hf⟩ := mrmt_exists b
  set w : ℂ ≃ₜ ℂ := hf.1.1.homeomorph f with hw
  have hwf : ∀ z, w z = f z := fun z => rfl
  have key := fun z (hz : z ∈ U) => local_factor hf hU hg (fun z hz => (hd z hz).1) hb hz
  have h1 : ∀ z ∈ U, ContDiffAt ℝ ∞ w z ∧ 0 < (fderiv ℝ w z).det ∧ QR κ (fderiv ℝ w z) :=
    fun z hz => by
    obtain ⟨φ, N, hN, hzN, h2, h3, h4⟩ := key z hz
    exact
      CoverFacts.comp_dil (P := φ) (W := g) (Q := id) (h2.analyticAt (hN.mem_nhds hzN))
        (Koebe.deriv_ne_zero_of_injOn hN h2 h3 hzN) analyticAt_id (by simp)
        (hg.contDiffAt (hU.mem_nhds hz)) (hd z hz) h4
  refine ⟨w, fun z hz => (h1 z hz).1.contDiffWithinAt, fun z hz => (h1 z hz).2, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨φ, N, hN, hzN, h2, h3, h4⟩ := key z hz
  have h5 : w.symm (w z) = z := w.symm_apply_apply z
  have hc : ContinuousAt w.symm (w z) := w.symm.continuous.continuousAt
  refine
    (HasDerivAt.of_local_left_inverse (f := φ) (g := fun u => g (w.symm u)) (f' :=
        deriv φ (g z)) (a := w z) ?_ ?_ (Koebe.deriv_ne_zero_of_injOn hN h2 h3 hzN)
        ?_).differentiableAt.differentiableWithinAt
  · exact
      ContinuousAt.comp (g := g)
        (by rw [h5]; exact (hg.contDiffAt (hU.mem_nhds hz)).continuousAt) hc
  · rw [h5]; exact (h2.differentiableAt (hN.mem_nhds hzN)).hasDerivAt
  · have h6 : Tendsto w.symm (𝓝 (w z)) (𝓝 z) := by simpa only [h5] using hc.tendsto
    filter_upwards [h6.eventually h4] with u hu
    rw [← hu]; exact w.apply_symm_apply u

end MLC.Mr
