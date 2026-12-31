/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.ComplexShells

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Band limits and energy bound for cut Bessel function at a real place. -/

@[expose] public section

namespace GRH

open scoped WithCStarModule

open Matrix MeasureTheory Measure Fintype Real ENNReal InnerProductSpace Finset IsCutBessel Function
  Norms.L2Operator Level Gauge Filter Topology Place
variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

variable (F) in
/-- The vector Ξ(p) = ω(p)J_F(γ_p) (`normCorrelation`), with γ_p = w_{(p₁,…,p_ϱ)}·w_ϱ(p_n/min(1,
|p_n|)), n = ϱ+1, and w_ϱ the boost `cellChart`. -/
noncomputable def sieveVector p := normCorrelation (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

include hF
attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm

/-- If F satisfies `IsCutBessel`, the normalised Bessel integral Ξ(p) = `sieveVector` F p is a
continuous function of p. -/
lemma IsCutBessel.continuous_sieveVector : Continuous (sieveVector F) := .of_at fun p ↦ by
  obtain ⟨L, hL, head, _, _⟩ := hF.exists_gauge_isHead 𝔰.ϱ p p 0
  let Γ := hF.gauge (show ρ ≤ L + 1 by linarith)
  have charts : Continuous fun c : (ℕ → ℂˣ) × 𝔰.G₁ ↦ cellChart 𝔰 𝔰.ϱ (c.1 𝔰.ϱ) := by
    refine continuous_U_iff_matrix.2 (.congr ?_ fun _ ↦ by simp [cellChart, field]; rfl)
    fun_prop (disch := simp [ne_of_gt])
  have nearby : ∀ᶠ c : ℕ → ℂˣ in 𝓝 p, Γ.IsHead 𝔰.ϱ c := by
    refine (Set.finite_Iic _).eventually_all.2 fun i l ↦ ?_
    have h : ‖(∏ a ∈ range i, p a)⁻¹.val‖ ≤ L ^ 1 := head i l
    have spread : ‖(∏ a ∈ range i, p a)⁻¹.val‖ < L + 1 := h.trans_lt (by simp)
    have partialProduct : ContinuousAt
        (fun a : ℕ → ℂˣ ↦ (∏ k ∈ range i, a k)⁻¹.val) p := by fun_prop
    simpa only [Γ, RealPlaceSizes.gauge, Set.mem_ofPred_eq, pow_one] using
      partialProduct.norm.eventually_le_const spread
  let g (i : I × I) (c : ℕ → ℂˣ) (x : 𝔰.G₁) : ℂ :=
    F x i.1 * star (F ((weylElem 𝔰.ϱ c * cellChart 𝔰 𝔰.ϱ (c 𝔰.ϱ))⁻¹ * x) i.2)
  have integralContinuous (i : I × I) : ContinuousAt (fun c ↦ ∫ x, g i c x) p := by
    refine (continuousOn_integral_of_compact_support (μ := (volume : Measure 𝔰.G₁))
      (Γ.isCompact_hasMatSize (j := 60 * 𝔰.n ^ 2)) ?_ ?_).continuousAt nearby
    · apply Continuous.continuousOn
      dsimp [Function.uncurry, g]
      fun_prop (disch := simp [ne_of_gt])
    · intro c x hc outside
      by_contra nonzero
      exact outside (Γ.hasMatSize_of_ne_zero hF.isCut_complexLevel hc cellChart_mem
        (fun zero ↦ nonzero (by
          dsimp [g]
          rw [zero]
          simp)) (fun zero ↦ nonzero (by
          dsimp [g]
          rw [zero]
          simp)))
  unfold sieveVector normCorrelation besselCorrelation
  refine ContinuousAt.smul (M := ℝ) (by fun_prop) ?_
  exact (PiLp.continuous_toLp ..).continuousAt.comp (continuousAt_pi.2 integralContinuous)

private lemma IsCutBessel.inner_embedH (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x y : 𝔰.G₁) :
    ⟪F (embedH u * x), F (embedH u * y)⟫_ℂ = ⟪F x, F y⟫_ℂ := by
  have B : IsBesselFunction rep F := hF.isBesselFunction .cut
  rw [B.map_H, B.map_H]
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary
    (besselValueRep rep u).property _ _

private lemma IsCutBessel.top_band_step [Nonempty I] (p q : ℕ → ℂˣ) (ξ : ℂ) :
    let integrand (z : ℂ) := wave (ξ * z) *
      ⟪sieveVector F (update p 𝔰.ϱ (unitOrOne z)),
        sieveVector F (update q 𝔰.ϱ (unitOrOne z))⟫_ℂ
    Integrable integrand ∧ ∫ z, integrand z = hF.formConst *
      hF.complexLevel.floorForm 𝔰.ϱ p q F
        (fun z : 𝔰.G₁ ↦ wave (ξ * realFrameGram z 𝔰.top 𝔰.top)) := by
  obtain ⟨_, v, _, _⟩ := hF.haarRatio_spec
  obtain ⟨L, hL, x, y, _⟩ := hF.exists_gauge_isHead 𝔰.ϱ p q 0
  let Γ := hF.gauge hL
  have c := hF.isCut_complexLevel
  have B := hF.isBesselFunction .cut
  refine integral_succ_floor_eq Γ c 𝔰.top ξ (hF.lintegral_formMajorant_ne_top le_rfl)
    (hF.complexLevel.measureH_spec.1.mono unitriGroup_inf_floorGroup_last.ge) (by simp)
    ((ite_eq_right (by simp)).trans (ite_eq_left rfl)) (Place.ae_isUnit.mono fun
      | _, ⟨z, rfl⟩ => ?_)
  by_cases! hl : ‖z.val‖ ≤ 1
  · simp [sieveVector, hl, hF.k_eq]
  let (a : ℕ) : SFinite (heisenbergMeasure a ∗ₘ hF.complexLevel.floorMeasure a) := by
    unfold Measure.mconv
    infer_instance
  have grouped : hF.complexLevel.stackMeasure 𝔰.ϱ 2 ∗ₘ
      hF.complexLevel.stackMeasure 0 𝔰.ϱ = hF.complexLevel.groupMeasure := by
    simpa only [zero_add] using (descConv_add (σ := fun a ↦
      heisenbergMeasure a ∗ₘ hF.complexLevel.floorMeasure a) 𝔰.ϱ 2 0).symm
  erw [← stackMeasure_top, grouped, v]
  simp only [sieveVector, normCorrelation, unitOrOne_val, update_self, weylElem_update,
    inner_smul_right_eq_smul, inner_smul_left_eq_smul, cellChart_mem,
    inner_besselCorrelation _ c F.continuous_toFun x y, _root_.mul_inv_rev, inner_conj_symm,
    Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_prod, ← mul_assoc _ _ (integral ..), ne_eq, Fin.val_last, cellDensity,
    lt_self_iff_false, ↓reduceIte, sphereDensity, toReal_mul, realFrameGram_cellChart hl,
    complexPlace_ψ_apply, map_mul, prod_smul_right, prod_smul_left, weylRatio,
    integral_smul_measure]
  rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
  have integralEquality : (∫ z' : 𝔰.G₁ × 𝔰.G₁,
      ⟪F z'.2, F (z'.2 * z'.1)⟫_ℂ *
        ⟪F ((cellChart 𝔰 𝔰.ϱ z)⁻¹ * (weylElem 𝔰.ϱ q)⁻¹ * (z'.2 * z'.1)),
          F ((cellChart 𝔰 𝔰.ϱ z)⁻¹ * (weylElem 𝔰.ϱ p)⁻¹ * z'.2)⟫_ℂ
            ∂(volume : Measure 𝔰.G₁).prod volume) =
      ∫ z' : 𝔰.G₁ × 𝔰.G₁, hF.complexLevel.formIntegrandOne (𝔰.ϱ + 1) F z'.1
        ((weylElem 𝔰.ϱ q)⁻¹ * weylElem 𝔰.ϱ p)
        (weylElem 𝔰.ϱ p * cellChart 𝔰 𝔰.ϱ z) z'.2 ∂(volume : Measure 𝔰.G₁).prod volume := by
    congr 1
    funext pair
    have translate (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (y : 𝔰.G₁) :
        (weylElem 𝔰.ϱ q)⁻¹ * (weylElem 𝔰.ϱ p *
          (embedH k * ((cellChart 𝔰 𝔰.ϱ z)⁻¹ * ((weylElem 𝔰.ϱ p)⁻¹ * y)))) =
        embedH k * ((cellChart 𝔰 𝔰.ϱ z)⁻¹ * ((weylElem 𝔰.ϱ q)⁻¹ * y)) := by
      have head : (cellChart 𝔰 𝔰.ϱ z)⁻¹ ∈ GT 𝔰.ϱ := inv_mem cellChart_mem
      simp only [weylElem_mul_left_comm (embedH_mem_floorGroup k),
        weylElem_mul_left_comm head, mul_inv_cancel_left]
    simp (disch := fun_prop) [formIntegrandOne, descConv, integral_map,
      mul_assoc, translate, hF.inner_embedH]
  dsimp only [Function.comp_apply]
  rw [integralEquality]
  let N (r : ℕ → ℂˣ) : ℝ := √𝔰.openCellConst * √(‖z.val‖ ^ 2 - 1) ^ (𝔰.k - 1) /
    card I * ∏ a ∈ range 𝔰.ϱ, ‖(update r 𝔰.ϱ z a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))
  have constants : N q * N p = hF.formConst * ((hF.complexLevel.headDensity 𝔰.ϱ p q).toReal *
      (cellDensity 𝔰 𝔰.ϱ z).toReal * (hF.haarRatio.toReal * hF.haarRatio.toReal)) := by
    have density : (cellDensity 𝔰 𝔰.ϱ z).toReal =
        2 * π ^ 𝔰.k / (𝔰.k - 1).factorial * max (‖z.val‖ ^ 2 - 1) 0 ^ (𝔰.k - 1) := by
      rw [cellDensity, ite_eq_right (lt_irrefl _), toReal_ofReal (by positivity), posPart_def]
    rw [density]
    simp [N, headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div, ← sqrt_eq_rpow,
      mul_pow, prod_mul_distrib]
    grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  congr 1
  rw [show wave (ξ * z) = Complex.exp (ξ * z - (starRingEnd ℂ) ξ * (starRingEnd ℂ) z) by
    rw [wave, map_mul]]
  have coerced := congrArg (fun r : ℝ ↦ (r : ℂ)) constants
  push_cast [N] at coerced
  rw [coerced]
  simp [cellDensity, mul_assoc, mul_left_comm, mul_comm]

private lemma IsCutBessel.full_bessel : Place.IsBessel W 1 := by
  have hW : IsBesselFunction rep W := hF.isBesselFunction .full
  refine ⟨hW.toIsBoundedMeasurable, fun u hu y ↦ ?_⟩
  rw [Units.val_one, one_mul]
  change W (u * y) = wave (simpleRootSum u) • W y
  exact hW.map_U u hu y

private lemma IsCutBessel.error_bessel : Place.IsBessel (⇑F - ⇑W) 1 := by
  have B : IsBesselFunction rep F := hF.isBesselFunction .cut
  have hW : IsBesselFunction rep W := hF.isBesselFunction .full
  obtain ⟨_, _, a⟩ := B.toIsBoundedMeasurable
  obtain ⟨_, _, d⟩ := hW.toIsBoundedMeasurable
  refine (⟨⟨by fun_prop, _,
    (norm_sub_le_of_le (a _) <| d ·)⟩, by
      intro u hu y
      rw [Units.val_one, one_mul]
      change F (u * y) - W (u * y) = wave (simpleRootSum u) • (F y - W y)
      rw [B.map_U u hu y, hW.map_U u hu y, smul_sub]⟩ :
    Place.IsBessel (⇑F - ⇑W) 1)

private lemma IsCutBessel.band_pairing (V : 𝔰.G₁ → EuclideanSpace ℂ I)
    (hV : Place.IsBessel V 1) :
    hF.complexLevel.IsPairingKernel 0 (translatePairing F V 1) 1 := by
  simpa [weylRatio] using
    hF.gauge.isPairingKernel_translatePairing hF.isCut_complexLevel hV 0 1 1

private lemma IsCutBessel.band_schur {deg : ℝ} (hS : SchurLe W (.ofReal deg⁻¹ * card I)) :
    let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
    ∫⁻ (x : 𝔰.G₁), ‖δ x‖ₑ ^ 2 ≤ hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) := by
  have B : IsBesselFunction rep F := hF.isBesselFunction .cut
  have hW : IsBesselFunction rep W := hF.isBesselFunction .full
  obtain ⟨_, _, H, _⟩ := hF.haarRatio_spec
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  have k' := hF.band_pairing W hF.full_bessel
  have insertIdentity : Measurable (fun x : 𝔰.G₁ ↦ ((1 : 𝔰.G₁), x)) :=
    measurable_const.prodMk measurable_id
  have joint : StronglyMeasurable (fun x : 𝔰.G₁ × 𝔰.G₁ ↦
      hF.complexLevel.upperPairing 0 (translatePairing F W 1) x.1 x.2) :=
    Level.IsPairingKernel.stronglyMeasurable_upperPairing (R := ℂ) (l := 0)
      (F := hF.complexLevel) k'
  have deltaMeasurable : Measurable δ := (joint.comp_measurable insertIdentity).measurable
  apply lintegral_le_of_forall_fin_meas_le (μ := (volume : Measure 𝔰.G₁))
  intro A hA finite
  let ν := hF.complexLevel.upperMeasure 0
  obtain ⟨C, finiteC, boundC⟩ := k'.exists_lintegral_le 0
  let β := A.indicator fun z ↦ star (δ z)
  let _ : Fact ((volume : Measure 𝔰.G₁) A < ∞) := ⟨finite.lt_top⟩
  have βmeas : Measurable β := (continuous_star.measurable.comp deltaMeasurable).indicator hA
  have bounded (q : ℝ≥0∞) : MemLp β q := (memLp_indicator_iff_restrict hA.nullMeasurableSet).2
    (.star (.of_eNorm_bound deltaMeasurable.aestronglyMeasurable finiteC.ne
      (.of_forall fun y ↦ (eNorm_integral_le_lintegral_eNorm _).trans (boundC 1 y))))
  have integrableβ := memLp_one_iff_integrable.1 (bounded 1)
  let conv (z : 𝔰.G₁) := ∫ y, β y • W (z * y)
  have convMeas : StronglyMeasurable conv := by
    have integrand : StronglyMeasurable ↿(fun z y : 𝔰.G₁ ↦ β y • W (z * y)) := by
      fun_prop
    exact integrand.integral_prod_right
  let moment := ∫⁻ y, ‖β y‖ₑ ^ 2
  have momentEq : moment = .ofReal (∫ y, ‖β y‖ ^ 2) :=
    lintegral_enorm_sq integrableβ (bounded ⊤)
  have finiteMoment : moment ≠ ∞ := momentEq.trans_ne coe_ne_top
  have restrictEq : ∫⁻ x in A, ‖δ x‖ₑ ^ 2 = moment := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ A <;> simp [β, hy]
  rw [restrictEq]
  by_cases zeroMoment : moment = 0
  · simp [zeroMoment]
  let pair (y z : 𝔰.G₁) := β y * ⟪F z, W (z * y)⟫_ℂ
  have boundInner (y : 𝔰.G₁) : ∫⁻ z, ‖⟪F z, W (z * y)⟫_ℂ‖ₑ ∂ν ≤ C := by
    simpa only [translatePairing, mul_one, one_mul] using! boundC 1 y
  have integrablePair : Integrable ↿pair ((volume : Measure 𝔰.G₁).prod ν) := by
    refine ⟨?_, (lintegral_prod_le _).trans_lt ?_⟩
    · unfold pair
      fun_prop
    change (∫⁻ y, ∫⁻ z, ‖β y * ⟪F z, W (z * y)⟫_ℂ‖ₑ ∂ν) < ∞
    simp only [eNorm_mul, lintegral_const_mul' _ _ eNorm_ne_top]
    grw [boundInner, lintegral_mul_const' _ _ finiteC.ne]
    finiteness [finiteC.ne, integrableβ.2]
  have momentLe : moment ≤ ‖∫ y, β y * δ y‖ₑ := by
    rw [momentEq]
    grw [ofReal_le_eNorm, ← Complex.ofRealLI.eNorm_map, ← LinearIsometry.integral_comp_comm]
    refine le_of_eq (congrArg _ (integral_congr_ae (.of_forall fun y ↦ ?_)))
    by_cases hy : y ∈ A <;> simp [β, hy, RCLike.conj_mul]
  have pairEq : (∫ y, β y * δ y) = ∫ z, ⟪F z, conv z⟫_ℂ ∂ν := by
    calc
      _ = (∫ y, (∫ z, pair y z ∂ν) ∂(volume : Measure 𝔰.G₁)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [δ, upperPairing, translatePairing, one_mul, mul_one, pair, ν,
          integral_const_mul]
      _ = (∫ z, (∫ y, pair y z ∂(volume : Measure 𝔰.G₁)) ∂ν) :=
        integral_integral_swap integrablePair
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp [pair, conv, ← inner_smul_right, integral_inner, hW.integrable_smul integrableβ]
  have boundMoment : moment ≤ ∫⁻ z, ‖F z‖ₑ * ‖conv z‖ₑ ∂ν := by
    grw [momentLe, pairEq, eNorm_integral_le_lintegral_eNorm]
    exact lintegral_mono fun z ↦ by
      simp [eNorm, ← ENNReal.coe_mul, nnNorm_inner_le_nnNorm]
  have Fsquare : (∫⁻ z, ‖F z‖ₑ ^ 2 ∂ν) ≤ hF.haarRatio * card I := by
    grw [H _ (by fun_prop) ?_, hF.lintegral_sq_cut_le]
    intro g hg z
    change ‖F (g * z)‖ₑ ^ 2 = ‖F z‖ₑ ^ 2
    rw [B.enorm_besselS_mul (mem_unitriGroup_of_mem_besselU hg)]
  have convEnergyMeas : Measurable (fun z : 𝔰.G₁ ↦ ‖conv z‖ₑ ^ 2) := by
    fun_prop
  have convSquare : (∫⁻ z, ‖conv z‖ₑ ^ 2 ∂ν) ≤
      hF.haarRatio * ((.ofReal deg⁻¹ * card I) * moment) := by
    grw [H _ convEnergyMeas ?_, hS β integrableβ]
    intro g hg z
    change ‖∫ y, β y • W ((g * z) * y)‖ₑ ^ 2 = _
    rw [hW.enorm_integral_besselS_mul (mem_unitriGroup_of_mem_besselU hg)]
  have estimate : moment * moment ≤
      (hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)) * moment := by
    calc
      _ ≤ (∫⁻ z, ‖F z‖ₑ * ‖conv z‖ₑ ∂ν) ^ 2 := by grw [← sq, boundMoment]
      _ ≤ (∫⁻ z, ‖F z‖ₑ ^ 2 ∂ν) * (∫⁻ z, ‖conv z‖ₑ ^ 2 ∂ν) :=
        sq_lintegral_le (by fun_prop) convEnergyMeas.aemeasurable fun z ↦ (mul_pow ..).le
      _ ≤ (hF.haarRatio * card I) * (hF.haarRatio * ((.ofReal deg⁻¹ * card I) * moment)) := by
        gcongr
      _ = _ := by ring
  calc
    moment = moment * moment / moment := (ENNReal.mul_div_cancel_right'
      (fun h ↦ (zeroMoment h).elim) (fun h ↦ (finiteMoment h).elim)).symm
    _ ≤ _ := ENNReal.div_le_of_le_mul estimate

private lemma IsCutBessel.band_comparison (p q : ℕ → ℂˣ) (x : 𝔰.G₁) :
    let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
    hF.complexLevel.formModulus 0 p q F x 1 ≤
      ‖δ x‖ₑ ^ 2 + 2 * hF.complexLevel.formMajorant 0 p q F (F - W) x := by
  have c := hF.isCut_complexLevel
  let Γ := hF.gauge
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  have k := hF.band_pairing F c.toIsBessel
  have error := hF.band_pairing (⇑F - ⇑W) hF.error_bessel
  change hF.complexLevel.formModulus 0 p q F x 1 ≤
    ‖δ x‖ₑ ^ 2 + 2 * hF.complexLevel.formMajorant 0 p q F (F - W) x
  simp only [formModulus, ne_eq, descConv, ← formIntegrandOne_eq Γ c, weylRatio, weylElem_zero,
    inv_one, mul_one, lintegral_dirac, formMajorant, one_mul]
  grw [← k.enorm_upperPairing_le, ← error.enorm_upperPairing_le, Eq.trans (a := δ x) (by simp [δ])
    (integral_sub (k.integrable_upperMeasure 0 1 x) (error.integrable_upperMeasure 0 1 x)),
    ← toReal_le_toReal, toReal_add] <;>
    simp only [formIntegrandOne, upperPairing, upperMeasure, tsub_zero, translatePairing,
      mul_one, one_mul, inv_one, eNorm_mul, RCLike.eNorm_conj, toReal_mul, toReal_eNorm, ne_eq,
      Pi.sub_apply, CStarModule.inner_sub_right, toReal_pow, toReal_ofNat, pow_eq_top_iff,
      eNorm_ne_top, OfNat.ofNat_ne_zero, not_false_eq_true, and_true, ofNat_ne_top, mul_ne_top,
      add_eq_top, or_self]
  grw [← abs_norm_sub_norm_le, sq_abs, sub_sq]; nlinarith


private lemma IsCutBessel.band_energy [Nonempty I] {deg}
    (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
    (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) (p q : ℕ → ℂˣ) :
    ‖hF.formConst * hF.complexLevel.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  have b2 := hF.two_le_b
  obtain ⟨⟨ratioNonzero, ratioFinite⟩, v, _, l⟩ := hF.haarRatio_spec
  let Γ := hF.gauge
  have V := hF.error_bessel
  have schur : (∫⁻ x, ‖δ x‖ₑ ^ 2) ≤
      hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) := hF.band_schur hS
  have comparison := hF.band_comparison p q
  have insertIdentity : Measurable (fun x : 𝔰.G₁ ↦ ((1 : 𝔰.G₁), x)) :=
    measurable_const.prodMk measurable_id
  have k' := hF.band_pairing W hF.full_bessel
  have joint : StronglyMeasurable (fun x : 𝔰.G₁ × 𝔰.G₁ ↦
      hF.complexLevel.upperPairing 0 (translatePairing F W 1) x.1 x.2) :=
    Level.IsPairingKernel.stronglyMeasurable_upperPairing (R := ℂ) (l := 0)
      (F := hF.complexLevel) k'
  have deltaMeasurable : Measurable δ := (joint.comp_measurable insertIdentity).measurable
  let ε := b⁻¹ ^ (5 * 𝔰.r ^ 2)
  have ε0 : 0 ≤ ε := by
    dsimp [ε]
    positivity
  have head (p : ℕ → ℂˣ) : Γ.IsHead 0 p := by
    simp [Size.IsHead, Size.zero_one_mem_ofSize]
  have near {y : 𝔰.G₁} (_ : (⇑F - ⇑W) y ≠ 0) : hF.complexLevel.IsNear 0 y :=
    ⟨y⁻¹, by simp [hF.ten_le.trans']⟩
  have errorBound := hF.formConst_mul_lintegral_le (L := ρ) (t := 1) (ε := ε)
    (j := 0) (f := hF.complexLevel.formMajorant 0 p q F (F - W)) zero_le V hF.lintegral_sq_sub_le
    ε0 (head p) (head q) near le_rfl le_rfl (fun h ↦ (lt_irrefl 1 h).elim)
  simp only [headDensity, prod_range_zero, one_mul, one_pow, mul_one, div_one] at errorBound
  have scaledError : 2 * (𝔰.bandConst * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) * ε) ≤
      b⁻¹ ^ 10 / deg := by
    dsimp [ε]
    grw [(le_div_iff₀' hd).2 hD, b2]
    · simp only [card_sum, Fintype.card_fin, hF.k_eq, card_unique, hF.rho_eq, ← pow_mul, inv_pow,
        fieldLe, ← pow_add]
      gcongr <;> try bound [hF.ten_le]
      clear * - hF
      obtain ⟨_, rfl⟩ := hF.mul_cube_lt_s.dest
      lia
    all_goals bound [hF.ten_le]
  have normalizedSchur : ‖(hF.formConst : ℂ)‖ₑ * hF.haarRatio *
      (hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)) ≤ .ofReal deg⁻¹ := by
    simpa [← toReal_le_toReal, field, formConst, mul_eq_top, le_of_lt, *] using l
  rw [← ofReal_le_ofReal_iff (by positivity), add_div, one_div,
    ofReal_add (by positivity) (by positivity), ofReal_norm, eNorm_mul]
  calc
    _ ≤ ‖(hF.formConst : ℂ)‖ₑ *
        ∫⁻ x, hF.complexLevel.formModulus 0 p q F x 1 ∂hF.complexLevel.groupMeasure := by
      grw [enorm_floorForm_le, headDensity, prod_range_zero, one_mul]
    _ ≤ ‖(hF.formConst : ℂ)‖ₑ * (∫⁻ x, ‖δ x‖ₑ ^ 2 + 2 *
        hF.complexLevel.formMajorant 0 p q F (F - W) x ∂hF.complexLevel.groupMeasure) := by
      gcongr
      exact comparison _
    _ = ‖(hF.formConst : ℂ)‖ₑ * hF.haarRatio * (∫⁻ x, ‖δ x‖ₑ ^ 2) +
        2 * (‖(hF.formConst : ℂ)‖ₑ *
          ∫⁻ x, hF.complexLevel.formMajorant 0 p q F (F - W) x ∂hF.complexLevel.groupMeasure) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp), mul_add]
      have factor : (∫⁻ x, ‖δ x‖ₑ ^ 2 ∂hF.complexLevel.groupMeasure) =
          hF.haarRatio * ∫⁻ x, ‖δ x‖ₑ ^ 2 := by
        rw [v, lintegral_smul_measure, smul_eq_mul]
      rw [factor]
      ac_rfl
    _ ≤ _ := by
      grw [schur, normalizedSchur, errorBound, ← ofReal_ofNat (n := 2),
        ← ofReal_mul zero_le_two, scaledError]


/-- Let W, F be a cut pair of Bessel functions with the numerical conditions of `IsCutBessel`. If W
has Schur's bound with constant deg⁻¹|I|, where 0 < deg and deg·Θ ≤ b^{4r²} (Θ =
`Shape.bandConst`), then F has the band
limits `HasBandLimits` for some forms J.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma hasBandLimits_of_isCutBessel [Nonempty I]
    {deg} (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
  (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) : ∃ J, HasBandLimits b F deg J := by
  obtain ⟨c, Γ, B⟩ := hF.isCut_complexLevel, hF.gauge, hF.isBesselFunction .cut
  choose _ _ x y _ using (hF.exists_gauge_isHead 𝔰.ϱ · · 0)
  refine ⟨fun i p q ↦ ite (i ≤ 𝔰.ϱ) (hF.formConst * hF.complexLevel.floorForm i p q
    F 1) ⟪sieveVector F p, sieveVector F q⟫_ℂ, ⟨by simp [wave], fun i p q ξ hi ↦
    .imp_right (fun e ↦ ⟨(e.trans <| by simp [·, hi, Pi.one_def]), ((congrArg _ e).trans_le <|
    hF.norm_floorForm_le hi ·.unit (by simp) (·.formModulus_sq_le_of_char c hi · ⟨⟩
    fun _ _ ↦ rfl))⟩) ?_, fun _ _ _ ↦ by simpa using! posSemidef_gram .., by
    simpa using! hF.continuous_sieveVector.fst'.inner hF.continuous_sieveVector.snd', fun p q ↦ ?_,
    fun i p q h y ↦ ite_eq_left h ▸ hF.norm_floorForm_le h y.unit (by simp)
    (·.formModulus_sq_le_of_heads c h · ⟨⟩ rfl (by simp))⟩, fun σ h p q e f ↦ by
    -- the isometry clause
    by_cases! t : ‖(p 𝔰.ϱ).val‖ ≤ 1
    · simp [sieveVector, hF.k_eq, inner_smul_left_eq_smul, inner_smul_right_eq_smul, *]
    obtain ⟨k, k', rfl⟩ := cartan_decomposition h e t
    simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, sieveVector,
      normCorrelation, inner_smul_right_eq_smul, inner_smul_left_eq_smul,
      ne_eq, cellChart_mem, inner_besselCorrelation _ c F.continuous_toFun (x p q),
      _root_.mul_inv_rev,
      inner_conj_symm, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_prod, mul_eq_mul_left_iff,
      mul_eq_zero, _root_.div_eq_zero_iff, Complex.ofReal_eq_zero, sqrt_eq_zero',
      pow_eq_zero_iff', tsub_le_iff_right, zero_add, sq_le_one_iff_abs_le_one, norm_pos_iff,
      Units.ne_zero, not_false_eq_true, abs_of_pos, Nat.cast_eq_zero, Fintype.card_ne_zero,
      or_false, f, y, h]
    nth_rw 2 [← integral_mul_left_eq_self (μ := (volume : Measure 𝔰.G₁).prod volume)
      _ (embedH k, embedH k)]
    simp [mul_assoc, ← map_inv _ k',
      -map_inv, B.map_H, weylElem_mul_left_comm]⟩
  · obtain h | rfl := hi.lt_or_eq
    · simpa [h, wave] using Γ.integral_floorForm_succ (p := p) (q := q) c ⟨i, h⟩
        (hF.formConst : ℂ) ξ (hF.lintegral_formMajorant_ne_top hi)
    · simpa [wave] using! hF.top_band_step p q ξ
  · simpa only [ite_eq_left (Nat.zero_le _)] using hF.band_energy hd hS hD p q

end GRH
