/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.HaarMass
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.LevelGauge
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Bruhat.ComplexFloorMeasure
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.StableCells
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.SobolevCell

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Tower method: pairings of kernels bounded floor by floor (see
New.RealPlace.LocalTheorem).

This file: Tower measure at C is Haar with constant bound; level and gauge at C. -/

@[expose] public section

namespace GRH

open Fin Sum Complex ComplexOrder ENNReal EuclideanSpace Filling Fintype Level Matrix MeasureTheory
  Metric ProbabilityTheory Real Set Shape Size WithLp Fin.NatCast MeasureTheory.Measure
  Norms.L2Operator

/-- The numerical hypotheses at a real place: ρ = b^(6n+2) ≥ 8r with b ≥ 2, |κ| = s + 3n + 2 ≥
n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. Here ϱ counts the hyperbolic planes of the `Shape`, n = ϱ + 1, κ
indexes the basis of the summand X₀ and r is the rank of the whole space. -/
structure RealPlaceSizes (𝔰 : Shape) ρ s (b : ℝ) where
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 2
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  two_le_b : 2 ≤ b

variable {𝔰 ρ s b} (hF : RealPlaceSizes 𝔰 ρ s b) {L : ℝ}

/-- Haar measure of the compact subgroup is right invariant after embedding into the full group. -/
lemma complex_embedH_mconv_dirac {g : 𝔰.G₁} (h : g ∈ besselH) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac g = volume.map embedH := by
  obtain ⟨k, hk⟩ := exists_toBesselH_eq h
  let μ : Measure (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) := volume
  let _ : SFinite μ := inferInstanceAs
    (SFinite (volume : Measure (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))))
  let _ : μ.IsMulRightInvariant := ⟨fun u ↦
    (measurePreserving_haarU 1 u.val 1 (.mulRight u)
      (by simpa using mem_U.1 u.property) (by simp)).map_eq⟩
  have commute : μ ∗ₘ Measure.dirac k = μ := by
    rw [mconv_dirac, map_mul_right_eq_self]
  have measurableMap : Measurable (toBesselH 𝔰 (1 : ℂ)) := continuous_embedH.measurable
  have map_eq := congrArg (Measure.map (toBesselH 𝔰 1)) commute
  rw [map_mconv_monoidHom (μ := μ) (ν := Measure.dirac k) _ measurableMap,
    map_dirac' measurableMap k] at map_eq
  rw [hk]
  exact map_eq

/-- The level at ℂ: Haar probability measure on U(X₀), g = 1, the open Euclidean ball of radius
1/4, the box of elements of operator norm ≤ ρ, all positions. -/
@[simps toHyperbolicBasis θ measureH g 𝔅 boxSet
  positions] noncomputable def RealPlaceSizes.complexLevel :
  Level {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 := by
  refine ⟨complexBasis 𝔰, cellLaw 𝔰.ϱ ∗ₘ volume.map embedH, volume.map embedH, 1, toLp 2 ⁻¹'
    Metric.ball 0 4⁻¹, {x | ‖x.val.val‖ ≤ ρ}, .univ, ⟨ae_mem_mconv ?_ ?_, map_orbitPoint_cellLaw_top
    ?_⟩, ⟨?_, fun _ hs ↦ complex_embedH_mconv_dirac hs, ?_⟩, ?_,
    ⟨isOpen_ball.preimage (by fun_prop), ?_, ((PiLp.antilipschitzWith_toLp 2
    _).isBounded_preimage isBounded_ball).isCompact_closure⟩, isCompact_U_norm_le _, .univ⟩ <;>
    simp +contextual (disch := with_unfolding_all first | fun_prop | exact measurableSet_floorGroup)
    [↓ae_map_iff, cellChart_mem, embedH_mem_floorGroup, prob_le_one, hF.k_eq]

/-- The group measure of the complex level is a scalar multiple of Haar measure. -/
lemma RealPlaceSizes.exists_groupMeasure_eq_smul_haar :
    ∃ d : ENNReal, hF.complexLevel.groupMeasure = d • (volume : Measure 𝔰.G₁) := by
  let F := hF.complexLevel
  let _ : ∀ l, SFinite (Place.heisenbergMeasure l ∗ₘ F.floorMeasure l) := fun l ↦
    Measure.sfinite_mconv_of_sfinite _ _
  let _ : SFinite hF.complexLevel.groupMeasure := inferInstanceAs
    (SFinite (descConv (fun l ↦ Place.heisenbergMeasure l ∗ₘ F.floorMeasure l) 0 (𝔰.ϱ + 2)))
  exact exists_eq_smul_haar volume F.isMulRightInvariant_groupMeasure

/-- A chosen constant λ in [0, ∞] such that the measure 𝐌 of the level at ℂ is λ times the Haar
measure of G₁. -/
noncomputable def RealPlaceSizes.haarRatio (hF : RealPlaceSizes 𝔰 ρ s b) : ENNReal :=
  (hF.exists_groupMeasure_eq_smul_haar).choose

private lemma lintegral_gram_representative (f : 𝔰.G₁ → ℝ≥0∞) (measurableF : Measurable f)
    (j : ∀ (h k : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) g, f (embedH h * (embedH k * g)⁻¹) = f g)
    (k t w : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (g : 𝔰.G₁) (x y : UpperEntries 𝔰.n)
    (M : 𝔰.FrameMat) (openM : M ∈ openCell)
    (gram : realFrameGram ((liftUnitri x)⁻¹ * (embedH w⁻¹ * g * embedH t⁻¹) * liftUnitri y) = M) :
    (∫⁻ v : (𝔰.middleGram 1).besselU0, ∫⁻ u : (𝔰.middleGram 1).besselU0,
      f ((liftUnitri y)⁻¹ * v.val⁻¹ * embedH t * g⁻¹ * (embedH w * (u.val * liftUnitri x)))
        ∂𝔰.besselHaar₀ ∂𝔰.besselHaar₀) ≤
      ∫⁻ a : (𝔰.middleGram 1).besselU0, ∫⁻ u : (𝔰.middleGram 1).besselU0,
        f (u.val * embedH k * gramSection M * (embedH w)⁻¹ * a.val⁻¹)
          ∂𝔰.besselHaar₀ ∂𝔰.besselHaar₀ := by
  have D x h b := @(((measurePreserving_conj_bessel mem_besselU0_iff_apply
    besselS_le_normalizer_besselU0 (mem_besselS.2 ⟨_, liftUnitri_mem_besselU x, _, toBesselH_mem h,
    rfl⟩)).mul_left 𝔰.besselHaar₀ ⟨_,
    (besselS_le_normalizer_besselU0 (mem_unitriGroup_of_mem_besselU (liftUnitri_mem_besselU x)) _).1
    (unipotentOf_mem_besselU0 b)⟩).comp (measurePreserving_inv _)).lintegral_comp
  obtain ⟨q, p, b, r, e⟩ := exists_eq_mul_gramSection_mul openM gram
  rw [← D y (r * w⁻¹) b]
  · gcongr 1
    rw [← D x (p * k⁻¹) q]
    · apply le_of_eq
      apply lintegral_congr_ae
      refine .of_forall fun u ↦ ?_
      simp only [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      let gramRepresentative := gramSection M
      let right : 𝔰.G₁ := u.val * embedH k * gramRepresentative * (embedH w)⁻¹ * (a.val)⁻¹
      change f _ = f right
      rw [← j (r * w⁻¹) (p * k⁻¹) right]
      congr 1
      let leftRotation := embedH (r * w⁻¹)
      let rightRotation := embedH (p * k⁻¹)
      let middle := (liftUnitri y)⁻¹ * embedH t * g⁻¹ * embedH w * liftUnitri x
      have middleFormula : middle =
          (unipotentOf q * embedH p * gramRepresentative * (unipotentOf b * embedH r)⁻¹)⁻¹ := by
        calc
          middle = ((liftUnitri x)⁻¹ * (embedH w⁻¹ * g * embedH t⁻¹) * liftUnitri y)⁻¹ := by
            simp only [middle, map_inv]
            group
          _ = _ := congrArg Inv.inv e
      calc
        _ = leftRotation * a.val * leftRotation⁻¹ * (unipotentOf b)⁻¹ *
            middle * unipotentOf q * rightRotation * (u.val)⁻¹ * rightRotation⁻¹ := by
          dsimp only [leftRotation, rightRotation, middle]
          group
        _ = _ := by
          rw [middleFormula]
          simp only [leftRotation, rightRotation, right, map_mul, map_inv]
          group
    · fun_prop
  · fun_prop


private lemma cellLaw_eq_weylLaw (l : ℕ) (hl : l < 𝔰.ϱ) :
    cellLaw (𝔰 := 𝔰) l = complexPlace.weylLaw l := by
  have hk : 1 ≤ 𝔰.k := Fintype.card_pos_iff.mpr ⟨𝔰.k₀⟩
  have exponent : 2 * (𝔰.k - 1) + 4 * (𝔰.ϱ - l) =
      2 * 𝔰.k + 4 * (𝔰.ϱ - (l + 1)) + 2 := by omega
  simp only [cellLaw, cellChart, hl.ne, Complex.norm_div, norm_real, norm_eq_abs, false_and,
    ↓reduceDIte, Place.weylLaw, complexPlace_md_apply]
  congr 2
  funext x
  rw [cellDensity, ite_eq_left hl, ← pow_mul]
  congr 1
  omega

private lemma descConv_floorMeasure_cellLaws (l : ℕ) :
    l ≤ 𝔰.ϱ → descConv hF.complexLevel.floorMeasure 0 𝔰.n =
    ascConv cellLaw l ∗ₘ descConv hF.complexLevel.floorMeasure l (𝔰.ϱ - l + 1) ∗ₘ
    ascConv complexPlace.heisenbergMeasure l := l.rec (by simp [ascConv]) fun l ih h ↦ by
  have hl : l < 𝔰.ϱ := h
  rw [ih (by omega : l ≤ 𝔰.ϱ), descConv_floorMeasure_succ hl, ascConv,
    ascConv_heisenbergMeasure_succ, cellLaw_eq_weylLaw l hl]
  have length : 𝔰.ϱ - (l + 1) + 1 = 𝔰.ϱ - l := by omega
  simp only [length, mconv_assoc]

private lemma lintegral_cell_density_compare (f : 𝔰.G₁ → ℝ≥0∞)
    (measurableF : Measurable f)
    (j : ∀ (h k : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) g, f (embedH h * (embedH k * g)⁻¹) = f g)
    (k t : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (c : Fin 𝔰.n → ℂ) (γ : 𝔰.G₁)
    (z : ∀ i, c i ≠ 0) (hk : 1 < 𝔰.k)
    (chart : γ = weylElem 𝔰.ϱ (fun i ↦ Units.mk0 (c (Fin.ofNat 𝔰.n i)) (z _)) *
      cellChart 𝔰 𝔰.ϱ (c (last 𝔰.ϱ))) :
    (∏ a : Fin 𝔰.n, cellDensity 𝔰 a.val (c a)) *
      (∫⁻ y : 𝔰.G₁, ∫⁻ a : UpperEntries 𝔰.n × (𝔰.middleGram 1).besselU0,
        .ofReal (volU 𝔰.k / volU (𝔰.ϱ + (card 𝔰.κ + 1 + 𝔰.ϱ))) *
          f ((a.2.val * liftUnitri a.1)⁻¹ * (embedH t * (γ⁻¹ * y)))
        ∂volume.prod 𝔰.besselHaar₀
      ∂(Measure.map embedH volume ∗ₘ Measure.map Subtype.val 𝔰.besselHaar))
    ≤ (∏ x : Fin 𝔰.n, ‖c x‖ₑ ^ (4 * (𝔰.ϱ - x.val))) *
      ∫⁻ q : UpperEntries 𝔰.n × UpperEntries 𝔰.n,
        openCell.indicator (fun Z ↦ ∫⁻ (a : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)),
          ∫⁻ v : (𝔰.middleGram 1).besselU0, ∫⁻ u : (𝔰.middleGram 1).besselU0,
            .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
              f (u.val * (embedH k * (gramSection Z * ((embedH a)⁻¹ * v.val⁻¹))))
            ∂𝔰.besselHaar₀ ∂𝔰.besselHaar₀)
          ((unitriMatrix q.1)ᴴ * Matrix.diagonal c * unitriMatrix q.2).row := by
  by_cases hsmall : ‖c (last 𝔰.ϱ)‖ ≤ 1
  · have powerPositive : 𝔰.k - 1 ≠ 0 := by omega
    have cellZero : cellDensity 𝔰 𝔰.ϱ (c (last 𝔰.ϱ)) = 0 := by
      simp [cellDensity, hsmall, powerPositive]
    have productZero : (∏ a : Fin 𝔰.n, cellDensity 𝔰 a.val (c a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (last 𝔰.ϱ)) cellZero
    rw [productZero, zero_mul]
    exact bot_le
  have h := lt_of_not_ge hsmall
  have e := chart
  have Z γ' (v : realFrameGram γ' = realFrameGram γ) x y :
    realFrameGram ((liftUnitri x)⁻¹ * γ' * liftUnitri y) = (unitriMatrix x)ᴴ * Matrix.diagonal
    c * unitriMatrix y := by simp [↓frameGram_inv_mul_mul, ↓frameGram_weylElem_mul,
    realFrameGram_cellChart, cellChart_mem, liftUnitri_mem_besselU, ← init_def, *]
  have B x y := congr($((frameDisc_frameGram_besselU_mul (liftUnitri_mem_besselU x)
    (liftUnitri_mem_besselU y) 1).trans (e ▸ frameDisc_weylElem_mul cellChart_mem 1)).re)
  simp only [Z, realFrameGram_cellChart h, RCLike.star_def, mul_conj'] at B; norm_cast at B
  have o x y := mem_openCell_iff.2 ((B x y).trans_gt (by simpa [-Units.coe_prod]))
  simp only [_root_.mul_inv_rev, ← mul_assoc, ne_eq, ofReal_ne_top, not_false_eq_true,
    lintegral_const_mul', gramDiscReal, row, o, indicator_of_mem, B, ofNat_eq_cast,
    coe_eq_castSucc, Units.coe_prod, Units.val_mk0, norm_prod, one_pow, Nat.cast_one, ge_iff_le]
  gcongr 1
  · clear * - h
    simp (disch := bound) only [cellDensity, ← ofReal_norm, pow_add, sphereDensity,
      ENNReal.ofReal_mul, ENNReal.ofReal_pow, prod_univ_castSucc, val_castSucc, is_lt, ↓reduceIte,
      Finset.prod_mul_distrib, Finset.prod_pow, val_last, lt_self_iff_false, posPart_of_nonneg,
      tsub_self, mul_zero, pow_zero, mul_one, openCellConst, card_sum, card_fin, card_unique,
      one_pow, ENNReal.ofReal_mul']
    rw [ENNReal.ofReal_pow (by positivity), ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _),
      mul_pow, ← pow_mul]
    ring_nf
    exact le_rfl
  · erw [@lintegral_lintegral_swap (_ × _)] <;>
      try fun_prop (disch := first | exact isOpen_openCell.measurableSet | exact measurableF)
    conv_lhs =>
      rw [lintegral_mconv (by fun_prop)]
      erw [lintegral_map (g := embedH (𝔰 := 𝔰))]
      all_goals tactic => first | rfl | fun_prop (disch := exact measurableF)
    refine lintegral_mono fun w ↦ ?_
    conv_lhs =>
      erw [lintegral_map (g := Subtype.val)]
      · erw [lintegral_map]
        all_goals tactic => first | rfl | fun_prop
      all_goals tactic => fun_prop
    repeat erw [lintegral_prod]
    · gcongr with x
      · rw [lintegral_lintegral_swap, lintegral_prod]
        · gcongr 1 with y
          · exact lintegral_gram_representative f measurableF j k t w γ x y _
              (o x y) (Z _ (by simp [realFrameGram_mul_invariant, Subgroup.mem_sup_right]) x y)
        all_goals
          fun_prop (disch := first | exact isOpen_openCell.measurableSet | exact measurableF)
    all_goals
      fun_prop (disch := first | exact isOpen_openCell.measurableSet | exact measurableF)

private lemma haarRatio_volume_bound :
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  obtain ⟨s, e : _ = hF.haarRatio • _, _, g, _, eg, ig⟩ :=
    isCompact_U_norm_le (J := 𝔰.J₁) 2,
    (hF.exists_groupMeasure_eq_smul_haar).choose_spec,
    hF.k_eq, @exists_chart_ascConv_cellLaw 𝔰 𝔰.n
  have w := descConv_floorMeasure_cellLaws hF
  have n := by simpa [stackMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
    e
  -- one test function is enough: the indicator f of a ball
  have positive : (volume : Measure 𝔰.G₁) {g | ‖g.val.val‖ ≤ 2} ≠ 0 :=
    measure_sublevel_ne_zero volume
  let ball : Set 𝔰.G₁ := {g | ‖g.val.val‖ ≤ 2}
  have mass_lt : (volume : Measure 𝔰.G₁) ball ≠ ∞ := s.measure_ne_top
  apply (ENNReal.mul_le_mul_iff_left (c := (volume : Measure 𝔰.G₁) ball) positive mass_lt).mp
  have ballIntegral : (volume : Measure 𝔰.G₁) ball =
      ∫⁻ g, ball.indicator 1 g ∂(volume : Measure 𝔰.G₁) :=
    (lintegral_indicator_one (μ := (volume : Measure 𝔰.G₁)) s.measurableSet).symm
  rw [one_mul, ballIntegral, ← smul_eq_mul, mul_smul,
    ← lintegral_smul_measure, ← n, ← map_inv_eq_self besselHaar, descConv_succ, w _ le_rfl]
  let f : 𝔰.G₁ → ENNReal := ball.indicator 1
  have measurableF : Measurable f :=
    measurable_const.indicator s.measurableSet
  have j (h k : GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (g : 𝔰.G₁) :
      f (embedH h * (embedH k * g)⁻¹) = f g := by
    have norm_eq : ‖(embedH h * (embedH k * g)⁻¹).val.val‖ = ‖g.val.val‖ :=
      (norm_embedH_mul h).trans ((U.norm_inv _).trans (norm_embedH_mul k))
    change (if ‖(embedH h * (embedH k * g)⁻¹).val.val‖ ≤ 2 then (1 : ENNReal) else 0) =
      (if ‖g.val.val‖ ≤ 2 then 1 else 0)
    rw [norm_eq]
  let _ : ∀ l, SFinite (cellLaw (𝔰 := 𝔰) l) := fun l ↦ inferInstance
  let _ : ∀ l, SFinite (hF.complexLevel.floorMeasure l) := fun l ↦ inferInstance
  let _ : ∀ l, SFinite (complexPlace.heisenbergMeasure (T := 𝔰.middleGram (1 : ℂ)) l) :=
    fun l ↦ inferInstance
  refine le_lintegral_of_gramSection measurableF fun k ↦ (lintegral_indicator_le ..).trans' ?_
  have ballMeasurable : MeasurableSet ball := s.measurableSet
  have gramMeasurable : Measurable (@gramDiscReal 𝔰) := continuous_gramDiscReal.measurable
  erw [← lintegral_bruhat_coords (by
    fun_prop (disch := first | exact isOpen_openCell.measurableSet | exact ballMeasurable)),
    lintegral_mconv_symm measurableF]
  simp only [card_sum, card_fin, card_unique, floorMeasure, add_lt_iff_neg_left,
    _root_.not_lt_zero, ↓reduceIte, Nat.add_eq_left, one_ne_zero,
    RealPlaceSizes.complexLevel_measureH, descConv, ne_eq, tsub_self, lt_self_iff_false,
    RealPlaceSizes.complexLevel_θ, ← mconv_assoc, dirac_one_mconv,
    ascConv_heisenbergMeasure_eq_besselHaar, besselHaar, ← ascConv.eq_2, Nat.succ_eq_add_one,
    smul_eq_mul, ofReal_ne_top, not_false_eq_true, ← lintegral_const_mul', val_rev,
    Nat.reduceSubDiff, _root_.mul_inv_rev, ge_iff_le]
  conv_lhs =>
    rw [mconv_assoc, mconv_assoc]
    rw [lintegral_mconv (by fun_prop (disch := exact ballMeasurable))]
    simp (disch := fun_prop (disch := exact ballMeasurable)) only
      [lintegral_mconv, lintegral_map, ig]
    arg 2
    ext t
    rw [lintegral_mconv (μ := ascConv cellLaw 𝔰.n)
      (by fun_prop (disch := exact ballMeasurable))]
    rw [ig _ (by fun_prop (disch := exact ballMeasurable))]
  conv_lhs =>
    erw [lintegral_map (g := embedH (𝔰 := 𝔰))]
    all_goals tactic => first | rfl | fun_prop (disch := exact ballMeasurable)
  let μ : Measure (GRH.U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) := volume
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarU
  refine lintegral_le_const (μ := μ) (.of_forall fun t ↦ lintegral_mono_ae
    ((ae_all_iff.2 (ae_eval_ne _ · 0)).mono fun c z ↦ ?_))
  exact lintegral_cell_density_compare f measurableF j k t c (g c) z
    (by have rank := hF.k_eq; omega) (by simpa using eg (.mk0 _ <| z ·) le_rfl)


/-- For the level at ℂ, λ = `RealPlaceSizes.haarRatio` has 0 < λ < ∞, 𝐌 = λ·dy, ∫ f d(θ_n ∗ ⋯ ∗ θ₀)
= λ∫_{𝐔\G₁} f for measurable left 𝐔-invariant f ≥ 0, and λ·vol U(k)/vol U(r) ≤ 1, k = |κ|. -/
lemma RealPlaceSizes.haarRatio_spec : (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
  hF.complexLevel.groupMeasure = hF.haarRatio • ℙ ∧ (∀ f, Measurable f → besselU.FixesLeft f → ∫⁻ g,
  f g ∂hF.complexLevel.upperMeasure 0 = hF.haarRatio * ∫⁻ g, f g ∂besselQuotMeasure) ∧ .ofReal
  (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  have e : hF.complexLevel.groupMeasure = hF.haarRatio • ℙ :=
    (hF.exists_groupMeasure_eq_smul_haar).choose_spec
  have n := by
    simpa [stackMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using e
  have volumeBound := haarRatio_volume_bound hF
  refine ⟨⟨?_, ?_⟩, e, ?_, volumeBound⟩
  · intro zero
    simp [zero, stackMeasure_ne_zero] at e
  · intro top
    simp [top] at volumeBound
  · intro f measurableF invariant
    simpa using (identDistrib_orbitMeasure_of_unfold (.id _) (.comp ⟨measurable_mul,
      n⟩ (.comp (.prod ⟨by fun_prop, rfl⟩ (.id _)) measurePreserving_swap)) measurableF
      measurable_id (invariant _ ·.property)).lintegral_eq.symm


instance :
  hF.complexLevel.groupMeasure.IsHaarMeasure := by simp [hF.haarRatio_spec, IsHaarMeasure.smul]

attribute [-instance] Finset.Subtype.fintype Finset.fintypeCoeSort

section

attribute [local simp ←] ofReal_coe_nnreal ENNReal.ofReal_mul ENNReal.ofReal_pow dotProduct_mulVec

attribute [local simp] star_mulVec MeasureTheory.volume_pi_closedBall Size.vecsOfSize inclMatrix
  pi_norm_le_iff_of_nonneg

private lemma sphereDensity_inv_pow_le (s : ℕ) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (sphereDensity (s + 1) r / 2) * (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤
      ENNReal.ofReal (4 * 3 ^ 144) := by
  rw [← ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
      simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
      field
    _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
    _ ≤ 4 * Real.exp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
    _ = 4 * Real.exp 1 ^ 144 := by norm_num [exp_one_pow]
    _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]

/-- Let n = ϱ+1, |ι| = s+1+3n ≤ L, L ≥ 4, and rank C ≤ 3n. Some matrix O with orthonormal
columns has CO = 0 and, for all j, the integral of (36/|Oᴴu|²)^s over the u in ℂ^ι with all
|u_i| ≤ L^j is at most L^{198n(j+1)}. -/
lemma exists_orthonormal_ker_lintegral_le {m ι : Type} [Finite m] [Fintype ι] (C : Matrix m ι ℂ)
  (_ : card ι = s + 1 + 3 * 𝔰.n) (h4 : 4 ≤ L) (_ : C.rank ≤ 3 * 𝔰.n) (c : card ι ≤ L) : ∃ (D :
  Finset ι) (O : Matrix ι D ℂ), C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j, ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
  (.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤ (.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  let _ := Fintype.ofFinite m
  have H := C.isHermitian_conjTranspose_mul_self; let Q := H.eigenvectorUnitary
  let ⟨D, hD, d⟩ := @Finset.exists_subset_card_eq _ {i | H.eigenvalues i = 0} s.succ (by grind
    [card_subtype_compl, card_subtype, H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self])
  use D, Q.val.submatrix id (↑), (conjTranspose_mul_self_mul_eq_zero ..).1 (ext fun a i ↦
    congr($(H.mulVec_eigenvectorBasis i) a).trans (by simp; grind)),
        ext (congr($(Q.property.1) · ·).trans
    (by simp)), fun j ↦ .trans' ?_ ((lintegral_mono_set fun u h ↦ ?_).trans_eq
    (((((@measurePreserving_normSq_sphereDensity _ _ (D.card_pos.1 ?_).coe_sort).prod (.id _)).comp
    (volume_preserving_piEquivPiSubtypeProd ..)).comp (complexPlace.measurePreserving_mulVec Q.valᴴ
    (det_of_mem_unitary (star Q).property).1)).setLIntegral_comp_preimage (f := fun p ↦
    (.ofReal (p.1 / 36))⁻¹ ^ s) (s := Iic (L * (L * L ^ j) ^ 2) ×ˢ closedBall 0 (L * L ^ j)) ?_ ?_))
  · erw [setLIntegral_prod_symm _
      ((Measurable.pow_const
        ((Continuous.measurable continuous_fst).div_const 36).ennreal_ofReal.inv
        _) |>.aemeasurable)]
    simp only [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
    rw [Fintype.card_coe, d]
    let R := L * (L * L ^ j) ^ 2
    have innerBound : (∫⁻ x : ℝ, (ENNReal.ofReal (x / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioc 0 R)).withDensity
          (fun a ↦ ENNReal.ofReal (sphereDensity (s + 1) a / 2))) ≤
        ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
      calc
        _ ≤ ∫⁻ a : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) a / 2) *
            (ENNReal.ofReal (a / 36))⁻¹ ^ s :=
          lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
        _ ≤ ∫⁻ _a : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
          setLIntegral_mono' measurableSet_Ioc fun a ha ↦ sphereDensity_inv_pow_le s a ha.1
        _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    grw [setLIntegral_le_iSup_mul, iSup₂_le (a := ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R)]
    · simp (disch := positivity) only [← ENNReal.ofReal_mul, MeasureTheory.volume_pi_closedBall,
        Pi.zero_apply, Complex.volume_closedBall, ← ENNReal.ofReal_pow, ← ofReal_coe_nnreal,
        NNReal.coe_real_pi, Finset.prod_const, Finset.card_univ, card_subtype_compl, card_coe,
        Nat.succ_eq_add_one, add_tsub_cancel_left, ofReal_le_ofReal_iff, R, *]
      grw [pi_gt_three, pi_le_four, pi_le_four, h4, h4, h4]
      ring_nf
      gcongr <;> bound
    · exact fun _ _ ↦ innerBound
    · exact measurableSet_closedBall
  any_goals measurability
  have k i : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * L ^ j := (norm_sum_le ..).trans (by
    simp only [conjTranspose_apply, RCLike.star_def, Complex.norm_mul, RCLike.norm_conj]
    grw [entry_norm_bound_of_unitary Q.property, h _, ← c]
    simp)
  simp (disch := positivity) only [↓star_dot_self_eq_norm_sq, norm_pow, norm_real, norm_norm,
    norm_sq_eq, MeasurableEquiv.piEquivPiSubtypeProd_apply, mem_preimage, Function.comp_apply,
    Prod.map_apply, id_eq, mem_prod, mem_Iic, mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg, k, implies_true, and_true, ge_iff_le]
  grw [k, ← c, ← D.card_le_univ]; simp

end

attribute [local simp] star_mulVec MeasureTheory.volume_pi_closedBall Size.vecsOfSize inclMatrix

lemma RealPlaceSizes.ten_le (hF : RealPlaceSizes 𝔰 ρ s b) : 4 ≤ ρ := by
  have positiveRank : 1 ≤ (𝔰.r : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨𝔰.z⟩
  linarith [hF.eight_mul_r_le_rho]

/-- For L ≥ 4 and |σ| ≤ ϱ, the measure on the quadric of isotropic vectors gives the set of vectors
with all entries at most L^j a mass at most L^{198n(j+1)}. -/
lemma quadricMeasure_norm_le (h4 : 4 ≤ L) {σ : Type} [Fintype σ] (j : ℕ)
    (h : card σ ≤ 𝔰.ϱ) :
    Place.quadricMeasure (hyperbolicGram σ (0 : Matrix Empty Empty ℂ)) 0
        {v | ∀ a, ‖v a‖ ≤ L ^ j} ≤
      (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  refine .trans_eq ?_ (mul_one _)
  grw [Measure.map_apply, prod_apply_symm, complexPlace_skewMeasure, lintegral_map_le,
    ← lintegral_cauchyPDF_eq_one 0 one_ne_zero, ← lintegral_const_mul]
  · gcongr with r
    grw [measure_mono (t := closedBall 0 (2 * L ^ j / ‖r + Complex.I‖) ×ˢ
      closedBall 0 (L ^ j)) fun p h ↦ ?_]
    · simp (disch := positivity) only [volume_eq_prod, norm_eq_sqrt_sq_add_sq, add_re,
      ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, one_pow, prod_prod,
      Complex.volume_closedBall, MeasureTheory.volume_pi_closedBall, Pi.zero_apply,
      ENNReal.ofReal_pow, Finset.prod_const, Finset.card_univ, card_sum, card_eq_zero,
      cauchyPDF, cauchyPDFReal, NNReal.coe_one, mul_one, sub_zero, ENNReal.ofReal_mul,
      ofReal_inv_of_pos]
      have rPos : 0 < r ^ 2 + 1 := by positivity
      simp only [← ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_inv_of_pos rPos,
        ← ENNReal.ofReal_inv_of_pos pi_pos]
      repeat
        first
        | rw [← ENNReal.ofReal_pow (by positivity)]
        | rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have sqrtSquare := Real.sq_sqrt rPos.le
      have sizeCount : card σ ≤ 𝔰.ϱ := by omega
      have powerCount : 4 + j * 2 + (2 + j * 4) * card σ ≤ 2 * (99 * 𝔰.n * (j + 1)) := by
        have scale := Nat.mul_le_mul_left (2 + j * 4) sizeCount
        nlinarith only [scale, show 𝔰.n = 𝔰.ϱ + 1 from rfl]
      have bound :
          16 * π ^ (card σ * 2 + 2) * L ^ (j * 2 + j * card σ * 4) ≤
            L ^ (2 * (99 * 𝔰.n * (j + 1))) := by
        calc
          _ ≤ L ^ 2 * L ^ (card σ * 2 + 2) * L ^ (j * 2 + j * card σ * 4) := by
            gcongr <;> nlinarith [pi_le_four]
          _ = L ^ (2 + (card σ * 2 + 2) + (j * 2 + j * card σ * 4)) := by
            simp only [pow_add]
          _ ≤ _ := pow_le_pow_right₀ (by linarith) (by
            convert powerCount using 1
            ring)
      have bound' :
          L ^ (j * 2) * L ^ (j * card σ * 4) * π ^ 2 * π ^ (card σ * 2) * 4 ≤
            L ^ 198 * L ^ (j * 198) * L ^ (j * 𝔰.ϱ * 198) * L ^ (𝔰.ϱ * 198) := by
        ring_nf at bound ⊢
        have productNonnegative :
            0 ≤ π ^ 2 * π ^ (card σ * 2) * L ^ (card σ * j * 4) * L ^ (j * 2) := by positivity
        linarith only [bound, productNonnegative]
      field_simp
      ring_nf
      rw [show 1 + r ^ 2 = r ^ 2 + 1 by ring, sqrtSquare]
      convert mul_le_mul_of_nonneg_right bound' rPos.le using 1
      ring
    · simp (disch := positivity) only [Sum.forall, forall_fin_two, isValue,
      IsEmpty.forall_iff, true_and, preimage_ofPred_eq, Place.flatChart, RCLike.star_def,
      Ring.inverse_eq_inv', inv_def (starRingEnd ℂ _), RingHomCompTriple.comp_apply,
      RingHom.id_apply, normSq_conj, ofReal_inv, complexPlace_toTraceOne_τ, mul_assoc,
      Units.val_inv_eq_inv_val, val_complexPlace_skewUnit, inv_div, div_I,
      ZeroMemClass.coe_zero, mul_zero, zero_sub, mul_neg, neg_add_eq_sub, ← mul_sub, elim_inl,
      cons_val_zero, cons_val_one, cons_val_fin_one, elim_inr, mem_ofPred_eq] at h
      simp only [Set.mem_prod, mem_closedBall_zero_iff]
      have first : ‖p.1‖ ≤ L ^ j := h.1.2
      have second : ‖p.1 * ((r : ℂ) * I -
          (normSq p.1 : ℂ)⁻¹ * (2⁻¹ * (star p.2 ⬝ᵥ hyperbolicGram σ 0 *ᵥ p.2)))‖ ≤ L ^ j :=
        h.1.1
      let q : ℂ := star p.2 ⬝ᵥ hyperbolicGram σ (0 : Matrix Empty Empty ℂ) *ᵥ p.2
      have herm : (hyperbolicGram σ (0 : Matrix Empty Empty ℂ)).IsHermitian := by
        ext (a | (a | a)) (b | (b | b)) <;>
          first | cases a | cases b | simp [conjTranspose_apply, Matrix.one_apply, eq_comm]
      have qReal : q.im = 0 := by
        have fixed : star q = q := herm.star_dotProduct_mulVec_comm p.2 p.2
        have im := congrArg Complex.im fixed
        change -q.im = q.im at im
        linarith
      have component : (((r : ℂ) * I - (normSq p.1 : ℂ)⁻¹ * (2⁻¹ * q))).im = r := by
        simp [Complex.mul_im, Complex.inv_im, qReal]
      have imagBound : ‖p.1‖ * |r| ≤ L ^ j := by
        rw [norm_mul] at second
        have termBound := Complex.abs_im_le_norm ((r : ℂ) * I -
          (normSq p.1 : ℂ)⁻¹ * (2⁻¹ * q))
        rw [component] at termBound
        exact (mul_le_mul_of_nonneg_left termBound (norm_nonneg p.1)).trans second
      have rNorm : ‖(r : ℂ) + I‖ ≤ |r| + 1 := by
        simpa [norm_real] using norm_add_le (r : ℂ) I
      have denom : 0 < ‖(r : ℂ) + I‖ := by
        apply norm_pos_iff.2
        intro zero
        have im := congrArg Complex.im zero
        norm_num at im
      refine ⟨(le_div_iff₀ denom).2 ?_, ?_⟩
      · calc
          _ ≤ ‖p.1‖ * (|r| + 1) := mul_le_mul_of_nonneg_left rNorm (norm_nonneg _)
          _ ≤ _ := by rw [mul_add, mul_one, two_mul]; exact add_le_add imagBound first
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
        rintro (a | (a | a))
        · exact h.2.1 a
        · exact a.elim
        · exact h.2.2 a
  all_goals measurability

/-- The majorant φ of inverse volumes asked for by the field `Gauge.com`, for the level at ℂ and
the sizes B_j = {x : |x| ≤ L^j}. -/
lemma RealPlaceSizes.exists_closePairs_majorant (hF : RealPlaceSizes 𝔰 ρ s b)
    (hρ : ρ ≤ L) : ∀ x ∈ hF.complexLevel.boxSet, ∀ y ∈ hF.complexLevel.positions,
    ∀ v : Matrix (Fin 𝔰.ϱ) _ ℂ, let W := {w | v *ᵥ w = 0 ∧
      (x⁻¹.val.val *ᵥ hF.complexLevel.orthonormalPart *ᵥ w,
        (x * y)⁻¹.val.val *ᵥ hF.complexLevel.orthonormalPart *ᵥ w) ∈ hF.complexLevel.closePairs}
    ∃ φ, Measurable φ ∧ (∀ u, (volume ((star u ⬝ᵥ ·) '' W))⁻¹ ≤ φ u ∧
      volume {c : ℂ | ∀ w ∈ W, ∃ z ∈ hF.complexLevel.closePairs,
        ∃ z' ∈ hF.complexLevel.closePairs, star (c • u) ⬝ᵥ w = hF.complexLevel.g⁻¹ *
          (star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2)} ≤ φ u) ∧
      ∀ j, ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j}, φ u ^ hF.complexLevel.volumeExponent ≤
        (.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  obtain ⟨hk, _, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.ten_le.trans hρ
  let N := (1 - 𝔰.J₁).submatrix (.map id (inl ∘ inr)) id
  set e := hF.complexLevel.orthonormalPart
  intro x _ y _ v W
  let M := fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e))
  have count : card {i // i ≠ 𝔰.k₀} = hF.complexLevel.volumeExponent + 1 + 3 * 𝔰.n := by
    have cardBound : card {i // i ≠ 𝔰.k₀} = 𝔰.k - 1 := by simp [Shape.k]
    change card {i // i ≠ 𝔰.k₀} = (card {i // i ≠ 𝔰.k₀} - (3 * 𝔰.n + 1 + 0)) + 1 + 3 * 𝔰.n
    omega
  have rankBound : M.rank ≤ 3 * 𝔰.n := by
    refine (rank_le_card_height M).trans ?_
    simp only [card_sum, card_fin, card_unique]
    change 𝔰.ϱ + (𝔰.ϱ + 1 + (𝔰.ϱ + 1)) ≤ 3 * (𝔰.ϱ + 1)
    omega
  have columnBound : (card {i // i ≠ 𝔰.k₀} : ℝ) ≤ L := by
    have bound : (8 * 𝔰.r : ℝ) ≤ L := hF.eight_mul_r_le_rho.trans hρ
    have kBound : 𝔰.k ≤ 𝔰.r := by
      change card 𝔰.κ ≤ card 𝔰.BesselIndex
      simp only [Shape.BesselIndex, Shape.MiddleIndex, card_sum, card_fin, card_unique]
      omega
    have columnCount : card {i // i ≠ 𝔰.k₀} ≤ 𝔰.k := Fintype.card_subtype_le _
    exact (Nat.cast_le.mpr (columnCount.trans kBound)).trans (by linarith)
  obtain ⟨_, O, kernel, orthonormal, integral⟩ :=
    exists_orthonormal_ker_lintegral_le M count h4 rankBound columnBound
  refine ⟨_, by fun_prop, fun u ↦ ?_, integral⟩
  generalize hr : star _ ⬝ᵥ Oᴴ *ᵥ u = r
  by_cases zero : r = 0
  · simp [zero]
  have rPos : 0 < ‖r‖ := norm_pos_iff.2 zero
  have sqrtPos : 0 < √‖r‖ := sqrt_pos.2 rPos
  have fixed (w : 𝔰.BesselIndex → ℂ) (hw : N *ᵥ w = 0) : 𝔰.J₁ *ᵥ w = w := by
    have partner (a : Fin 𝔰.ϱ) : w (inl a) = w (eStar a) := by
      simpa [N, mulVec_eq_sum, splitGram, Matrix.one_apply, ← sub_eq_add_neg, sub_eq_zero]
        using congrFun hw (inl a)
    have middle : w (inr (inl (inr ()))) = 0 := by
      simpa [N, mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply]
        using congrFun hw (inr ())
    ext i
    rcases i with a | ((a | a) | a) <;>
      simp [mulVec_eq_sum, splitGram, middleGram, Matrix.one_apply, partner, middle]
  have gram : eᴴ * (𝔰.J₁ * e) = 1 := by
    ext i j
    simp [e,
        complexBasis, Matrix.mul_apply, splitGram, middleGram, Matrix.one_apply, Subtype.val_inj]
  have B : closedBall 0 (√‖r‖ / 9) ⊆ (star u ⬝ᵥ ·) '' W := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    let w := O *ᵥ (t / r) • Oᴴ *ᵥ u
    have adj (z : {i // i ≠ 𝔰.k₀} → ℂ) (z' : _ → ℂ) :
        star z ⬝ᵥ O *ᵥ z' = star (Oᴴ *ᵥ z) ⬝ᵥ z' := by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    have product : star u ⬝ᵥ w = t := by
      change star u ⬝ᵥ O *ᵥ ((t / r) • (Oᴴ *ᵥ u)) = t
      rw [adj, dotProduct_smul, hr, smul_eq_mul, div_mul_cancel₀ t zero]
    have back : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by
      change Oᴴ *ᵥ O *ᵥ ((t / r) • (Oᴴ *ᵥ u)) = _
      rw [mulVec_mulVec, orthonormal, one_mulVec]
    have length : ‖star w ⬝ᵥ w‖ ≤ 9⁻¹ ^ 2 := by
      calc
        _ = ‖star (t / r) * (t / r * r)‖ := by
          change ‖star w ⬝ᵥ O *ᵥ ((t / r) • (Oᴴ *ᵥ u))‖ = _
          rw [adj, back, star_smul, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul, smul_eq_mul]
        _ = ‖t‖ ^ 2 / ‖r‖ := by
          rw [div_mul_cancel₀ t zero, norm_mul, norm_star, norm_div]
          ring
        _ ≤ (√‖r‖ / 9) ^ 2 / ‖r‖ := by gcongr
        _ = _ := by rw [div_pow, sq_sqrt rPos.le]; field
    have bound {g : 𝔰.G₁} (a : N * g.val.val * e * O = 0) :
        ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ≤ 9⁻¹ := by
      have ker : N *ᵥ g.val.val *ᵥ e *ᵥ w = 0 := by
        change N *ᵥ g.val.val *ᵥ e *ᵥ O *ᵥ ((t / r) • (Oᴴ *ᵥ u)) = 0
        simp only [mulVec_mulVec, ← Matrix.mul_assoc, a, zero_mulVec]
      have square :
          ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
        calc
          _ = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w‖ := by
            rw [fixed _ ker, star_dot_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
          _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
          _ = _ := by
            rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
              Matrix.mul_assoc, gram, one_mulVec]
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (square ▸ length)
    have firstBound := bound (g := x⁻¹) congr($kernel ∘ inr ∘ inl)
    have secondBound := bound (g := (x * y)⁻¹) congr($kernel ∘ inr ∘ inr)
    refine ⟨w, ⟨?_, ?_⟩, product⟩
    · have vZero : v * O = 0 := congr(toRows₁ $kernel)
      change v *ᵥ O *ᵥ ((t / r) • (Oᴴ *ᵥ u)) = 0
      rw [mulVec_mulVec, vZero, zero_mulVec]
    · simp only [Level.closePairs, Set.mem_ofPred_eq, RealPlaceSizes.complexLevel_g, inv_one,
        Units.val_one, one_smul]
      refine ⟨mem_ball_zero_iff.2 (firstBound.trans_lt (by norm_num)), mem_ball_zero_iff.2 ?_⟩
      rw [show toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w - (x * y)⁻¹.val.val *ᵥ e *ᵥ w) =
        toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w) - toLp 2 ((x * y)⁻¹.val.val *ᵥ e *ᵥ w) from rfl]
      exact (norm_sub_le _ _).trans_lt (by linarith)
  have discVolume (R : ℝ) (nonneg : 0 ≤ R) :
      volume (closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow nonneg, ← ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  constructor
  · apply ENNReal.inv_le_inv.2
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((discVolume _ (by positivity)).symm.le.trans (measure_mono B))
    rw [div_pow, sq_sqrt rPos.le]
    nlinarith [pi_gt_three]
  · refine (measure_mono (t := closedBall (0 : ℂ) (3 / √‖r‖)) fun c hc ↦ ?_).trans ?_
    · have test : (↑(√‖r‖ / 9) : ℂ) ∈ closedBall (0 : ℂ) (√‖r‖ / 9) := by
        rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg (by positivity)]
      obtain ⟨w, hw, hPair⟩ := B test
      change star u ⬝ᵥ w = (↑(√‖r‖ / 9) : ℂ) at hPair
      obtain ⟨z, hz, z', hz', eq⟩ := hc w hw
      have formBound (a b : 𝔰.BesselIndex → ℂ) :
          ‖star a ⬝ᵥ 𝔰.J₁ *ᵥ b‖ ≤ ‖toLp 2 a‖ * ‖toLp 2 b‖ := by
        simpa [dotProduct_comm (star a), inner_toLp_toLp] using
          (norm_inner_J₁_le (v := toLp 2 a) (w := toLp 2 b))
      have near (z : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ))
          (hz : z ∈ hF.complexLevel.closePairs) :
          ‖toLp 2 z.1‖ < 4⁻¹ ∧ ‖toLp 2 z.2‖ < 2⁻¹ := by
        have first : ‖toLp 2 z.1‖ < 4⁻¹ := mem_ball_zero_iff.1 hz.1
        have diff : ‖toLp 2 z.1 - toLp 2 z.2‖ < 4⁻¹ := by
          simpa [Level.closePairs] using (mem_ball_zero_iff.1 hz.2)
        have reverse : ‖toLp 2 z.2‖ ≤ ‖toLp 2 z.1‖ + ‖toLp 2 z.1 - toLp 2 z.2‖ := by
          calc
            _ = ‖toLp 2 z.1 - (toLp 2 z.1 - toLp 2 z.2)‖ := by rw [_root_.sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        exact ⟨first, reverse.trans_lt (by linarith)⟩
      have hEq : ‖c‖ * (√‖r‖ / 9) =
          ‖star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1 - star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2‖ := by
        change star (c • u) ⬝ᵥ w = _ at eq
        rw [star_smul, smul_dotProduct, hPair, smul_eq_mul] at eq
        simpa [norm_mul, norm_star, norm_real, abs_of_nonneg (sqrt_nonneg _),
          RealPlaceSizes.complexLevel_g] using congrArg norm eq
      rw [mem_closedBall_zero_iff, le_div_iff₀ sqrtPos]
      have first : ‖star z.1 ⬝ᵥ 𝔰.J₁ *ᵥ z'.1‖ ≤ 4⁻¹ * 4⁻¹ :=
        (formBound _ _).trans (mul_le_mul_of_nonneg (near z hz).1.le (near z' hz').1.le
          (norm_nonneg _) (by positivity))
      have second : ‖star z.2 ⬝ᵥ 𝔰.J₁ *ᵥ z'.2‖ ≤ 2⁻¹ * 2⁻¹ :=
        (formBound _ _).trans (mul_le_mul_of_nonneg (near z hz).2.le (near z' hz').2.le
          (norm_nonneg _) (by positivity))
      have cap := (norm_sub_le _ _).trans (add_le_add first second)
      rw [← hEq] at cap
      linarith
    · rw [discVolume _ (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_pow, sq_sqrt rPos.le, inv_div, le_div_iff₀ rPos]
      field_simp
      linarith [pi_le_four]

/-- For L ≥ ρ, the gauge of the level at ℂ with sizes B_j = {x : |x| ≤ L^j} and constant Λ = L². -/
noncomputable def RealPlaceSizes.gauge (hF : RealPlaceSizes 𝔰 ρ s b) (hρ : ρ ≤ L := by rfl) :
  Gauge hF.complexLevel := by
  obtain ⟨hk, _, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.ten_le.trans hρ
  let size : Size (𝔰.middleGram (1 : ℂ)) := {
    ofSize := fun j ↦ {x | ‖x‖ ≤ L ^ j}
    mul_mem_ofSize := by
      intro i j x y hx hy
      change ‖x‖ ≤ L ^ i at hx
      change ‖y‖ ≤ L ^ j at hy
      change ‖x * y‖ ≤ L ^ (i + j)
      rw [pow_add]
      exact (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) (by positivity))
    sum_mem_ofSize := by
      intro i n _ f c k
      have entryBound (a : n) : ‖f a‖ ≤ L ^ i := k a
      have countBound : (Fintype.card n : ℝ) ≤ L := by
        have hcard : (Fintype.card n : ℝ) ≤ 𝔰.r + 1 := by exact_mod_cast c
        have rankBound : 8 * (𝔰.r : ℝ) ≤ L := hF.eight_mul_r_le_rho.trans hρ
        have positiveRank : 1 ≤ (𝔰.r : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨𝔰.z⟩
        linarith
      change ‖∑ a, f a‖ ≤ L ^ (i + 1)
      calc
        ‖∑ a, f a‖ ≤ ∑ a, ‖f a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : n, L ^ i := Finset.sum_le_sum fun a _ ↦ entryBound a
        _ = (Fintype.card n : ℝ) * L ^ i := by simp only [Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        _ ≤ L ^ (i + 1) := by rw [pow_succ']; gcongr
    neg_star_mem_ofSize := by simp
    zero_one_mem_ofSize := by
      intro i
      have nonneg : 0 ≤ L := by linarith
      have oneLe : 1 ≤ L := by linarith
      change ‖(0 : ℂ)‖ ≤ L ^ i ∧ ‖(1 : ℂ)‖ ≤ L ^ i
      exact ⟨by rw [norm_zero]; exact pow_nonneg nonneg _,
        by rw [norm_one]; exact one_le_pow₀ oneLe⟩
    gram_mem_ofSize := by
      simp [inv_eq_left_inv IsHermInvolution.mul_self,
        (entry_norm_bound_of_unitary IsHermInvolution.mem_unitary ..).trans, h4.trans'] }
  have half : ‖(1 + Complex.I) * (2 : ℂ)⁻¹‖ ≤ L := calc
    _ ≤ (‖(1 : ℂ)‖ + ‖Complex.I‖) * ‖(2 : ℂ)⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
    _ = 1 := by norm_num [norm_inv]
    _ ≤ L := by linarith
  have halfNorm : ‖(1 : ℂ) + Complex.I‖ * 2⁻¹ ≤ L := by
    simpa [norm_mul, norm_inv] using half
  have nonnegativeL : 0 ≤ L := by linarith
  refine ⟨size, .ofReal L ^ 2, fun _ ↦ by
      simpa [closedBall] using isCompact_closedBall (0 : ℂ) _,
    ?_, ?_, by
      dsimp only [size, HasMatSize]
      have nonneg : 0 ≤ L := by linarith
      have oneBound : 1 ≤ L := by linarith
      simp only [pow_one, ne_eq, complexLevel_g, Units.val_one, mem_ofPred_eq, norm_one,
        oneBound, complexLevel_toHyperbolicBasis, complexBasis, div_eq_mul_inv,
        Nat.succ_eq_add_one, Nat.reduceAdd, zero_empty, inclMatrix, of_apply, Sum.forall,
        elim_inl, Complex.norm_mul, norm_inv, Complex.norm_ofNat, forall_fin_two, isValue,
        cons_val_zero, cons_val_one, cons_val_fin_one, elim_inr, IsEmpty.forall_iff,
        submatrix_apply, Matrix.one_apply, id_eq, apply_ite, norm_zero, Subtype.forall,
        and_true, true_and, Pi.single_apply, mul_one, mul_zero, and_self, inl.injEq,
        Pi.one_apply, halfNorm, Pi.neg_apply, norm_neg, reduceCtorEq, ↓reduceIte, nonneg,
        implies_true, complexPlace_toTraceOne_τ, Units.val_inv_eq_inv_val,
        val_complexPlace_skewUnit, _root_.mul_inv_rev, inv_inv, inv_I, mul_neg,
        OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀, norm_I]
      intro a
      constructor
      · split <;> assumption
      · intro a' _
        split <;> assumption,
    by
      intro a ha i j
      change ‖a.val.val i j‖ ≤ L ^ 1
      rw [pow_one]
      exact (norm_apply_le_l2_opNorm ..).trans (ha.trans hρ),
    fun u h i ↦ by
      change ‖u i‖ ≤ L ^ 1
      rw [pow_one]
      exact (PiLp.norm_apply_le (toLp 2 u) i).trans (by
        have small : ‖toLp 2 u‖ < 4⁻¹ := mem_ball_zero_iff.1 h
        linarith),
    ?_, by
      have nonneg : 0 ≤ L := by linarith
      intro j
      change volume {z : ℂ | ‖z‖ ≤ L ^ j} ≤ (.ofReal L ^ 2) ^ (j + 1)
      rw [show {z : ℂ | ‖z‖ ≤ L ^ j} = closedBall 0 (L ^ j) by ext z; simp [closedBall]]
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (pow_nonneg nonneg _),
        ← ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow nonneg,
        ← ENNReal.ofReal_pow (sq_nonneg L)]
      apply ENNReal.ofReal_le_ofReal
      calc
        (L ^ j) ^ 2 * π ≤ (L ^ j) ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_le_four]) (sq_nonneg _)
        _ = (L ^ 2) ^ (j + 1) := by ring,
    fun σ _ j _ h ↦ quadricMeasure_norm_le h4 j (by omega),
    hF.exists_closePairs_majorant hρ⟩
  · refine ⟨?_, by omega⟩
    rw [← ENNReal.ofReal_pow nonnegativeL, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · exact ⟨by simpa using Real.two_le_pi.trans' (by norm_num : (1 : ℝ) ≤ 2),
      pow_ne_top ENNReal.ofReal_ne_top⟩
  · intro j u hu
    change ‖u.val‖ ≤ L ^ j at hu
    rw [complexPlace_md_apply, ← ofReal_norm]
    calc
      ENNReal.ofReal ‖u.val‖ ^ 2 ≤ ENNReal.ofReal (L ^ j) ^ 2 :=
        pow_le_pow_left (ENNReal.ofReal_le_ofReal hu) 2
      _ = (ENNReal.ofReal L ^ 2) ^ j := by
        rw [ENNReal.ofReal_pow nonnegativeL, ← pow_mul, ← pow_mul, Nat.mul_comm]

end GRH
