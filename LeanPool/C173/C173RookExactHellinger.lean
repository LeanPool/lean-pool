/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthRoot

/-! # The literal no-half Hellinger coefficient on the original fixed window -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

private theorem coeff_harmonic_path_probability {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr
      hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private theorem harmonic_path_rn_near_one (G : SimpleGraph Site) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hiR : R.InitialNoiseIndependent)
    (p : ℕ) (hp : p ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T,
      let Q := homogeneousObservedLaw (H := H) R
      let Q' := homogeneousObservedLaw (H := H) R'
      eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  obtain ⟨A, hA, hE⟩ := native_observedWeight_near_one G hα hκ hT R hiR hH p hp
  let a := A.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  let δ := min 1 (2 * (a + 1))⁻¹
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, 4 * a, hδ, by positivity, ?_⟩
  intro u hu hU R'
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let Q' := homogeneousObservedLaw (H := H) R'
  let : IsProbabilityMeasure Q := coeff_harmonic_path_probability R hH
  let f := homogeneousObservedWeight (H := H) R u
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hu₁ : u ≤ 1 := hU.trans (min_le_left _ _)
  have he : eLpNorm (f-1) p Q ≤ ENNReal.ofReal u * A := hE u hu.le hu₁
  have hfin : ENNReal.ofReal u * A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA
  have heM : MemLp (f-1) p Q := memLp_iff.2 (he.trans_lt hfin)
  have hOne : MemLp (1 : Call34.BrightPath H → ℝ) p Q := memLp_const 1
  have hf : MemLp f p Q := by simpa only [sub_add_cancel] using heM.add hOne
  have heN : lpNorm (f-1) p Q ≤ a * u := by
    rw [← toReal_eLpNorm]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le, a, mul_comm] using
      ENNReal.toReal_mono hfin.ne he
  have hsmall : a * u ≤ 1/2 := by
    have hh := hU.trans (min_le_right (1 : ℝ) (2 * (a + 1))⁻¹)
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 2 * (a + 1))] at hh
    nlinarith only [hh, hu.le]
  let F := ∫ y, f y ∂Q
  let r (y : Call34.BrightPath H) := f y/F
  obtain ⟨_, hr, hrN⟩ := normalize_near_one hp₁ (by simp) hf heN hsmall
  obtain ⟨hF, hL⟩ := native_homogeneous_observed_quotient G hα hκ hT hu.le R hiR R' hH
    (hf.integrable hp₁)
  obtain ⟨hfMeas, hfNonneg⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  have hLaw : Q' = Q.withDensity (ENNReal.ofReal ∘ r) := hL
  have hm : Measurable (ENNReal.ofReal ∘ r) := ENNReal.measurable_ofReal.comp (hfMeas.div_const _)
  have hAe : (fun y ↦ (Q'.rnDeriv Q y).toReal-1) =ᵐ[Q] (r-1) := by
    rw [hLaw]
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
      hm.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
        Measure.rnDeriv_self Q] with y hy hY
    rw [hy, hY, mul_one]
    change (ENNReal.ofReal (f y/F)).toReal-1 = f y/F-1
    rw [ENNReal.toReal_ofReal (div_nonneg (hfNonneg y) hF.le)]
  rw [eLpNorm_congr_ae hAe, ← ofReal_lpNorm (hr.sub hOne)]
  apply ENNReal.ofReal_le_ofReal
  change lpNorm (fun y ↦ r y-1) p Q ≤ 4 * a * u
  simpa only [mul_assoc] using hrN

private theorem pair_path_rn_near_one (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (p : ℕ) (hp : p ≠ 0) :
    ∀ R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u) := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ R : GibbsQuarticPath P K 0 0 T, R.InitialNoiseIndependent →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
        ∀ R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T,
        let Q := homogeneousObservedLaw (H := H) R
        let Q' := homogeneousObservedLaw (H := H) R'
        eLpNorm (fun y ↦ (Q'.rnDeriv Q y).toReal-1) p Q ≤ ENNReal.ofReal (C * u)
  rw [hK]
  intro R hiR
  exact harmonic_path_rn_near_one (pairSimpleGraph G) hα hκ hT hH R hiR p hp


/-- Total coupling chart for the original observed law family. Only the
strictly positive side carries target witnesses; zero and negative
values are given the harmless reference used off the right filter. -/
def positiveWindowLawFamily {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H))
    (X : ∀ u : ℝ, 0 < u → GibbsQuarticPath P K (fun _ ↦ u) 0 T)
    (u : ℝ) : Measure (Call34.BrightPath H) :=
  if hu : 0 < u then homogeneousObservedLaw (H := H) (X u hu) else Q

omit [IsProbabilityMeasure P] in
/-- At a positive coupling the family is precisely the original observed law. -/
theorem positiveWindowLawFamily_pos {K : Matrix Site Site ℝ} {T : ℝ} {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H))
    (X : ∀ u : ℝ, 0 < u → GibbsQuarticPath P K (fun _ ↦ u) 0 T) {u : ℝ} (hu : 0 < u) :
    positiveWindowLawFamily Q X u = homogeneousObservedLaw (H := H) (X u hu) := by
  unfold positiveWindowLawFamily
  exact dite_eq_left hu

omit [IsProbabilityMeasure P] in
private theorem squared_norm_of_strong {Y : Type*} [MeasurableSpace Y]
    {I : Type*} {l : Filter I} {Q : Measure Y} {f : I → Y → ℝ} {q : Y → ℝ}
    (hq : MemLp q 2 Q) (hf : ∀ᶠ u in l, MemLp (f u) 2 Q)
    (hE : Tendsto (fun u ↦ ∫ y, (f u y - q y) ^ 2 ∂Q) l (𝓝 0)) :
    Tendsto (fun u ↦ ∫ y, (f u y) ^ 2 ∂Q) l (𝓝 (∫ y, (q y) ^ 2 ∂Q)) := by
  let Sq (g : Y → ℝ) := ∫ y, (g y) ^ 2 ∂Q
  have hSq (g : Y → ℝ) : 0 ≤ Sq g := integral_nonneg fun _ ↦ sq_nonneg _
  have hBound : ∀ᶠ u in l, dist (Real.sqrt (Sq (f u))) (Real.sqrt (Sq q)) ≤
      Real.sqrt (Sq (f u-q)) := by
    filter_upwards [hf] with u hu
    have hd := dist_norm_norm_le (hu.toLp (f u)) (hq.toLp q)
    rw [← hu.toLp_sub hq] at hd
    simp only [Lp.norm_toLp, C173.eLpNorm_two_eq_sqrt_integral_sq hu,
      C173.eLpNorm_two_eq_sqrt_integral_sq hq, C173.eLpNorm_two_eq_sqrt_integral_sq (hu.sub hq),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
    exact hd
  have hyv : Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp hE
    change Tendsto (fun u ↦ Real.sqrt (Sq (f u-q))) l (𝓝 (Real.sqrt 0)) at ht
    rw [Real.sqrt_zero] at ht
    exact ht
  have ht : Tendsto (fun u ↦ Real.sqrt (Sq (f u))) l (𝓝 (Real.sqrt (Sq q))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hyv
      (Eventually.of_forall fun _ ↦ dist_nonneg) hBound
  simpa only [Real.sq_sqrt (hSq _)] using ht.pow 2

/-- Exact positive leading coefficient for the actual fixed-window
Rook--Shrikhande Hellinger law, with the manuscript no-half convention.
Native target families are only supplied for strictly positive coupling. -/
theorem actual_rook_shrikhande_path_hellinger_coefficient {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let c := (∫ y, (q y) ^ 2 ∂Q)/4
    0 < c ∧ Tendsto (fun u ↦ hierarchySquaredHellinger Q
      (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily Q S' u) / u ^ 8)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 c) := by
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let q := nativePathFourth (H := H) R S
  let : IsProbabilityMeasure Q := coeff_harmonic_path_probability R hH
  have hQS : Q = homogeneousObservedLaw (H := H) S := coefficient_common_reference hα hκ.le
    hT hH R S hiR hiS
  let r (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q R' u).rnDeriv Q y).toReal
  let s (u : ℝ) (y : Call34.BrightPath H) := ((positiveWindowLawFamily Q S' u).rnDeriv Q y).toReal
  obtain ⟨hq, δ, C, hδ, hC, hE⟩ := native_path_fourth_density_error (M := M) (M' := M')
    hα hκ.le hT R S hiR hiS hH
  obtain ⟨δR, A, hδR, hA, hNearR⟩ := pair_path_rn_near_one (M := M) .rook hα hκ.le hT hH 10
    (by decide) R hiR
  obtain ⟨δS, B, hδS, hB, hNearS⟩ := pair_path_rn_near_one (M := M') .shrikhande hα hκ.le hT
    hH 10 (by decide) S hiS
  let ε := min δ (min δR δS)
  have hε : 0 < ε := lt_min hδ (lt_min hδR hδS)
  have hRp (u : ℝ) (hu : 0 < u) : positiveWindowLawFamily Q R' u = homogeneousObservedLaw (H
    := H) (R' u hu) :=
    positiveWindowLawFamily_pos Q R' hu
  have hSp (u : ℝ) (hu : 0 < u) : positiveWindowLawFamily Q S' u = homogeneousObservedLaw (H
    := H) (S' u hu) :=
    positiveWindowLawFamily_pos Q S' hu
  have hErr (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      let E := fun y ↦ r u y-s u y-u ^ 4 * q y
      MemLp E 2 Q ∧ lpNorm E 2 Q ≤ C * u ^ 5 := by
    simpa only [r, s, hRp u hu, hSp u hu] using hE u hu (hU.trans (min_le_left _ _)) (R' u
      hu) (S' u hu)
  have hr₁ (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      eLpNorm (fun y ↦ r u y-1) 10 Q ≤ ENNReal.ofReal (A * u) := by
    simpa only [r, hRp u hu, Nat.cast_ofNat] using hNearR u hu ((hU.trans (min_le_right _
      _)).trans (min_le_left _ _)) (R' u hu)
  have hs₁ (u : ℝ) (hu : 0 < u) (hU : u ≤ ε) :
      eLpNorm (fun y ↦ s u y-1) 10 Q ≤ ENNReal.ofReal (B * u) := by
    have hh := hNearS u hu ((hU.trans (min_le_right _ _)).trans (min_le_right _ _)) (S' u hu)
    dsimp only at hh
    rw [← hQS] at hh
    simpa only [s, hSp u hu, Nat.cast_ofNat] using hh
  have hm (V : ℝ → Measure (Call34.BrightPath H)) (u : ℝ) :
      Measurable (fun y ↦ ((V u).rnDeriv Q y).toReal) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  obtain ⟨hRootM, hRoot⟩ := fourth_root_from_actual_error (hm _) (hm _)
    (fun _ _ ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩) hq hε hC hA hB hErr hr₁ hs₁
  let z (u : ℝ) (y : Call34.BrightPath H) := (u ^ 4)⁻¹ * (Real.sqrt (r u y)-Real.sqrt (s u y))
  have hqM : MemLp (fun y ↦ q y/2) 2 Q := by
    simpa only [div_eq_inv_mul] using hq.const_mul (2 : ℝ)⁻¹
  have hzM : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, MemLp (z u) 2 Q := by
    filter_upwards [hRootM] with u hu
    have hr : MemLp (fun y ↦ z u y - q y / 2) 2 Q := hu
    have he : (fun y ↦ z u y-q y/2) + (fun y ↦ q y/2) = z u := by
      funext y
      change (z u y-q y/2) + q y/2 = z u y
      ring
    rw [← he]
    exact hr.add hqM
  have ht := squared_norm_of_strong hqM hzM hRoot
  have hqscale : (∫ y, (q y/2) ^ 2 ∂Q) = (∫ y, (q y) ^ 2 ∂Q)/4 := by
    simp only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, integral_div]
  rw [hqscale] at ht
  have hZ (u : ℝ) : (∫ y, (z u y) ^ 2 ∂Q) =
      hierarchySquaredHellinger Q (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily
        Q S' u)/u ^ 8 := by
    unfold z hierarchySquaredHellinger
    have hpow : ((u ^ 4)⁻¹) ^ 2 = (u ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
    simp only [mul_pow, hpow, integral_const_mul, div_eq_inv_mul, r, s]
  have hLim := ht.congr' (Eventually.of_forall hZ)
  refine ⟨?_, hLim⟩
  obtain ⟨Δ, c, hΔ, hc, hL⟩ := actual_rook_shrikhande_path_hellinger_lower (M := M) (M' := M')
    hα hκ hT R S hiR hiS hH
  have hlow : ∀ᶠ u : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      c ≤ hierarchySquaredHellinger Q (positiveWindowLawFamily Q R' u)
        (positiveWindowLawFamily Q S' u)/u ^ 8 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (eventually_le_nhds hΔ).filter_mono nhdsWithin_le_nhds] with u hu hU
    have hu' : 0 < u := hu
    rw [le_div_iff₀ (pow_pos hu' 8), hRp u hu', hSp u hu']
    exact hL u hu' hU (R' u hu') (S' u hu')
  exact hc.trans_le (ge_of_tendsto hLim hlow)

end C173.RookPath
