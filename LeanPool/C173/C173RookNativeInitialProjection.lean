/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173InitialProjection
public import LeanPool.C173.C173RookExactHellinger
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact date-zero projection in C173 Theorem 5 -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology

namespace C173.RookPath

open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)
open RootDensity (harmonicGraphMatrix)
open SpringProfile (condExpL2_rnDeriv_contrast fourth_order_initial_projection
  staticHermiteContrast)

private theorem observed_probability {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Matrix Site Site ℝ} {v : Site → ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K v 0 T) {H : ℝ≥0} (hH : 0 < H) :
    IsProbabilityMeasure (homogeneousObservedLaw (H := H) R) := by
  let : IsProbabilityMeasure (P.map (R.stateSegment H)) :=
    (Measure.isProbabilityMeasure_map_iff
      (R.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH))).2 inferInstance
  have hm : Measurable (Call34.observe (ι := Site) (H := (H : ℝ))) :=
    (ContinuousMap.continuous_postcomp _).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

private theorem observed_rnDeriv_memLp {Ω X : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {M : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    (G : PairGraph) {α κ T u : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ u)
    {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T),
      R.InitialNoiseIndependent →
      ∀ (R' : GibbsQuarticPath M (pairStiffness G α κ) (fun _ ↦ u) 0 T),
      let Q := homogeneousObservedLaw (H := H) R
      let A := homogeneousObservedLaw (H := H) R'
      MemLp (homogeneousObservedWeight (H := H) R u) 2 Q →
      A ≪ Q ∧ MemLp (fun y ↦ (A.rnDeriv Q y).toReal) 2 Q := by
  let K : Site → Site → ℝ := pairStiffness G α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix (pairSimpleGraph G) α κ
  have hK : K = K' := congrArg (fun k : Matrix Site Site ℝ ↦ (k : Site → Site → ℝ))
    (pairStiffness_eq_harmonicGraphMatrix G α κ)
  change ∀ (R : GibbsQuarticPath P K 0 0 T), R.InitialNoiseIndependent →
    ∀ (R' : GibbsQuarticPath M K (fun _ ↦ u) 0 T),
    let Q := homogeneousObservedLaw (H := H) R
    let A := homogeneousObservedLaw (H := H) R'
    MemLp (homogeneousObservedWeight (H := H) R u) 2 Q →
    A ≪ Q ∧ MemLp (fun y ↦ (A.rnDeriv Q y).toReal) 2 Q
  rw [hK]
  intro R hiR R'
  dsimp only
  let Q := homogeneousObservedLaw (H := H) R
  let A := homogeneousObservedLaw (H := H) R'
  let f := homogeneousObservedWeight (H := H) R u
  let D := ∫ y, f y ∂Q
  change MemLp f 2 Q → A ≪ Q ∧ MemLp (fun y ↦ (A.rnDeriv Q y).toReal) 2 Q
  intro hf
  let : IsProbabilityMeasure Q := observed_probability R hH
  obtain ⟨hD, hL⟩ := native_homogeneous_observed_quotient (pairSimpleGraph G)
    hα hκ hT hu R hiR R' hH (hf.integrable (by norm_num))
  have hLaw : A = Q.withDensity (fun y ↦ ENNReal.ofReal (f y / D)) := hL
  obtain ⟨hfMeas, hfNonneg⟩ := homogeneous_observedWeight_measurable_nonneg (H := H) R u
  have hm : Measurable (fun y ↦ ENNReal.ofReal (f y / D)) :=
    ENNReal.measurable_ofReal.comp (hfMeas.div_const D)
  refine ⟨?_, ?_⟩
  · rw [hLaw]
    exact withDensity_absolutelyContinuous _ _
  have hAe : (fun y ↦ (A.rnDeriv Q y).toReal) =ᵐ[Q] fun y ↦ f y / D := by
    rw [hLaw]
    filter_upwards [Measure.rnDeriv_withDensity_left (μ := Q) (ν := Q)
      hm.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
      Measure.rnDeriv_self Q] with y hy hQ
    rw [hy, hQ, mul_one, ENNReal.toReal_ofReal (div_nonneg (hfNonneg y) hD.le)]
  have hr : MemLp (fun y ↦ f y / D) 2 Q := by
    simpa only [div_eq_inv_mul] using hf.const_mul D⁻¹
  exact hr.ae_eq hAe.symm

private theorem mapped_rnDeriv_memLp {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {A Q : Measure Y} [IsFiniteMeasure A] [IsFiniteMeasure Q]
    {i : Y → Z} (hi : Measurable i) (hAQ : A ≪ Q)
    (hA : MemLp (fun y ↦ (A.rnDeriv Q y).toReal) 2 Q) :
    MemLp (fun y ↦ ((A.map i).rnDeriv (Q.map i) (i y)).toReal) 2 Q :=
  (MemLp.condExp (m := MeasurableSpace.comap i ‹MeasurableSpace Z›)
    (by norm_num) hA).ae_eq (toReal_rnDeriv_map hAQ hi).symm

-- The contrast is only known to be square-integrable on a right neighborhood of zero.
private def contrastL2 {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} (f : Y → ℝ) : Lp ℝ 2 Q := by
  classical
  exact if h : MemLp f 2 Q then h.toLp f else 0

private theorem contrastL2_eq {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {f : Y → ℝ} (hf : MemLp f 2 Q) : contrastL2 f = hf.toLp f := by
  classical
  simp only [contrastL2, dite_eq_left hf]

private theorem fourth_limit_from_error {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {d : ℝ → Y → ℝ} {q : Y → ℝ} (hq : MemLp q 2 Q) (C : ℝ)
    (hError : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      MemLp (d u) 2 Q ∧ lpNorm (d u - u ^ 4 • q) 2 Q ≤ C * u ^ 5) :
    Tendsto (fun u : ℝ ↦ (u ^ 4)⁻¹ • contrastL2 (Q := Q) (d u))
      (𝓝[>] 0) (𝓝 (hq.toLp q)) := by
  have huLimit : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSmall : Tendsto (fun u : ℝ ↦ C * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul huLimit
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hError] with u hu hE
  have hu' : 0 < u := hu
  obtain ⟨hd, hE⟩ := hE
  have hpow : u ^ 4 ≠ 0 := pow_ne_zero _ hu'.ne'
  have hInv : 0 ≤ (u ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hu'.le _)
  let hR := hd.sub (hq.const_smul (u ^ 4))
  have hClass : (hR.const_smul (u ^ 4)⁻¹).toLp ((u ^ 4)⁻¹ • (d u - u ^ 4 • q)) =
      (u ^ 4)⁻¹ • hd.toLp (d u) - hq.toLp q := by
    rw [MemLp.toLp_const_smul (u ^ 4)⁻¹ hR, MemLp.toLp_sub hd (hq.const_smul (u ^ 4)),
      MemLp.toLp_const_smul (u ^ 4) hq,
      smul_sub, smul_smul, inv_mul_cancel₀ hpow, one_smul]
  rw [dist_eq_norm, contrastL2_eq hd, ← hClass, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hInv]
  calc
    _ ≤ (u ^ 4)⁻¹ * (C * u ^ 5) := mul_le_mul_of_nonneg_left hE hInv
    _ = C * ((u ^ 4)⁻¹ * u ^ 5) := by ring
    _ = C * u := by rw [pow_succ u 4, ← mul_assoc (u ^ 4)⁻¹ (u ^ 4) u, inv_mul_cancel₀ hpow,
      one_mul]

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

/-- The unhalved squared Hellinger integral for the fixed-window path laws,
divided by the eighth power of the coupling, tends to one quarter of the squared
`L²(Q)` norm of the full centered fourth path coefficient, a positive limit.
Here `Q` is the common observed harmonic law. Conditioning the full path coefficient
on the initial scalar observation gives the scaled static Hermite coefficient,
whose `L²(Q)` norm is a lower bound on the full path coefficient's norm. -/
theorem actual_rook_shrikhande_theorem5 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T) :
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let q₀ (y : Call34.BrightPath H) :=
      (T/α ^ 2) ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T (readInitial H y))
    let c := (∫ y, (q y) ^ 2 ∂Q)/4
    (∃ (hq : MemLp q 2 Q) (hq₀ : MemLp q₀ 2 Q),
      (condExpL2 (μ := Q) ℝ ℝ (measurable_readInitial H).comap_le (hq.toLp q) : Lp ℝ 2 Q) =
        hq₀.toLp q₀ ∧ ‖hq₀.toLp q₀‖ ≤ ‖hq.toLp q‖) ∧
    0 < c ∧ Tendsto (fun u ↦ hierarchySquaredHellinger Q
      (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily Q S' u) / u ^ 8)
      (𝓝[>] 0) (𝓝 c) := by
  dsimp only
  refine ⟨?_, actual_rook_shrikhande_path_hellinger_coefficient hα hκ hT R S hiR hiS hH R' S'⟩
  let Q := homogeneousObservedLaw (H := H) R
  let V := staticReference α T
  let i := readInitial H
  have hi : Measurable i := measurable_readInitial H
  let Qr := positiveWindowLawFamily Q R'
  let Qs := positiveWindowLawFamily Q S'
  let q := nativePathFourth (H := H) R S
  let v := T/α ^ 2
  let qStatic (y : ℝ) := v ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y)
  let q₀ := qStatic ∘ i
  let d (u : ℝ) (y : Call34.BrightPath H) := ((Qr u).rnDeriv Q y).toReal -
    ((Qs u).rnDeriv Q y).toReal
  let dStatic (u : ℝ) (y : ℝ) := ((actualStaticObservedLaw .rook α κ T u).rnDeriv V y).toReal -
    ((actualStaticObservedLaw .shrikhande α κ T u).rnDeriv V y).toReal
  let d₀ (u : ℝ) := dStatic u ∘ i
  let : IsProbabilityMeasure Q := observed_probability R hH
  have hQS : Q = homogeneousObservedLaw (H := H) S :=
    coefficient_common_reference hα hκ.le hT hH R S hiR hiS
  have hMap : MeasurePreserving i Q V :=
    ⟨hi, native_window_initial_reference .rook hα hκ.le hT R hH⟩
  have hStatic : MemLp qStatic 2 V := by
    rw [show qStatic = nativeCenteredFourth α κ T from
      (native_centered_fourth_eq_profile hα hκ.le hT).symm]
    exact nativeCenteredFourth_memLp α κ T
  have hq₀ : MemLp q₀ 2 Q := hStatic.comp_measurePreserving hMap
  obtain ⟨_, _, _, _, _, hWeights⟩ :=
    native_pair_fourth_raw_error hα hκ.le hT R S hiR hiS hH
  obtain ⟨hq, δ, C, hδ, _, hPathError⟩ :=
    native_path_fourth_density_error (M := M) (M' := M') hα hκ.le hT R S hiR hiS hH
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hStaticError⟩ :=
    actual_static_density_eq30 hα hκ.le hT R S hiR hiS hH
  have hPositive : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have hPaired : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      MemLp (d u) 2 Q ∧ MemLp (d₀ u) 2 Q ∧
        (condExpL2 (μ := Q) ℝ ℝ hi.comap_le (contrastL2 (d u)) : Lp ℝ 2 Q) =
        contrastL2 (d₀ u) := by
    filter_upwards [hPositive,
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with u hu hU
    have hr : Qr u = homogeneousObservedLaw (H := H) (R' u hu) :=
      positiveWindowLawFamily_pos Q R' hu
    have hs : Qs u = homogeneousObservedLaw (H := H) (S' u hu) :=
      positiveWindowLawFamily_pos Q S' hu
    let : IsProbabilityMeasure (Qr u) := hr.symm ▸ observed_probability (R' u hu) hH
    let : IsProbabilityMeasure (Qs u) := hs.symm ▸ observed_probability (S' u hu) hH
    have hWeightR : MemLp (homogeneousObservedWeight (H := H) R u) 2 Q :=
      (hWeights u hu.le hU).1.1
    have hWeightS : MemLp (homogeneousObservedWeight (H := H) S u) 2
        (homogeneousObservedLaw (H := H) S) := by
      rw [← hQS]
      exact (hWeights u hu.le hU).2.1.1
    have hR : Qr u ≪ Q ∧ MemLp (fun y ↦ ((Qr u).rnDeriv Q y).toReal) 2 Q := by
      rw [hr]
      exact observed_rnDeriv_memLp .rook hα hκ.le hT hu.le hH R hiR (R' u hu) hWeightR
    have hS : Qs u ≪ Q ∧ MemLp (fun y ↦ ((Qs u).rnDeriv Q y).toReal) 2 Q := by
      rw [hs, hQS]
      exact observed_rnDeriv_memLp .shrikhande hα hκ.le hT hu.le hH S hiS (S' u hu) hWeightS
    have hMr : (Qr u).map i = actualStaticObservedLaw .rook α κ T u := by
      rw [hr]
      exact native_window_initial_law .rook (R' u hu) hH
    have hMs : (Qs u).map i = actualStaticObservedLaw .shrikhande α κ T u := by
      rw [hs]
      exact native_window_initial_law .shrikhande (S' u hu) hH
    have hmR := mapped_rnDeriv_memLp hi hR.1 hR.2
    have hmS := mapped_rnDeriv_memLp hi hS.1 hS.2
    have hPull : (fun y ↦ (((Qr u).map i).rnDeriv (Q.map i) (i y)).toReal) -
        (fun y ↦ (((Qs u).map i).rnDeriv (Q.map i) (i y)).toReal) = d₀ u := by
      rw [hMr, hMs, hMap.map_eq]
      rfl
    have hd : MemLp (d u) 2 Q := hR.2.sub hS.2
    have hd₀ : MemLp (d₀ u) 2 Q := hPull ▸ hmR.sub hmS
    refine ⟨hd, hd₀, ?_⟩
    rw [contrastL2_eq hd, contrastL2_eq hd₀]
    change (condExpL2 (μ := Q) ℝ ℝ hi.comap_le ((hR.2.sub hS.2).toLp _) : Lp ℝ 2 Q) =
      hd₀.toLp (d₀ u)
    rw [MemLp.toLp_sub hR.2 hS.2,
      condExpL2_rnDeriv_contrast hR.1 hS.1 hi hR.2 hS.2 hmR hmS,
      ← MemLp.toLp_sub hmR hmS]
    exact (hmR.sub hmS).toLp_congr hd₀ (Eventually.of_forall fun y ↦ congrFun hPull y)
  have hPath : Tendsto (fun u ↦ (u ^ 4)⁻¹ • contrastL2 (Q := Q) (d u))
      (𝓝[>] 0) (𝓝 (hq.toLp q)) := by
    apply fourth_limit_from_error hq C
    filter_upwards [hPositive, hPaired,
      (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with u hu hPair hU
    refine ⟨hPair.1, ?_⟩
    change lpNorm (fun y ↦ ((Qr u).rnDeriv Q y).toReal -
      ((Qs u).rnDeriv Q y).toReal - u ^ 4 * q y) 2 Q ≤ C * u ^ 5
    rw [show Qr u = homogeneousObservedLaw (H := H) (R' u hu) from
      positiveWindowLawFamily_pos Q R' hu,
      show Qs u = homogeneousObservedLaw (H := H) (S' u hu) from
        positiveWindowLawFamily_pos Q S' hu]
    exact (hPathError u hu hU (R' u hu) (S' u hu)).2
  have hInitial : Tendsto (fun u ↦ (u ^ 4)⁻¹ • contrastL2 (Q := Q) (d₀ u))
      (𝓝[>] 0) (𝓝 (hq₀.toLp q₀)) := by
    apply fourth_limit_from_error hq₀ (C₀ * v ^ 5)
    filter_upwards [hPositive, hPaired,
      (eventually_le_nhds hδ₀).filter_mono nhdsWithin_le_nhds] with u hu hPair hU
    refine ⟨hPair.2.1, ?_⟩
    have hRes : dStatic u - u ^ 4 • qStatic = fun y ↦ dStatic u y -
        (u * T/α ^ 2) ^ 4 * staticHermiteContrast (κ/α) (standardObservation α T y) := by
      funext y
      rw [mul_div_assoc, mul_pow]
      change dStatic u y - u ^ 4 * (v ^ 4 * _) = dStatic u y - (u ^ 4 * v ^ 4) * _
      rw [mul_assoc]
    have hBound :
        MemLp (dStatic u - u ^ 4 • qStatic) 2 V ∧
        eLpNorm (dStatic u - u ^ 4 • qStatic) 2 V ≤ ENNReal.ofReal (C₀ * (u * T/α ^ 2) ^ 5) := by
      rw [hRes]
      exact hStaticError u hu hU
    change lpNorm ((dStatic u - u ^ 4 • qStatic) ∘ i) 2 Q ≤ (C₀ * v ^ 5) * u ^ 5
    rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hBound.1.aestronglyMeasurable hMap]
    calc
      _ ≤ (ENNReal.ofReal (C₀ * (u * T/α ^ 2) ^ 5)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound.2
      _ = (C₀ * v ^ 5) * u ^ 5 := by
        have hv : 0 ≤ v := by dsimp only [v]; positivity
        rw [mul_div_assoc, ENNReal.toReal_ofReal (mul_nonneg hC₀ (pow_nonneg (mul_nonneg
          hu.le hv) _)),
          mul_pow]
        ring
  exact ⟨hq, hq₀, fourth_order_initial_projection hi.comap_le
    (hPaired.mono fun _ h ↦ h.2.2) hPath hInitial⟩

end C173.RookPath
