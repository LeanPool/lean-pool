/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Interface.Gibbs
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.Numerator
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.CameronMartinBridge
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.TwoTimeSplit
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.Tube

/-! # DAU-L31 / DAU-L32′ for one line: the avoidance ratio `X = G(NI_J) / G(NI)`

Dau24 Lemma 3.1 (dau 763–840) and Lemma 3.2 (dau 841–958) in the form used for U7m
(DAU24-PLAN §2.6, N4–N5). For the rate-2 bridge `G` on `[-S, S]` from `x` to `y` and a wall `g`,
let `NI = {g < X on [-S, S]}` and `NI_J = {g < X on J}`, `J = [-S, 0] ∪ [T, S]`. Let `H` bound
`g + 1` on `[0, T]`, `h = max (H - g(0)) (H - g(T))`, `θ = h / (2 (S - T))`,
`κ = (1/S + 1/(S - T)) / 4`, `Y(X) = (X(0) - x)⁺ + (X(T) - y)⁺`. Then
(`bridge_avoid_ratio_bound`), with `p > 0` the tube probability of the bridge on `[0, T]`,

`G(NI_J)⁵ ≤ (32 e^{4 κ h²} / p⁴) · G(NI)⁴ · ∫_{NI_J} e^{4 θ Y} dG`,

i.e. `X⁴ ≤ (32 e^{4κh²}/p⁴) · E[e^{4θY} | NI_J]`.

Proof.
* (Lemma 3.1 core) By the two-time split, `G(NI) = ∫_{NI_J} P_{bridge[0,T]}(X(0), X(T))(avoid) dG`,
  and the middle bridge avoids `g` with probability `≥ p` when both endpoints are `≥ H` (it stays
  within `1` of its chord). So `G(NI) ≥ p · G(NI_J ∩ {X(0) ≥ H, X(T) ≥ H})`.
* (Lemma 3.2, with the mean replacing the median of 2.5(b)) Shift by the tent of height `h`
  (DAU-L33, `dau24_bridge_tent_shift_lower`): `NI_J` is closed under the shift, a shifted path
  of `NI_J` has both values `≥ H`, and the Cameron–Martin density is `≥ e^{-θY - κh²}`.
  Restrict to `{θ Y ≤ λ}` with `e^{4λ} = 2 E[e^{4θY} | NI_J]`, which has conditional
  probability `≥ 1/2` by Markov's inequality. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs KPZIdentification.Dau24.Interface
  KPZIdentification.Dau24.Toolkit

variable {S : ℝ} {T : ℝ≥0}

/-- Full avoidance on `[-S, S]` is outer avoidance plus avoidance by the middle piece. -/
theorem wallAvoid_eq_jAvoid_inter (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (g : C(ℝ, ℝ)) :
    wallAvoid (-S) S g = jAvoid S T g ∩
      (dau24SplitMid (a := 0) (b := (T : ℝ)) hS0 hTS) ⁻¹' wallAvoid 0 T g := by
  ext X
  simp only [wallAvoid, jAvoid, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun u _ => h u, fun u => h (dau24SplitIncl hS0 hTS u)⟩
  · rintro ⟨h1, h2⟩ u
    by_cases hu0 : u.1 ≤ 0
    · exact h1 u (Or.inl hu0)
    by_cases huT : (T : ℝ) ≤ u.1
    · exact h1 u (Or.inr huT)
    exact h2 ⟨u.1, le_of_lt (not_le.1 hu0), le_of_lt (not_le.1 huT)⟩

/-- A path within `1` of a chord whose endpoints are `≥ H` stays above a wall `≤ H - 1`. -/
theorem tube_subset_wallAvoid {T' : ℝ} (hT : 0 < T') {x' y' H : ℝ} (hx : H ≤ x') (hy : H ≤ y')
    (g : C(ℝ, ℝ)) (hg : ∀ u ∈ Icc 0 T', g u ≤ H - 1) :
    {Z : C(Icc 0 T', ℝ) | ‖Z - brownianBridgePath hT x' y' 0‖ < 1} ⊆ wallAvoid 0 T' g := by
  intro Z hZ u
  have hdist : |Z u - brownianBridgePath hT x' y' 0 u| < 1 := by
    have := (Z - brownianBridgePath hT x' y' 0).norm_coe_le_norm u
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hZ
  rw [dau24_brownianBridgePath_zero_apply] at hdist
  have hfrac : 0 ≤ (u.1 - 0) / (T' - 0) ∧ (u.1 - 0) / (T' - 0) ≤ 1 := by
    rw [sub_zero, sub_zero]
    exact ⟨div_nonneg u.2.1 hT.le, (div_le_one hT).2 u.2.2⟩
  have hchord : H ≤ x' + (u.1 - 0) / (T' - 0) * (y' - x') := by
    nlinarith [hfrac.1, hfrac.2]
  have := hg u u.2
  have := (abs_lt.1 hdist).1
  linarith

/-- **Lemma 3.1 core (one line).** `p · G(NI_J ∩ {X(0) ≥ H, X(T) ≥ H}) ≤ G(NI)`. -/
theorem bridge_avoid_ge_tube (hS : -S < S) (hS0 : -S ≤ 0) (hT : (0 : ℝ) < T)
    (hTS : (T : ℝ) ≤ S) {p : ℝ≥0∞}
    (hp : ∀ x' y' : ℝ, (brownianBridgeLaw hT x' y' (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Icc 0 (T : ℝ), ℝ)) {Z | ‖Z - brownianBridgePath hT x' y' 0‖ < 1} = p)
    (x y : ℝ) (g : C(ℝ, ℝ)) (H : ℝ) (hg : ∀ u ∈ Icc 0 (T : ℝ), g u ≤ H - 1) :
    p * (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ))
        (jAvoid S T g ∩ {X | H ≤ X (ptZero hS0 hTS) ∧ H ≤ X (ptT hS0 hTS)}) ≤
      (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (wallAvoid (-S) S g) := by
  set G := (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
    Measure C(Icc (-S) S, ℝ))
  set pA := dau24PtA hS0 hT hTS
  set pB := dau24PtB hS0 hT hTS
  have hJ := measurableSet_jAvoid (S := S) (T := T) g
  let E : Set C(Icc (-S) S, ℝ) := jAvoid S T g ∩ {X | H ≤ X pA ∧ H ≤ X pB}
  have hE : MeasurableSet E := hJ.inter ((measurableSet_le measurable_const
    (ContinuousMap.measurable_eval _)).inter (measurableSet_le measurable_const
    (ContinuousMap.measurable_eval _)))
  have hM := measurableSet_wallAvoid 0 (T : ℝ) g
  let F : C(Icc (-S) S, ℝ) × C(Icc 0 (T : ℝ), ℝ) → ℝ≥0∞ :=
    fun q => E.indicator 1 q.1 * (wallAvoid 0 T g).indicator 1 q.2
  have hF : Measurable F := ((measurable_one.indicator hE).comp measurable_fst).mul
    ((measurable_one.indicator hM).comp measurable_snd)
  -- `E` is an event of the outer path.
  have hEO (X : C(Icc (-S) S, ℝ)) : dau24SplitOuter hS0 hT hTS X ∈ E ↔ X ∈ E := by
    simp only [E, mem_inter_iff, mem_ofPred_eq, splitOuter_mem_jAvoid_iff,
      pA, pB, dau24SplitOuter_apply_ptA, dau24SplitOuter_apply_ptB]
  have hsplit := dau24_bridge_two_time_split 2 hS hS0 hT hTS x y F hF
  -- `G(NI) ≥ G(E ∩ {mid avoids}) = ∫ F(outer, mid) dG`.
  have hsub : E ∩ (dau24SplitMid (a := 0) (b := (T : ℝ)) hS0 hTS) ⁻¹' wallAvoid 0 T g ⊆
      wallAvoid (-S) S g := by
    rw [wallAvoid_eq_jAvoid_inter hS0 hTS g]
    exact inter_subset_inter_left _ inter_subset_left
  have hmid : Measurable (dau24SplitMid (s := -S) (t := S) (a := 0) (b := (T : ℝ)) hS0 hTS) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _
  have hlhs : G (E ∩ (dau24SplitMid (a := 0) (b := (T : ℝ)) hS0 hTS) ⁻¹' wallAvoid 0 T g) =
      ∫⁻ X, F (dau24SplitOuter hS0 hT hTS X, dau24SplitMid hS0 hTS X) ∂G := by
    rw [← lintegral_indicator_one (hE.inter (hmid hM))]
    refine lintegral_congr fun X => ?_
    have h1 : E.indicator (1 : C(Icc (-S) S, ℝ) → ℝ≥0∞) (dau24SplitOuter hS0 hT hTS X) =
        E.indicator 1 X := by
      by_cases h : X ∈ E
      · rw [indicator_of_mem h, indicator_of_mem ((hEO X).2 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (hEO X).1 h)]
    simp only [F]
    rw [h1, inter_indicator_one]
    rfl
  -- The middle bridge from endpoints `≥ H` avoids with probability `≥ p`.
  have hmidp : ∀ X ∈ E, p ≤ (brownianBridgeLaw hT (X pA) (X pB)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc 0 (T : ℝ), ℝ)) (wallAvoid 0 T g) := by
    intro X hX
    rw [← hp (X pA) (X pB)]
    exact measure_mono (tube_subset_wallAvoid hT hX.2.1 hX.2.2 g hg)
  calc p * G E = ∫⁻ X, E.indicator (fun _ => p) X ∂G := by
        rw [lintegral_indicator_const hE, mul_comm]
    _ ≤ ∫⁻ X, ∫⁻ Z, F (dau24SplitOuter hS0 hT hTS X, Z) ∂(brownianBridgeLaw hT
          (X pA) (X pB) (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc 0 (T : ℝ), ℝ))
          ∂G := by
        refine lintegral_mono fun X => ?_
        by_cases hX : X ∈ E
        · rw [indicator_of_mem hX]
          simp only [F, indicator_of_mem ((hEO X).2 hX), Pi.one_apply, one_mul]
          rw [lintegral_indicator_one hM]
          exact hmidp X hX
        · rw [indicator_of_notMem hX]
          exact bot_le
    _ = G (E ∩ (dau24SplitMid (a := 0) (b := (T : ℝ)) hS0 hTS) ⁻¹' wallAvoid 0 T g) := by
        rw [hlhs, hsplit]
    _ ≤ G (wallAvoid (-S) S g) := measure_mono hsub

/-- The lift height `h = max (H - g(0)) (H - g(T))` of Dau24 Lemma 3.2. -/
@[expose] noncomputable def liftHeight (T : ℝ) (g : C(ℝ, ℝ)) (H : ℝ) : ℝ :=
  max (H - g 0) (H - g T)

/-- The outer excursion `Y(X) = (X(0) - x)⁺ + (X(T) - y)⁺`. -/
@[expose] noncomputable def outerExcess (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (x y : ℝ)
    (X : C(Icc (-S) S, ℝ)) : ℝ :=
  max (X (ptZero hS0 hTS) - x) 0 + max (X (ptT hS0 hTS) - y) 0

theorem measurable_outerExcess (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (x y : ℝ) :
    Measurable (outerExcess hS0 hTS x y) :=
  (((ContinuousMap.measurable_eval _).sub_const _).max measurable_const).add
    (((ContinuousMap.measurable_eval _).sub_const _).max measurable_const)

theorem outerExcess_nonneg (hS0 : -S ≤ 0) (hTS : (T : ℝ) ≤ S) (x y : ℝ)
    (X : C(Icc (-S) S, ℝ)) : 0 ≤ outerExcess hS0 hTS x y X :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- **DAU-L32′ (one line).** With `θ = h / (2 (S - T))`, `κ = (1/S + 1/(S - T)) / 4` and the tube
probability `p` of the bridge on `[0, T]`:
`G(NI_J)⁵ ≤ (32 e^{4κh²} / p⁴) G(NI)⁴ ∫_{NI_J} e^{4θY} dG`. -/
theorem bridge_avoid_ratio_bound (hS : -S < S) (hS0 : -S < 0) (hT : (0 : ℝ) < T)
    (hTS : (T : ℝ) < S) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp : ∀ x' y' : ℝ, (brownianBridgeLaw hT x' y' (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Icc 0 (T : ℝ), ℝ)) {Z | ‖Z - brownianBridgePath hT x' y' 0‖ < 1} = p)
    (x y : ℝ) (g : C(ℝ, ℝ)) (H : ℝ) (hg : ∀ u ∈ Icc 0 (T : ℝ), g u ≤ H - 1)
    (hpos : 0 < (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (wallAvoid (-S) S g)) :
    (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (-S) S, ℝ)) (jAvoid S T g) ^ 5 ≤
      ENNReal.ofReal (32 * Real.exp (4 * ((1 / S + 1 / (S - T)) / 4) *
          liftHeight T g H ^ 2) / p.toReal ^ 4) *
        (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
          Measure C(Icc (-S) S, ℝ)) (wallAvoid (-S) S g) ^ 4 *
        ∫⁻ X in jAvoid S T g, ENNReal.ofReal (Real.exp (4 * (liftHeight T g H / (2 * (S - T))) *
          outerExcess hS0.le hTS.le x y X))
          ∂(brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
            Measure C(Icc (-S) S, ℝ)) := by
  set G := (brownianBridgeLaw hS x y (scaledPathLaw 2 standardWienerPathLaw) :
    Measure C(Icc (-S) S, ℝ))
  set h := liftHeight T g H
  set θ := h / (2 * (S - T))
  set κ := (1 / S + 1 / (S - T)) / 4
  set Y := outerExcess hS0.le hTS.le x y
  set f : C(Icc (-S) S, ℝ) → ℝ≥0∞ := fun X => ENNReal.ofReal (Real.exp (4 * θ * Y X))
  set A := G (wallAvoid (-S) S g)
  set B := G (jAvoid S T g)
  set N := ∫⁻ X in jAvoid S T g, f X ∂G
  have hJ := measurableSet_jAvoid (S := S) (T := T) g
  have hST : 0 < S - T := sub_pos.2 hTS
  have hSpos : 0 < S := by linarith
  have hg0 := hg 0 ⟨le_rfl, hT.le⟩
  have hh : 1 ≤ h := le_max_of_le_left (by linarith)
  have hθ : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hYm := measurable_outerExcess hS0.le hTS.le x y
  have hf : Measurable f :=
    (Real.measurable_exp.comp (measurable_const.mul hYm)).ennreal_ofReal
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  have hAB : A ≤ B := measure_mono fun X hX u _ => hX u
  have hA_top : A ≠ ⊤ := measure_ne_top _ _
  have hB_top : B ≠ ⊤ := measure_ne_top _ _
  have hBpos : 0 < B := hpos.trans_le hAB
  have hcpos : 0 < 32 * Real.exp (4 * κ * h ^ 2) / p.toReal ^ 4 := by positivity
  -- The trivial case `N = ∞`.
  by_cases hN : N = ⊤
  · rw [hN, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hcpos).ne'
      (pow_ne_zero _ hpos.ne'))]
    exact le_top
  -- Real parameters.
  set a := A.toReal
  set b := B.toReal
  set n := N.toReal
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' hA_top
  have hb : 0 < b := ENNReal.toReal_pos hBpos.ne' hB_top
  have hBN : B ≤ N := by
    calc B = ∫⁻ X in jAvoid S T g, 1 ∂G := by rw [setLIntegral_const, one_mul]
      _ ≤ N := lintegral_mono fun X => by
          rw [ENNReal.one_le_ofReal]
          exact Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hθ)
            (outerExcess_nonneg hS0.le hTS.le x y X))
  have hbn : b ≤ n := ENNReal.toReal_mono hN hBN
  have hn : 0 < n := hb.trans_le hbn
  set lam := Real.log (2 * n / b) / 4
  have hlam : Real.exp (4 * lam) = 2 * n / b := by
    rw [show 4 * lam = Real.log (2 * n / b) by ring, Real.exp_log (by positivity)]
  -- Markov: the good set `{θ Y ≤ λ}` keeps half of `NI_J`.
  let S' : Set C(Icc (-S) S, ℝ) := {X | θ * Y X ≤ lam}
  have hS' : MeasurableSet S' := measurableSet_le (measurable_const.mul hYm) measurable_const
  have hbad : G (jAvoid S T g ∩ S'ᶜ) ≤ ENNReal.ofReal (b / 2) := by
    have hmk := mul_meas_ge_le_lintegral₀ (μ := G.restrict (jAvoid S T g)) hf.aemeasurable
      (ENNReal.ofReal (Real.exp (4 * lam)))
    have hsub : jAvoid S T g ∩ S'ᶜ ⊆
        jAvoid S T g ∩ {X | ENNReal.ofReal (Real.exp (4 * lam)) ≤ f X} := by
      rintro X ⟨hX1, hX2⟩
      refine ⟨hX1, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)⟩
      have : lam < θ * Y X := lt_of_not_ge hX2
      linarith
    rw [Measure.restrict_apply' hJ, inter_comm] at hmk
    have h2 : ENNReal.ofReal (Real.exp (4 * lam)) * G (jAvoid S T g ∩ S'ᶜ) ≤ N :=
      (mul_le_mul_right (measure_mono hsub) _).trans hmk
    rw [hlam] at h2
    have h3 := ENNReal.toReal_mono hN h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    rw [← ENNReal.ofReal_toReal (measure_ne_top G (jAvoid S T g ∩ S'ᶜ))]
    apply ENNReal.ofReal_le_ofReal
    have h4 : (2 * n / b) * (G (jAvoid S T g ∩ S'ᶜ)).toReal ≤ n := h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h4
    nlinarith
  have hgood : ENNReal.ofReal (b / 2) ≤ G (S' ∩ jAvoid S T g) := by
    have hsplit := measure_inter_add_sdiff (μ := G) (jAvoid S T g) hS'
    rw [sdiff_eq] at hsplit
    have h1 : (G (jAvoid S T g ∩ S')).toReal + (G (jAvoid S T g ∩ S'ᶜ)).toReal = b := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsplit]
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    rw [inter_comm, ← ENNReal.ofReal_toReal (measure_ne_top G (jAvoid S T g ∩ S'))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Cameron–Martin shift by the tent of height `h` (DAU-L33).
  set m := Real.exp (-lam - κ * h ^ 2)
  have hshift := dau24_bridge_tent_shift_lower 2 (by norm_num) hS hS0 hT.le hTS h x y
    (E := jAvoid S T g) (S := S' ∩ jAvoid S T g) hJ (hS'.inter hJ)
    (fun X hX => dau24_avoid_add_tent (c := h) hS0 hTS (by linarith) g
      {r | r ≤ 0 ∨ (T : ℝ) ≤ r} X hX) m (by
        rintro X ⟨⟨hX1, -⟩, -⟩
        unfold dau24TentDensity
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have hY0 := le_max_left (X (ptZero hS0.le hTS.le) - x) 0
        have hYT := le_max_left (X (ptT hS0.le hTS.le) - y) 0
        have hYdef : Y X = max (X (ptZero hS0.le hTS.le) - x) 0 +
            max (X (ptT hS0.le hTS.le) - y) 0 := rfl
        have hX1' : θ * Y X ≤ lam := hX1
        have hinv : 1 / S ≤ 1 / (S - T) := one_div_le_one_div_of_le hST (by linarith)
        have hm0 : 0 ≤ max (X (ptZero hS0.le hTS.le) - x) 0 := le_max_right _ _
        have key : -h * (X (ptZero hS0.le hTS.le) - x) / (0 - -S) +
            -h * (X (ptT hS0.le hTS.le) - y) / (S - T) ≥ -(2 * θ * Y X) := by
          rw [show (0 : ℝ) - -S = S by ring, hYdef]
          have e1 : -h * (X (ptZero hS0.le hTS.le) - x) / S ≥
              -(h * max (X (ptZero hS0.le hTS.le) - x) 0 / (S - T)) := by
            rw [neg_mul, neg_div, ge_iff_le, neg_le_neg_iff]
            calc h * (X (ptZero hS0.le hTS.le) - x) / S
                ≤ h * max (X (ptZero hS0.le hTS.le) - x) 0 / S :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY0 (by linarith))
                    hSpos.le
              _ ≤ h * max (X (ptZero hS0.le hTS.le) - x) 0 / (S - T) := by
                  rw [div_eq_mul_one_div, div_eq_mul_one_div (h * _)]
                  exact mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith) hm0)
          have e2 : -h * (X (ptT hS0.le hTS.le) - y) / (S - T) ≥
              -(h * max (X (ptT hS0.le hTS.le) - y) 0 / (S - T)) := by
            rw [neg_mul, neg_div, ge_iff_le, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYT (by linarith))
              hST.le
          have e3 : 2 * θ * (max (X (ptZero hS0.le hTS.le) - x) 0 +
              max (X (ptT hS0.le hTS.le) - y) 0) =
              h * max (X (ptZero hS0.le hTS.le) - x) 0 / (S - T) +
                h * max (X (ptT hS0.le hTS.le) - y) 0 / (S - T) := by
            simp only [θ]; field_simp
          linarith
        have hκ : ((-h) ^ 2 / (0 - -S) + (-h) ^ 2 / (S - T)) / (2 * ((2 : ℝ≥0) : ℝ)) =
            κ * h ^ 2 := by
          have hS1 : S ≠ 0 := hSpos.ne'
          have hS2 : S - (T : ℝ) ≠ 0 := hST.ne'
          simp only [κ, NNReal.coe_ofNat]
          rw [show (0 : ℝ) - -S = S by ring]
          field_simp
          ring
        change -lam - κ * h ^ 2 ≤ (-h * (X ⟨0, _⟩ - x) / (0 - -S) +
          -h * (X ⟨(T : ℝ), _⟩ - y) / (S - T)) / ((2 : ℝ≥0) : ℝ) -
          ((-h) ^ 2 / (0 - -S) + (-h) ^ 2 / (S - T)) / (2 * ((2 : ℝ≥0) : ℝ))
        rw [hκ]
        have key' := key
        simp only [ptZero, ptT] at key'
        rw [NNReal.coe_ofNat]
        linarith)
  -- Shifted paths of `NI_J` lie in the target of Lemma 3.1 core.
  have htarget : jAvoid S T g ∩ {X | X - dau24Tent (-S) S 0 T h ∈ S' ∩ jAvoid S T g} ⊆
      jAvoid S T g ∩ {X | H ≤ X (ptZero hS0.le hTS.le) ∧ H ≤ X (ptT hS0.le hTS.le)} := by
    rintro X ⟨hX, -, hXJ⟩
    refine ⟨hX, ?_, ?_⟩
    · have h1 := hXJ (ptZero hS0.le hTS.le) (Or.inl le_rfl)
      have h2 := dau24Tent_of_mem (c := h) hS0 hTS (ptZero hS0.le hTS.le) ⟨le_rfl, hT.le⟩
      rw [ContinuousMap.sub_apply, h2] at h1
      have : H - g 0 ≤ h := le_max_left _ _
      change g 0 < _ at h1
      linarith
    · have h1 := hXJ (ptT hS0.le hTS.le) (Or.inr le_rfl)
      have h2 := dau24Tent_of_mem (c := h) hS0 hTS (ptT hS0.le hTS.le) ⟨hT.le, le_rfl⟩
      rw [ContinuousMap.sub_apply, h2] at h1
      have : H - g T ≤ h := le_max_right _ _
      change g T < _ at h1
      linarith
  have hA1 := bridge_avoid_ge_tube hS hS0.le hT hTS.le hp x y g H hg
  rw [inter_assoc, inter_self] at hshift
  -- Collect: `p m (b/2) ≤ a`.
  have hchain : ENNReal.ofReal (p.toReal * m * (b / 2)) ≤ A := by
    calc ENNReal.ofReal (p.toReal * m * (b / 2))
        = p * (ENNReal.ofReal m * ENNReal.ofReal (b / 2)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hpr.le,
            ENNReal.ofReal_toReal hp_top, mul_assoc]
      _ ≤ p * (ENNReal.ofReal m * G (S' ∩ jAvoid S T g)) :=
          mul_le_mul_right (mul_le_mul_right hgood _) _
      _ ≤ p * G (jAvoid S T g ∩ {X | H ≤ X (ptZero hS0.le hTS.le) ∧
            H ≤ X (ptT hS0.le hTS.le)}) :=
          mul_le_mul_right (hshift.trans (measure_mono htarget)) _
      _ ≤ A := hA1
  have hchainR : p.toReal * m * (b / 2) ≤ a := by
    have := ENNReal.toReal_mono hA_top hchain
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- Real algebra: `b⁵ ≤ 32 e^{4κh²} a⁴ n / p⁴`.
  have hm4 : m ^ 4 * (2 * n / b) * Real.exp (4 * κ * h ^ 2) = 1 := by
    rw [← hlam, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    simp only [Nat.cast_ofNat]
    rw [← Real.exp_zero]; congr 1; ring
  have hmpos : 0 < m := Real.exp_pos _
  have hb4 : (p.toReal * m) ^ 4 * b ^ 4 ≤ 16 * a ^ 4 := by
    have h1 : 0 ≤ p.toReal * m * b := by positivity
    have h2 : p.toReal * m * b ≤ 2 * a := by linarith
    calc (p.toReal * m) ^ 4 * b ^ 4 = (p.toReal * m * b) ^ 4 := by ring
      _ ≤ (2 * a) ^ 4 := pow_le_pow_left₀ h1 h2 4
      _ = 16 * a ^ 4 := by ring
  have hreal : b ^ 5 ≤ 32 * Real.exp (4 * κ * h ^ 2) / p.toReal ^ 4 * a ^ 4 * n := by
    have hq : m ^ 4 * (2 * n) * Real.exp (4 * κ * h ^ 2) = b := by
      have h1 : m ^ 4 * (2 * n / b) * Real.exp (4 * κ * h ^ 2) * b =
          m ^ 4 * (2 * n) * Real.exp (4 * κ * h ^ 2) := by
        rw [← div_mul_cancel₀ (2 * n) hb.ne']; field_simp
      rw [← h1, hm4, one_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc b ^ 5 * p.toReal ^ 4 = p.toReal ^ 4 * b ^ 4 * b := by ring
      _ = p.toReal ^ 4 * b ^ 4 * (m ^ 4 * (2 * n) * Real.exp (4 * κ * h ^ 2)) := by rw [hq]
      _ = (p.toReal * m) ^ 4 * b ^ 4 * (2 * n * Real.exp (4 * κ * h ^ 2)) := by ring
      _ ≤ 16 * a ^ 4 * (2 * n * Real.exp (4 * κ * h ^ 2)) :=
        mul_le_mul_of_nonneg_right hb4 (by positivity)
      _ = _ := by ring
  -- Back to `ℝ≥0∞`.
  have hB5 : B ^ 5 = ENNReal.ofReal (b ^ 5) := by
    rw [ENNReal.ofReal_pow hb.le, ENNReal.ofReal_toReal hB_top]
  rw [hB5, mul_assoc, show A ^ 4 * N = ENNReal.ofReal (a ^ 4 * n) by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ha.le,
        ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_toReal hN],
    ← ENNReal.ofReal_mul hcpos.le]
  exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact hreal)

end KPZIdentification.Dau24.Mixture

end
