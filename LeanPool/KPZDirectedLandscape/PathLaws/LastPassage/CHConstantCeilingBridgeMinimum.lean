/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

/-! # CH constant ceiling bridge minimum -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.DL PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- In the Lean derivation of the reference bridge calculation in
Corwin–Hammond, Lemma 5.2 (author p. 29), the survival denominator comparison
gives positivity and bounds the Gaussian numerator divided by that denominator
by the prefactor `e²`. -/
theorem ch_constant_ceiling_denominator_bound
    (A d u : ℝ) (hA : 0 < A) (hd : Real.sqrt A ≤ d) :
    0 < 1 - Real.exp (-(d ^ 2) / A) ∧
      Real.exp (-(u ^ 2) / A) / (1 - Real.exp (-(d ^ 2) / A)) ≤
        Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  have hd0 : 0 ≤ d := (Real.sqrt_nonneg A).trans hd
  have hsq' : Real.sqrt A ^ 2 ≤ d ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg hd0 (Real.sqrt_nonneg A))]
  have hsq : A ≤ d ^ 2 := by
    calc
      A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA.le).symm
      _ ≤ d ^ 2 := hsq'
  have hratio : (1 : ℝ) ≤ d ^ 2 / A := (le_div_iff₀ hA).2 (by simpa using hsq)
  have hneg : -(d ^ 2) / A ≤ (-1 : ℝ) := by
    calc
      -(d ^ 2) / A = -(d ^ 2 / A) := by ring
      _ ≤ -1 := neg_le_neg hratio
  have hdexp : Real.exp (-(d ^ 2) / A) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr hneg
  have he' := Real.add_one_le_exp (1 : ℝ)
  have he : (2 : ℝ) ≤ Real.exp 1 := by norm_num at he' ⊢; linarith
  have h1_ehalf : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos (1 : ℝ))).2
    nlinarith
  have h2_ehalf : Real.exp (-2 : ℝ) ≤ (1 / 2 : ℝ) := by
    calc
      Real.exp (-2 : ℝ) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 := h1_ehalf
  have hdexp_half : Real.exp (-(d ^ 2) / A) ≤ (1 / 2 : ℝ) := hdexp.trans h1_ehalf
  have hden_half : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(d ^ 2) / A) := by linarith
  have hden_pos : 0 < 1 - Real.exp (-(d ^ 2) / A) := by linarith
  have hden_ge : Real.exp (-2 : ℝ) ≤ 1 - Real.exp (-(d ^ 2) / A) := h2_ehalf.trans hden_half
  have htail : 0 ≤ Real.exp (-(u ^ 2) / A) := (Real.exp_pos _).le
  have hfactor : 0 ≤ Real.exp 2 * Real.exp (-(u ^ 2) / A) := mul_nonneg (Real.exp_pos _).le htail
  have hmul :
      Real.exp 2 * Real.exp (-(u ^ 2) / A) * Real.exp (-2 : ℝ) ≤
        Real.exp 2 * Real.exp (-(u ^ 2) / A) * (1 - Real.exp (-(d ^ 2) / A)) :=
    mul_le_mul_of_nonneg_left hden_ge hfactor
  have hprod : Real.exp 2 * Real.exp (-2 : ℝ) = 1 := by
    calc
      Real.exp 2 * Real.exp (-2 : ℝ) = Real.exp (2 + (-2 : ℝ)) := (Real.exp_add 2 (-2 : ℝ)).symm
      _ = 1 := by norm_num
  refine ⟨hden_pos, (div_le_iff₀ hden_pos).2 ?_⟩
  calc
    Real.exp (-(u ^ 2) / A) = Real.exp (-(u ^ 2) / A) * (Real.exp 2 * Real.exp (-2 : ℝ)) := by
      rw [hprod, mul_one]
    _ = Real.exp 2 * Real.exp (-(u ^ 2) / A) * Real.exp (-2 : ℝ) := by ring
    _ ≤ Real.exp 2 * Real.exp (-(u ^ 2) / A) * (1 - Real.exp (-(d ^ 2) / A)) := hmul

-- Translate a compact interval and the path height.
private theorem ceilingShift_map {a d c f : ℝ} (had : a < d) (hcf : c < f)
    (e b : ℝ) (ha : e + a = c) (hb : e + d = f) :
    (brownianBridgeLaw hcf 0 0 standardWienerPathLaw : Measure C(Icc c f, ℝ)).map
      (fun (p : C(Icc c f, ℝ)) => (⟨fun t : Icc a d => p ⟨e + t.val, by constructor <;> linarith
        [t.property.1, t.property.2]⟩ - b, by fun_prop⟩ : C(Icc a d, ℝ))) =
      brownianBridgeLaw had (-b) (-b) standardWienerPathLaw := by
  -- Align the interval endpoints with the unit affine rescaling.
  have ha' : e + (1 : ℝ≥0) * a = c := by simpa only [NNReal.coe_one, one_mul] using ha
  have hb' : e + (1 : ℝ≥0) * d = f := by simpa only [NNReal.coe_one, one_mul] using hb
  cases ha'
  cases hb'
  -- The affine map transfers the centered law to the equal-endpoint law.
  have hm := map_affineBridgeRescale_brownianBridgeLaw had 1 one_pos e (-b) 0 0 0
    standardWienerPathLaw standardWienerPathLaw
    standardWienerPathLaw_isBrownian standardWienerPathLaw_isBrownian
  have hf : affineBridgeRescale (a := a) (b := d) 1 e (-b) 0 =
      (fun p => ⟨fun t : Icc a d => p ⟨e + t.val, by constructor <;> linarith [t.property.1,
                                                       t.property.2]⟩ - b,
        by fun_prop⟩) := by
    funext p
    ext t
    simp only [affineBridgeRescale, ContinuousMap.coe_mk, NNReal.coe_one, Real.sqrt_one,
      inv_one, one_mul, zero_mul, add_zero, sub_eq_add_neg]
    congr 1
    apply congrArg p
    apply Subtype.ext
    change e + (1 : ℝ≥0) * t.val = e + t.val
    rw [NNReal.coe_one, one_mul]
  rw [hf] at hm
  simpa only [NNReal.coe_one, Real.sqrt_one, inv_one, one_mul, zero_mul, add_zero, zero_add] using
    hm

/-- The constant-ceiling bridge calculation of Corwin–Hammond, Lemma 5.2
(author p. 29), derived here using the survival denominator comparison and its
`e²` prefactor. The free centered maximum law is Corwin–Hammond Lemma 2.11.
For a variance-one bridge of duration `2A`, a strict displacement `u` has
exponent `-u²/A`. -/
theorem ch_constant_ceiling_bridge_minimum_tail
    (A x b u : ℝ) (hA : 0 < A) (hgap : Real.sqrt A ≤ b - x)
    (hu : 0 < u) :
    let h : -A < A := by linarith
    let μ : Measure C(Icc (-A) A, ℝ) :=
      brownianBridgeLaw h (-b) (-b) standardWienerPathLaw
    let E := {p : C(Icc (-A) A, ℝ) | ∀ t, p t < -x}
    0 < μ E ∧
      (cond μ E).real {p | ∃ t, p t < -b - u} ≤
        Real.exp 2 * Real.exp (-(u ^ 2) / A) := by
  let h : -A < A := by linarith
  let T : ℝ≥0 := ⟨2 * A, by positivity⟩
  let hT : (0 : ℝ) < T := by change 0 < 2 * A; linarith
  let μ : Measure C(Icc (-A) A, ℝ) := brownianBridgeLaw h (-b) (-b) standardWienerPathLaw
  let ν : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let F : C(Icc (0 : ℝ) (T : ℝ), ℝ) → C(Icc (-A) A, ℝ) :=
    fun p => ⟨fun t => p ⟨A + t.val, by change 0 ≤ A + t.val ∧ A + t.val ≤ 2*A; constructor <;>
                                          linarith
      [t.property.1, t.property.2]⟩ - b, by fun_prop⟩
  let E : Set C(Icc (-A) A, ℝ) := {p | ∀ t, p t < -x}
  let C : Set C(Icc (-A) A, ℝ) := {p | ∃ t, p t < -b - u}
  let S : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∀ t, p t < b - x}
  let D : Set C(Icc (0 : ℝ) (T : ℝ), ℝ) := {p | ∃ t, p t < -u}
  -- Both strict events are measurable on continuous paths.
  have hmE : MeasurableSet E := by
    apply IsOpen.measurableSet
    simpa [E, Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Icc (-A) A)
        (show IsOpen (Set.Iio (-x)) from isOpen_Iio))
  have hmC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simp only [C, Set.ofPred_exists]
    exact isOpen_iUnion fun t => isOpen_lt (continuous_eval_const t) continuous_const
  have hmF : Measurable F := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval _).sub measurable_const
  -- The inverse time shift sends every point of [0, 2A] back to [-A, A].
  have hpreE : F ⁻¹' E = S := by
    ext p
    simp only [Set.mem_preimage, E, S, Set.mem_ofPred_eq, F, ContinuousMap.coe_mk]
    constructor
    · intro hp t
      let s : Icc (-A) A := ⟨t.val - A, by have ht : t.val ≤ 2 * A := t.property.2; constructor <;>
                                             linarith
        [t.property.1]⟩
      have ht : (⟨A + s.val, by change 0 ≤ A + s.val ∧ A + s.val ≤ 2*A; constructor <;>
                                  linarith [s.property.1,
        s.property.2]⟩ : Icc (0 : ℝ) (T : ℝ)) = t := by ext; dsimp [s]; ring
      have hh := hp s
      rw [ht] at hh
      linarith
    · intro hp t
      have hh := hp ⟨A + t.val, by change 0 ≤ A + t.val ∧ A + t.val ≤ 2*A; constructor <;> linarith
        [t.property.1, t.property.2]⟩
      linarith
  have hpreC : F ⁻¹' C = D := by
    ext p
    simp only [Set.mem_preimage, C, D, Set.mem_ofPred_eq, F, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨A + t.val, by change 0 ≤ A + t.val ∧ A + t.val ≤ 2*A; constructor <;>
                              linarith [t.property.1,
        t.property.2]⟩, by linarith⟩
    · rintro ⟨t, ht⟩
      let s : Icc (-A) A := ⟨t.val - A, by have ht : t.val ≤ 2 * A := t.property.2; constructor <;>
                                             linarith
        [t.property.1]⟩
      have he : (⟨A + s.val, by change 0 ≤ A + s.val ∧ A + s.val ≤ 2*A; constructor <;>
                                  linarith [s.property.1,
        s.property.2]⟩ : Icc (0 : ℝ) (T : ℝ)) = t := by ext; dsimp [s]; ring
      refine ⟨s, ?_⟩
      rw [he]
      linarith
  -- Transfer the two event probabilities under the free bridge law.
  have hmap : ν.map F = μ := ceilingShift_map h hT A b (by ring) (by change A + A = 2*A; ring)
  have hμE : μ E = ν S := by rw [← hmap, Measure.map_apply hmF hmE, hpreE]
  have hμC : μ C = ν D := by rw [← hmap, Measure.map_apply hmF hmC, hpreC]
  -- Centered negation identifies the ceiling and minimum events with the accepted formulas.
  have hgap0 : 0 < b - x := lt_of_lt_of_le (Real.sqrt_pos.2 hA) hgap
  have hmS : MeasurableSet S := hmF hmE |>.congr (by rw [hpreE])
  have hmD : MeasurableSet D := hmF hmC |>.congr (by rw [hpreC])
  have hneg : ν.map (fun p => -p) = ν := ch_centered_bridge_negation T hT
  have hsurv : ν S = ENNReal.ofReal (1 - Real.exp (-(b-x)^2 / A)) := by
    rw [← hneg, Measure.map_apply (by fun_prop) hmS]
    have hs : (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => -p) ⁻¹' S = {p | ∀ t, -(b-x) < p t} := by
      ext p; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, neg_apply];
        constructor <;> intro hp t <;> specialize hp t <;> linarith
    rw [hs, ch_centered_bridge_strict_survival T hT (b-x) hgap0]
    apply congrArg ENNReal.ofReal
    congr 2
    change -2 * _ / (2 * A) = _
    ring
  have hcross : ν D = ENNReal.ofReal (Real.exp (-(u^2) / A)) := by
    rw [← hneg, Measure.map_apply (by fun_prop) hmD]
    have hs : (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => -p) ⁻¹' D = {p | ∃ t, u < p t} := by
      ext p; simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, neg_apply];
        constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by linarith⟩
    rw [hs, ch_centered_bridge_maximum_tail T hT u hu]
    apply congrArg ENNReal.ofReal
    congr 1
    change -2 * _ / (2 * A) = _
    ring
  -- Normalize the intersection, bounded by the free crossing probability.
  have hbound := ch_constant_ceiling_denominator_bound A (b-x) u hA hgap
  have hpos : 0 < μ E := by rw [hμE, hsurv]; exact ENNReal.ofReal_pos.mpr hbound.1
  refine ⟨hpos, ?_⟩
  change (cond μ E).real C ≤ _
  rw [measureReal_def, cond_apply hmE, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hnum : (μ (E ∩ C)).toReal ≤ Real.exp (-(u^2) / A) := by
    calc
      _ ≤ (μ C).toReal := ENNReal.toReal_mono (measure_ne_top μ C) (measure_mono inter_subset_right)
      _ = _ := by rw [hμC, hcross, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hden : (μ E).toReal = 1 - Real.exp (-(b-x)^2 / A) := by
    rw [hμE, hsurv, ENNReal.toReal_ofReal hbound.1.le]
  rw [hden]
  calc
    (1 - Real.exp (-(b-x)^2 / A))⁻¹ * (μ (E ∩ C)).toReal ≤
        (1 - Real.exp (-(b-x)^2 / A))⁻¹ * Real.exp (-(u^2) / A) :=
      mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hbound.1.le)
    _ = Real.exp (-(u^2) / A) / (1 - Real.exp (-(b-x)^2 / A)) := by ring
    _ ≤ _ := hbound.2
end PathLaws.DL
