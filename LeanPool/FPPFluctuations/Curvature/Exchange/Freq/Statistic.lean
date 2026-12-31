/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Freq.Geometry
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import Mathlib.Probability.Independence.InfinitePi

/-! The interval variables, their marginals, and their dependence on disjoint layer bands. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The possible field cutoffs for the shell. Only the central layer has modified fields. -/
noncomputable def cxFreqChoices (d : ℕ) (s : Site) (I : ℤ × ℤ) : Finset (Option ℤ) :=
  if I = (0, 1) then insert none ((siteCell d s.2).image some) else {none}

/-- The statistic in one sample with the specified cutoff. -/
noncomputable def cxFreqStatistic (μ : PtNorm 1) (t : ℝ) (k : ℕ) (c₁ uStar ε Cε : ℝ)
    (s : Site) (I : ℤ × ℤ) (q : Option ℤ) (ω : RSample) : ℝ≥0∞ :=
  intervalZ μ t (((s.2 * respShift μ k t : ℤ) : ℝ) - t * ((s.1 : ℝ) * (k ^ 19 : ℕ)))
    (k ^ 19) (s.1 + I.1) (s.1 + I.2) c₁ uStar ε Cε
    ((⟨q.map fun z : ℤ => ((z : ℝ) : EReal), false, false⟩ : OptionKind).field
      (k ^ 19) t (respShift μ k t) s.1 (primaryField ω) (auxField ω))

/-- The pointwise bound on every admissible cutoff implies the bound on the shell statistic. -/
theorem cxFreq_shellStat_le (μ : PtNorm 1) (t : ℝ) (k : ℕ) (c₁ uStar ε Cε : ℝ)
    (o ō : Site) (I : ℤ × ℤ) (e : Bool) (z : PairSample) (b : ℝ≥0∞)
    (h : ∀ q ∈ cxFreqChoices (respShift μ k t) (pairSite o ō e) I,
      cxFreqStatistic μ t k c₁ uStar ε Cε (pairSite o ō e) I q (sampleOf e z) ≤ b) :
    shellStat μ t k c₁ uStar ε Cε o ō I e z ≤ b := by
  refine sup_le ?_ (iSup_le fun κ => iSup_le fun hκ => ?_)
  · exact h none (by unfold cxFreqChoices; split <;> simp)
  · obtain ⟨rfl, hκ⟩ := hκ
    rcases hκ with ⟨hc, _⟩ | ⟨v, hv, hc, _⟩
    · simpa only [cxFreqStatistic, Option.map_none, OptionKind.field, hc, add_zero] using
        h none (by simp [cxFreqChoices])
    · simpa only [cxFreqStatistic, Option.map_some, OptionKind.field, hc, add_zero] using
        h (some v) (by simp [cxFreqChoices, hv])

/-- Every cutoff has the original product marginal. -/
theorem cxFreq_measurePreserving_field (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (L d : ℕ) (t : ℝ) (i : ℤ) (q : Option ℤ) :
    MeasurePreserving (fun ω : RSample =>
      (⟨q.map fun z : ℤ => ((z : ℝ) : EReal), false, false⟩ : OptionKind).field L t d i
        (primaryField ω) (auxField ω)) (sampleLaw F) P := by
  cases q with
  | none => exact measurePreserving_primaryField F hP
  | some v => exact measurePreserving_modLayer_sample F L t d i ((v : ℝ) : EReal) hP

/-- A sample of the pair has sample law. -/
theorem cxFreq_measurePreserving_sample (F : Measure ℝ≥0) [IsProbabilityMeasure F] (e : Bool) :
    MeasurePreserving (sampleOf e) (pairLaw F) (sampleLaw F) := by
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  cases e with
  | false => exact measurePreserving_fst.comp (measurePreserving_sampleOf F)
  | true => exact measurePreserving_snd.comp (measurePreserving_sampleOf F)

private theorem cxFreq_transverse_layer (L d : ℕ) (f : Edge 1) :
    layerOf L (edgeShift (vtx 0 d) f) = layerOf L f := by
  suffices hh : edgeColumn (edgeShift (vtx 0 d) f) = edgeColumn f by
    simp only [layerOf, hh]
  obtain ⟨f, hf⟩ := f
  induction f using Sym2.ind with
  | mk x y =>
    change min (x.1 + 0) (y.1 + 0) = min x.1 y.1
    simp only [add_zero]

/-- Locality of the possibly modified field on a band. -/
theorem cxFreq_field_agree (L d : ℕ) (t : ℝ) (i : ℤ) (q : Option ℤ)
    {ω ω' : RSample} (a b : ℤ)
    (h : ∀ c : RCoord, a ≤ layerOf L c.2 → layerOf L c.2 < b → ω c = ω' c)
    {f : Edge 1} (ha : a ≤ layerOf L f) (hb : layerOf L f < b) :
    (⟨q.map fun z : ℤ => ((z : ℝ) : EReal), false, false⟩ : OptionKind).field L t d i
      (primaryField ω) (auxField ω) f =
    (⟨q.map fun z : ℤ => ((z : ℝ) : EReal), false, false⟩ : OptionKind).field L t d i
      (primaryField ω') (auxField ω') f := by
  cases q with
  | none => exact h (.primary, f) ha hb
  | some v =>
    have h₁ : primaryField ω f = primaryField ω' f := h (.primary, f) ha hb
    have h₂ : auxField ω f = auxField ω' f := h (.auxiliary, f) ha hb
    have h₃ : primaryField ω (edgeShift (vtx 0 d) f) =
        primaryField ω' (edgeShift (vtx 0 d) f) :=
      h (.primary, edgeShift (vtx 0 d) f) (by simpa only [cxFreq_transverse_layer] using ha)
        (by simpa only [cxFreq_transverse_layer] using hb)
    simp only [OptionKind.field, Option.map_some, modLayer, h₁, h₂, h₃]

/-- Independence of measurable variables read on disjoint sets of product coordinates. -/
theorem cxFreq_iIndepFun_of_local {ι J : Type*} (ν : ι → Measure ℝ≥0)
    [∀ e, IsProbabilityMeasure (ν e)]
    (S : J → Set ι) (hS : ∀ i j e, e ∈ S i → e ∈ S j → i = j)
    (V : J → (ι → ℝ≥0) → ℝ) (hm : ∀ j, Measurable (V j))
    (hlocal : ∀ j x y, EqOn x y (S j) → V j x = V j y) :
    iIndepFun V (Measure.infinitePi ν) := by
  classical
  let coord : (j : J) × S j → ι := fun e => e.2.val
  have hinj : Function.Injective coord := by
    rintro ⟨i, e⟩ ⟨j, f⟩ h
    have hef : e.val = f.val := h
    have hij := hS i j e.val e.property (hef.symm ▸ f.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hef)
  let restrict (x : ι → ℝ≥0) (j : J) (e : S j) := x e.val
  have hrestrict (j : J) : Measurable (fun x => restrict x j) :=
    Measurable.of_eval fun e => measurable_pi_apply e.val
  have hInd : iIndepFun (fun j x => restrict x j) (Measure.infinitePi ν) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hrestrict]
    change (Measure.infinitePi ν).map ((MeasurableEquiv.piCurry (fun (j : J) (_ : S j) => ℝ≥0)) ∘
      (fun x e => x (coord e))) = _
    have hflat : Measurable (fun (x : ι → ℝ≥0) (e : (j : J) × S j) => x (coord e)) :=
      Measurable.of_eval fun e => measurable_pi_apply (coord e)
    rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
      Measure.map_infinitePi_infinitePi_of_inj hinj,
      Measure.infinitePi_map_piCurry (fun (j : J) (e : S j) => ν e.val)]
    congr 1
    funext j
    exact (Measure.map_infinitePi_infinitePi_of_inj (P := ν)
      (f := fun e : S j => e.val) Subtype.val_injective).symm
  let extend (j : J) (x : S j → ℝ≥0) (e : ι) := if he : e ∈ S j then x ⟨e, he⟩ else 0
  have hextend (j : J) : Measurable (extend j) := by
    apply Measurable.of_eval
    intro e
    by_cases h : e ∈ S j
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (a := (⟨e, h⟩ : S j))
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))
  have heq : V = fun j => (V j ∘ extend j) ∘ (fun x => restrict x j) := by
    funext j x
    apply hlocal
    intro e he
    simp only [extend, restrict, dite_eq_left he]
  rw [heq]
  exact hInd.comp _ fun j => (hm j).comp (hextend j)

end FPPCurvature
