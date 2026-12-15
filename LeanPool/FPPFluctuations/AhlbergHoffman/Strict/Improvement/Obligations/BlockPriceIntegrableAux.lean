/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLawAux
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrability for finite selectors and block prices -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockPriceIntegrableAux

theorem integrable_of_abs_mean {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Z : Ω → ℝ} (hm : Measurable Z) {C : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal |Z x| ∂Q ≤ ENNReal.ofReal C) : Integrable Z Q := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt h ENNReal.ofReal_lt_top

/-- The junk values of `toReal` at infinity do not obstruct negative-part integrability. -/
theorem integrable_negPart {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → EReal} (hm : Measurable X) {C : ℝ}
    (h : ∫⁻ x, (-(X x)).toENNReal ∂Q ≤ ENNReal.ofReal C) :
    Integrable (fun x => max (-(X x).toReal) 0) Q := by
  have hm' : Measurable (fun x => (-(X x)).toENNReal) :=
    measurable_ereal_toENNReal.comp (measurable_neg.comp hm)
  have hi := integrable_toReal_of_lintegral_ne_top hm'.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  convert hi using 1
  funext x
  by_cases hx : X x = ⊥
  · simp [hx]
  · rw [EReal.toENNReal_of_ne_top (by simpa using hx), ENNReal.toReal_ofReal',
      EReal.toReal_neg_eq]

/-- A minimum needs only an integrable upper bound and an integrable negative bound. -/
theorem integrable_min_of_error {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {A U S : Ω → ℝ} (hA : Integrable A Q) (hAm : Measurable A) (hUm : Measurable U)
    (hE : Integrable (fun x => U x - S x) Q)
    (hN : Integrable (fun x => max (-S x) 0) Q) :
    Integrable (fun x => min (A x) (U x)) Q := by
  refine ((hA.abs.add hE.abs).add hN).mono' (hAm.min hUm).aestronglyMeasurable ?_
  filter_upwards [] with x
  change |min (A x) (U x)| ≤ |A x| + |U x - S x| + max (-S x) 0
  have h1 := le_abs_self (A x)
  have h2 := neg_abs_le (A x)
  have h3 := neg_abs_le (U x - S x)
  have h4 := le_max_left (-S x) 0
  apply abs_le.mpr
  constructor
  · apply le_min <;> linarith [abs_nonneg (A x), abs_nonneg (U x - S x), le_max_right (-S x) 0]
  · exact (min_le_left _ _).trans (by linarith [abs_nonneg (U x - S x), le_max_right (-S x) 0])

/-- Finite sums have integrable negative parts when their summands do. -/
theorem integrable_sum_negPart {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (I : Finset ι) (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun x => max (-X i x) 0) Q) :
    Integrable (fun x => max (-(∑ i ∈ I, X i x)) 0) Q := by
  have hb := integrable_finsetSum I (fun i _ => hi i)
  refine hb.mono' (((Finset.measurable_sum I (fun i _ => hm i)).neg).max
    measurable_const).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_left _ _
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _

/-- A measurable finite selector preserves integrability. -/
theorem finite_select {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {Q : Measure Ω} (c : Ω → ι) (hc : Measurable c)
    (V : ι → Ω → ℝ) (hm : ∀ i, Measurable (V i)) (hi : ∀ i, Integrable (V i) Q) :
    Measurable (fun x => V (c x) x) ∧ Integrable (fun x => V (c x) x) Q := by
  classical
  let := Fintype.ofFinite ι
  have heq : (fun x => V (c x) x) =
      fun x => ∑ i : ι, ({x | c x = i} : Set Ω).indicator (V i) x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (c x)]
    · simp
    · intro i _ hi'
      simp [Ne.symm hi']
    · simp
  rw [heq]
  exact ⟨Finset.measurable_sum _ (fun i _ => (hm i).indicator (hc (measurableSet_singleton i))),
    integrable_finsetSum _ (fun i _ => (hi i).indicator (hc (measurableSet_singleton i)))⟩

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The cut pair depends measurably on finitely many crossing costs. -/
theorem measurable_selectedPair (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    (∀ j, Measurable (crossingCost π L φ j)) → Measurable (selectedPair π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  intro hm
  have hend : ∀ h, Measurable (endSum π L φ h) := fun h =>
    Finset.measurable_sum _ (fun i _ => (hm i).max measurable_const)
  have hbit : ∀ k, Measurable (selectedBit π L φ k) := fun k =>
    Measurable.ite (measurableSet_le (hend _) (hend _)) measurable_const measurable_const
  have hv : Measurable (fun x => 2 * selectedBit π L φ m x + selectedBit π L φ (m + 1) x) :=
    (measurable_const.mul (hbit m)).add (hbit (m + 1))
  have hf : Measurable (fun z : ℕ => (⟨z % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) :=
    measurable_of_countable _
  convert hf.comp hv using 1
  funext x
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (selectedPair π L φ m x).isLt).symm

/-- Reduction of the block price to four deterministic candidates. -/
theorem block_integrable {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (π :
  RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    (∀ j, Measurable (crossingCost π L φ j)) →
    (∀ c : Fin 4, Integrable (fun x => min
      (∑ i ∈ Finset.Ico (pairEnds L m c).1 (pairEnds L m c).2, crossingCost π L φ i x)
      (offerCost π L φ m c x)) (worldLaw P π.U BlockLabel)) →
    Measurable (blockPrice π L φ m) ∧ Integrable (blockPrice π L φ m) (worldLaw P π.U BlockLabel)
      := by
  let _ := worldMeasurableSpace π.U BlockLabel
  intro hm hi
  have heq : blockPrice π L φ m = fun x => min
      (∑ i ∈ Finset.Ico (pairEnds L m (selectedPair π L φ m x)).1
        (pairEnds L m (selectedPair π L φ m x)).2, crossingCost π L φ i x)
      (offerCost π L φ m (selectedPair π L φ m x) x) := by
    funext x
    rw [pairEnds_selectedPair]
    rfl
  rw [heq]
  exact finite_select _ (measurable_selectedPair π L φ m hm) _
    (fun c => (Finset.measurable_sum _ (fun i _ => hm i)).min
      (OfferIndependenceAux.measurable_offerCost (P := P) hPF π L φ m c)) hi

/-- The decomposition controls the lower side of each deterministic candidate. -/
theorem candidate_integrable {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (hβ : 0 < π.value)
    (C D : ℝ) :
    letI := worldMeasurableSpace π.U BlockLabel
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    (∀ j, Measurable (crossingCost π L φ j)) →
    (∀ j, Integrable (crossingCost π L φ j) (worldLaw P π.U BlockLabel)) →
    (∀ j k, ∫⁻ x, (-(link π φ j k x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) →
    (∫⁻ x, ENNReal.ofReal |offerCost π L φ m c x -
      (∑ j ∈ Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1),
        (link π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L (.offer m c)
          x)).toReal) / π.value|
      ∂(worldLaw P π.U BlockLabel) ≤ ENNReal.ofReal D) →
    Integrable (fun x => min
      (∑ i ∈ Finset.Ico (pairEnds L m c).1 (pairEnds L m c).2, crossingCost π L φ i x)
      (offerCost π L φ m c x)) (worldLaw P π.U BlockLabel) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  intro hZm hZi hneg hdec
  let I := Finset.Ico ((pairEnds L m c).1 + 1) ((pairEnds L m c).2 - 1)
  let X := fun j x => (link π φ j (offerRowIndex (pairEnds L m c).1 j)
    (completionWorld π L (.offer m c) x)).toReal
  have hmp := CompletionWorldLawAux.completion_law hPF π L (.offer m c)
  have hXm : ∀ j, Measurable (X j) := fun j =>
    (measurable_ereal_toReal.comp (LinkMeasurableAux.measurable_link π φ j _)).comp hmp.measurable
  have hXi : ∀ j, Integrable (fun x => max (-X j x) 0) (worldLaw P π.U BlockLabel) := by
    intro j
    exact hmp.integrable_comp_of_integrable
      (integrable_negPart (LinkMeasurableAux.measurable_link π φ j _) (hneg j _))
  have hS := (integrable_sum_negPart I X hXm hXi).div_const π.value
  have hSN : Integrable (fun x => max (-((∑ j ∈ I, X j x) / π.value)) 0)
      (worldLaw P π.U BlockLabel) := by
    simpa only [neg_div, ← max_div_div_right hβ.le, zero_div] using hS
  have hUm := OfferIndependenceAux.measurable_offerCost hPF π L φ m c
  have hSm : Measurable (fun x => (∑ j ∈ I, X j x) / π.value) :=
    (Finset.measurable_sum I (fun j _ => hXm j)).div_const _
  have hE := integrable_of_abs_mean (hUm.sub hSm) hdec
  exact integrable_min_of_error
    (integrable_finsetSum _ (fun j _ => hZi j))
    (Finset.measurable_sum _ (fun j _ => hZm j)) hUm hE hSN

end AhlbergHoffman.Strict.Improvement.BlockPriceIntegrableAux
