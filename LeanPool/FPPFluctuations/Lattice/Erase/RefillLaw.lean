/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Erase.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.ProductMeasure

/-! Splitting the independent coordinates and comparing the probabilities of refilled events. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem measurable_apertureRefill (S : Set (Edge 1)) :
    Measurable (fun q : Config 1 × Config 1 => apertureRefill S q.1 q.2) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  have hf : Measurable (fun q : Config 1 × Config 1 => q.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have hs : Measurable (fun q : Config 1 × Config 1 => q.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  by_cases he : e ∈ S
  · simpa only [apertureRefill_apply_mem _ _ _ he] using hs
  · simpa only [apertureRefill_apply_notMem _ _ _ he] using hf

/-- Independently resampling the coordinates of a fixed set preserves the iid field law. -/
theorem measurePreserving_apertureRefill (S : Set (Edge 1))
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) :
    MeasurePreserving (fun q : Config 1 × Config 1 => apertureRefill S q.1 q.2)
      (P.prod P) P := by
  classical
  refine ⟨measurable_apertureRefill S, ?_⟩
  rw [IsIIDWeights.eq_infinitePi hP]
  apply Measure.eq_infinitePi
  intro s t ht
  let sIn := s.filter (· ∈ S)
  let sOut := s.filter (· ∉ S)
  have hi {e : Edge 1} (he : e ∈ sIn) : e ∈ s := (Finset.mem_filter.mp he).1
  have ho {e : Edge 1} (he : e ∈ sOut) : e ∈ s := (Finset.mem_filter.mp he).1
  have hsplit : (fun q : Config 1 × Config 1 => apertureRefill S q.1 q.2) ⁻¹'
      ((↑s : Set (Edge 1)).pi t) =
      ((↑sOut : Set (Edge 1)).pi t) ×ˢ ((↑sIn : Set (Edge 1)).pi t) := by
    ext q
    change (∀ e ∈ s, apertureRefill S q.1 q.2 e ∈ t e) ↔
      (∀ e ∈ sOut, q.1 e ∈ t e) ∧ (∀ e ∈ sIn, q.2 e ∈ t e)
    constructor
    · intro h
      constructor
      · intro e he
        simpa only [apertureRefill_apply_notMem _ _ _ (Finset.mem_filter.mp he).2] using h e (ho he)
      · intro e he
        simpa only [apertureRefill_apply_mem _ _ _ (Finset.mem_filter.mp he).2] using h e (hi he)
    · rintro ⟨hout, hin⟩ e he
      by_cases h : e ∈ S
      · rw [apertureRefill_apply_mem _ _ _ h]
        exact hin e (Finset.mem_filter.mpr ⟨he, h⟩)
      · rw [apertureRefill_apply_notMem _ _ _ h]
        exact hout e (Finset.mem_filter.mpr ⟨he, h⟩)
  rw [Measure.map_apply (measurable_apertureRefill S)
    (MeasurableSet.pi s.countable_toSet ht), hsplit, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun e he => ht e (ho he)),
    Measure.infinitePi_pi _ (fun e he => ht e (hi he))]
  exact Finset.prod_filter_not_mul_prod_filter s (· ∈ S) (fun e => F (t e))

theorem measurePreserving_apertureRefill_prod {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Edge 1)) {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : Config 1 × (Config 1 × Ω) =>
      (apertureRefill S q.1 q.2.1, q.2.2)) (P.prod (P.prod ν)) (P.prod ν) := by
  exact ((measurePreserving_apertureRefill S hP).prod (MeasurePreserving.id ν)).comp
    (measurePreserving_prodAssoc P P ν).symm

theorem apertureRefill_measure_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Edge 1)) {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {A : Set (Config 1 × Ω)} (hA : MeasurableSet A) :
    P.prod ν A = ∫⁻ ω, (P.prod ν) {q | (apertureRefill S ω q.1, q.2) ∈ A} ∂P := by
  have hlaw := measurePreserving_apertureRefill_prod S hP ν
  calc
    P.prod ν A = (Measure.map _ (P.prod (P.prod ν))) A :=
      (congrArg (fun M => M A) hlaw.map_eq).symm
    _ = _ := by
      rw [Measure.map_apply hlaw.measurable hA, Measure.prod_apply (hlaw.measurable hA)]
      rfl

/-- A fiber bound on the exception is also an unconditional bound. -/
theorem apertureRefill_measure_le (S : Set (Edge 1))
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {A : Set (Config 1)} (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (hε : ∀ᵐ ω ∂P, P {fresh | apertureRefill S ω fresh ∈ A} ≤ ε) : P A ≤ ε := by
  have hlaw := measurePreserving_apertureRefill S hP
  calc
    P A = (Measure.map _ (P.prod P)) A := (congrArg (fun M => M A) hlaw.map_eq).symm
    _ = ∫⁻ ω, P {fresh | apertureRefill S ω fresh ∈ A} ∂P := by
      rw [Measure.map_apply hlaw.measurable hA, Measure.prod_apply (hlaw.measurable hA)]
      rfl
    _ ≤ ε := (lintegral_mono_ae hε).trans_eq (by simp)

/-- If every exterior admitting a witness in `A` sends the good fresh configurations
into `H`, a uniformly rare exception on those fibers costs at most twice its fiber bound
times the unconditional probability of `H`. -/
theorem apertureRefill_measure_inter_le {Ω : Type*} [MeasurableSpace Ω]
    (S : Set (Edge 1)) {F : Measure ℝ≥0} [IsProbabilityMeasure F] {P : Measure (Config 1)}
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {A H G : Set (Config 1)} {E : Set (Config 1 × Ω)} (hA : MeasurableSet A)
    (hH : MeasurableSet H) (hE : MeasurableSet E)
    (hhalf : (1 / 2 : ℝ≥0∞) ≤ P G)
    {ε : ℝ≥0∞} (hε : ∀ᵐ ω ∂P,
      (P.prod ν) {q | (apertureRefill S ω q.1, q.2) ∈ E} ≤ ε)
    (hgood : ∀ ω old, apertureRefill S ω old ∈ A →
      ∀ fresh ∈ G, apertureRefill S ω fresh ∈ H) :
    (P.prod ν) {q | q.1 ∈ A ∧ q ∈ E} ≤ 2 * ε * P H := by
  let T : Set (Config 1 × Ω) := {q | q.1 ∈ A ∧ q ∈ E}
  have hT : MeasurableSet T := (measurable_fst hA).inter hE
  have hHp : MeasurableSet (H ×ˢ (univ : Set Ω)) := hH.prod MeasurableSet.univ
  rw [show {q : Config 1 × Ω | q.1 ∈ A ∧ q ∈ E} = T from rfl,
    apertureRefill_measure_eq_lintegral S hP ν hT,
    ← show P.prod ν (H ×ˢ (univ : Set Ω)) = P H by simp [Measure.prod_prod],
    apertureRefill_measure_eq_lintegral S hP ν hHp]
  let g : Config 1 → ℝ≥0∞ :=
    fun ω => (P.prod ν) {q | (apertureRefill S ω q.1, q.2) ∈ H ×ˢ (univ : Set Ω)}
  have hg : Measurable g :=
    measurable_measure_prodMk_left
      ((measurePreserving_apertureRefill_prod S hP ν).measurable hHp)
  rw [← lintegral_const_mul _ hg]
  apply lintegral_mono_ae
  filter_upwards [hε] with ω hω
  by_cases hex : ∃ old, apertureRefill S ω old ∈ A
  · obtain ⟨old, hold⟩ := hex
    have hGsub : G ×ˢ (univ : Set Ω) ⊆
        {q | (apertureRefill S ω q.1, q.2) ∈ H ×ˢ (univ : Set Ω)} :=
      fun q hq => ⟨hgood ω old hold q.1 hq.1, mem_univ _⟩
    have hωg : (1 / 2 : ℝ≥0∞) ≤ g ω :=
      hhalf.trans ((show P G = (P.prod ν) (G ×ˢ (univ : Set Ω)) by
        simp [Measure.prod_prod]).trans_le (measure_mono hGsub))
    have hsubset : {q : Config 1 × Ω | (apertureRefill S ω q.1, q.2) ∈ T} ⊆
        {q : Config 1 × Ω | (apertureRefill S ω q.1, q.2) ∈ E} := fun _ hq => hq.2
    calc
      _ ≤ ε := (measure_mono hsubset).trans hω
      _ = (2 * ε) * (1 / 2 : ℝ≥0∞) := by
        rw [mul_comm (2 : ℝ≥0∞), mul_assoc]
        rw [div_eq_mul_inv, one_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ _ := mul_le_mul_right hωg _
  · have hempty : {q : Config 1 × Ω | (apertureRefill S ω q.1, q.2) ∈ T} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun q hq => hex ⟨q.1, hq.1⟩
    rw [hempty, measure_empty]
    exact zero_le


end FPPLattice
