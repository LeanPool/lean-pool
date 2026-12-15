/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Measurable
public import LeanPool.FPPFluctuations.Lattice.PowTransfer.Integral
import LeanPool.FPPFluctuations.Lattice.PowRare.Weight
import Mathlib.MeasureTheory.Measure.Prod

/-! Measurable exclusions for the local saving. The contact events account for
all possible centers, including all choices of a switch witness. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

private theorem powSave_prod_iUnion_le (P : Measure (Config 1)) [SFinite P]
    (E : Vertex 1 → Set (ℝ × Config 1)) (hE : ∀ x, MeasurableSet (E x)) :
    (volume.prod P) (⋃ x, E x) ≤ ∫⁻ lag : ℝ, ∑' x, P {ω | (lag, ω) ∈ E x} := by
  refine (measure_iUnion_le E).trans_eq ?_
  simp_rw [Measure.prod_apply (hE _)]
  symm
  exact lintegral_tsum fun x => (measurable_measure_prodMk_left (hE x)).aemeasurable

/-- The excluded contacts of large charge and the moderate contacts with a bad center,
a bad neighbor, or a configuration outside the direction event. -/
@[expose] def powSaveExceptional (μ : PtNorm 1) (n K : ℕ) (A a l H : ℝ)
    (C : StripCompetition) (G : Set (Config 1)) : Set (ℝ × Config 1) :=
  {z | ∃ x : Vertex 1,
    (H < powMoveCharge n 1 x z.2 ∧ C.IsContact z.2 z.1 (powMoveCharge n 1 x z.2) x) ∨
    (C.IsContact z.2 z.1 H x ∧
      (∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l z.2)) ∨
    (C.IsContact z.2 z.1 H x ∧ z.2 ∉ G)}

/-- The exception set is controlled by the three integrated estimates used for contacts. -/
theorem powSave_exceptional_bound (P : Measure (Config 1)) [SFinite P]
    (μ : PtNorm 1) (n K : ℕ) (A a l H : ℝ) (hH : 1 ≤ H)
    (C : StripCompetition) (G : Set (Config 1)) (hG : MeasurableSet G) :
    MeasurableSet (powSaveExceptional μ n K A a l H C G) ∧
    (volume.prod P) (powSaveExceptional μ n K A a l H C G) ≤
      (∫⁻ lag : ℝ, ∫⁻ ω, ∑' x : Vertex 1,
        open scoped Classical in
        if H < powMoveCharge n 1 x ω ∧ C.IsContact ω lag (powMoveCharge n 1 x ω) x then
          ENNReal.ofReal (powMoveCharge n 1 x ω) else 0 ∂P) +
      (∫⁻ lag : ℝ, ∑' x : Vertex 1,
        P {ω | C.IsContact ω lag H x ∧
          ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω}) +
      powTransferRestrictedMass P C H (fun _ => Gᶜ) := by
  classical
  let E (x : Vertex 1) : Set (ℝ × Config 1) := {z |
    H < powMoveCharge n 1 x z.2 ∧ C.IsContact z.2 z.1 (powMoveCharge n 1 x z.2) x}
  let D (x : Vertex 1) : Set (ℝ × Config 1) := {z |
    C.IsContact z.2 z.1 H x ∧
      ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l z.2}
  let F (x : Vertex 1) : Set (ℝ × Config 1) := {z | C.IsContact z.2 z.1 H x ∧ z.2 ∉ G}
  have hE (x : Vertex 1) : MeasurableSet (E x) := by
    have h : Measurable (fun z : ℝ × Config 1 => powMoveCharge n 1 x z.2) :=
      (powRare_measurable_moveCharge n 1 x).comp measurable_snd
    exact (measurableSet_lt measurable_const h).inter (powTransfer_measurableSet_contact C _ h x)
  have hD (x : Vertex 1) : MeasurableSet (D x) := by
    have hb : MeasurableSet {ω | ∃ y ∈ stripCompareBox x 1, ¬ PowRegularFrom μ n y K A a l ω} := by
      simp only [ofPred_exists]
      exact MeasurableSet.iUnion fun y => by
        by_cases hy : y ∈ stripCompareBox x 1
        · simpa only [hy, true_and, compl_ofPred] using
            (powTransfer_measurableSet_regular μ n y K A a l).compl
        · simp only [hy, false_and, ofPred_false, MeasurableSet.empty]
    exact (powTransfer_measurableSet_contact C _ measurable_const x).inter (measurable_snd hb)
  have hF (x : Vertex 1) : MeasurableSet (F x) :=
    (powTransfer_measurableSet_contact C _ measurable_const x).inter (measurable_snd hG.compl)
  have heq : powSaveExceptional μ n K A a l H C G = (⋃ x, E x) ∪ (⋃ x, D x) ∪ (⋃ x, F x) := by
    ext z
    simp only [powSaveExceptional, mem_ofPred_eq, mem_union, mem_iUnion, E, D, F, exists_or]
    rw [or_assoc]
  rw [heq]
  refine ⟨((MeasurableSet.iUnion hE).union (MeasurableSet.iUnion hD)).union
    (MeasurableSet.iUnion hF), ?_⟩
  refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans ?_)
    (powSave_prod_iUnion_le P F hF))
  refine add_le_add ((powSave_prod_iUnion_le P E hE).trans ?_) (powSave_prod_iUnion_le P D hD)
  refine lintegral_mono fun lag => ?_
  have ht (x : Vertex 1) : MeasurableSet {ω : Config 1 | (lag, ω) ∈ E x} :=
    measurable_prodMk_left (hE x)
  have he : (∑' x, P {ω : Config 1 | (lag, ω) ∈ E x}) = ∫⁻ ω,
      ∑' x, {ω : Config 1 | (lag, ω) ∈ E x}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
    rw [lintegral_tsum (fun x => (measurable_const.indicator (ht x)).aemeasurable)]
    exact tsum_congr fun x => by rw [lintegral_indicator_const (ht x), one_mul]
  rw [he]
  refine lintegral_mono fun ω => tsum_le_tsum fun x => ?_
  by_cases hx : ω ∈ {ω : Config 1 | (lag, ω) ∈ E x}
  · rw [indicator_of_mem hx, ite_eq_left (show _ ∧ _ from hx)]
    exact ENNReal.one_le_ofReal.mpr (hH.trans hx.1.le)
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- Every switch contact outside the exception set has the required regularity and direction event.
-/
theorem powSave_regular_of_notMem_exceptional {μ : PtNorm 1} {n K : ℕ} {A a l H : ℝ}
    {C : StripCompetition} {G : Set (Config 1)} {lag : ℝ} {ω : Config 1} {x : Vertex 1}
    (he : (lag, ω) ∉ powSaveExceptional μ n K A a l H C G)
    (hc : C.IsContact ω lag (powMoveCharge n 1 x ω) x) :
    ω ∈ G ∧ ∀ y ∈ stripCompareBox x 1, PowRegularFrom μ n y K A a l ω := by
  have hh : powMoveCharge n 1 x ω ≤ H :=
    le_of_not_gt fun h => he ⟨x, Or.inl ⟨h, hc⟩⟩
  have hC := powTransfer_contact_mono C hh hc
  exact ⟨not_not.mp fun h => he ⟨x, Or.inr (Or.inr ⟨hC, h⟩)⟩,
    fun y hy => not_not.mp fun h => he ⟨x, Or.inr (Or.inl ⟨hC, y, hy, h⟩)⟩⟩

end FPPLattice
