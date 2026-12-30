/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod

/-! Splitting and permuting independent coordinates, and applying a law-preserving map
selected by a countable index in the first factor. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

variable {ι : Type*}
variable (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]

/-- The infinite product splits into the coordinates in `p` and the others. -/
theorem measurePreserving_piEquivPiSubtypeProd_infinitePi (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ≥0) p)
      (Measure.infinitePi ν)
      ((Measure.infinitePi fun i : Subtype p => ν i).prod
        (Measure.infinitePi fun i : {i // ¬ p i} => ν i)) := by
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ≥0) p).symm
  refine MeasurePreserving.symm e ⟨e.measurable, Measure.eq_infinitePi ν fun s t ht => ?_⟩
  have hsplit : e ⁻¹' ((↑s : Set ι).pi t) =
      ((↑(s.subtype p) : Set (Subtype p)).pi fun i => t i) ×ˢ
        ((↑(s.subtype (fun i => ¬ p i)) : Set {i // ¬ p i}).pi fun i => t i) := by
    ext ⟨f, g⟩
    simp only [mem_preimage, Set.mem_pi, prodMk_mem_set_prod_eq, Finset.mem_coe,
      Finset.mem_subtype, Subtype.forall]
    constructor
    · intro h
      constructor
      · intro i hi his
        simpa [e, hi, Equiv.piEquivPiSubtypeProd_symm_apply] using h i his
      · intro i hi his
        simpa [e, hi, Equiv.piEquivPiSubtypeProd_symm_apply] using h i his
    · rintro ⟨hleft, hright⟩ i his
      by_cases hi : p i
      · simpa [e, hi, Equiv.piEquivPiSubtypeProd_symm_apply] using hleft i hi his
      · simpa [e, hi, Equiv.piEquivPiSubtypeProd_symm_apply] using hright i hi his
  rw [e.map_apply, hsplit, Measure.prod_prod,
    Measure.infinitePi_pi (fun i : Subtype p => ν i) (s := s.subtype p)
      (fun i hi => ht i (Finset.mem_subtype.mp hi)),
    Measure.infinitePi_pi (fun i : {i // ¬ p i} => ν i) (s := s.subtype (fun i => ¬ p i))
      (fun i hi => ht i (Finset.mem_subtype.mp hi)),
    Finset.prod_subtype_eq_prod_filter (fun i => ν i (t i)),
    Finset.prod_subtype_eq_prod_filter (fun i => ν i (t i))]
  exact mul_comm _ _ |>.trans
    (Finset.prod_filter_not_mul_prod_filter s p (fun i => ν i (t i)))

/-- Coordinate permutations preserving the coordinate laws preserve the product law. -/
theorem measurePreserving_comp_perm (σ : Equiv.Perm ι) (hσ : ∀ i, ν (σ i) = ν i) :
    MeasurePreserving (fun x : ι → ℝ≥0 => fun i => x (σ i))
      (Measure.infinitePi ν) (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ≥0) σ.symm
  have hν : (fun i => ν (σ.symm i)) = ν := by
    funext i
    simpa only [Equiv.apply_symm_apply] using (hσ (σ.symm i)).symm
  have he : (e : (ι → ℝ≥0) → (ι → ℝ≥0)) = fun x i => x (σ i) := by
    funext x i
    change Equiv.piCongrLeft (fun _ : ι => ℝ≥0) σ.symm x i = x (σ i)
    simp only [Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
  rw [← he]
  refine ⟨e.measurable, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft ν σ.symm
  change Measure.map e (Measure.infinitePi (fun i => ν (σ.symm i))) = _ at h
  rwa [hν] at h

/-- Substituting a law-preserving map chosen by an independent countable index. -/
theorem measurePreserving_prod_of_index {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    (μ : Measure α) (ρ : Measure β) [SFinite ρ] {g : α → γ} (hg : Measurable g)
    (Φ : γ → β → β) (hΦ : ∀ z, MeasurePreserving (Φ z) ρ ρ) :
    MeasurePreserving (fun q : α × β => (q.1, Φ (g q.1) q.2)) (μ.prod ρ) (μ.prod ρ) := by
  let T (q : α × β) := (q.1, Φ (g q.1) q.2)
  have hT : Measurable T := by
    refine measurable_fst.prodMk ?_
    intro B hB
    have hpre : (fun q : α × β => Φ (g q.1) q.2) ⁻¹' B =
        ⋃ z, (fun q : α × β => g q.1) ⁻¹' {z} ∩ (fun q : α × β => Φ z q.2) ⁻¹' B := by
      ext q
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨g q.1, rfl, h⟩, fun ⟨z, hz, h⟩ => hz.symm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun z =>
      ((hg.comp measurable_fst) (measurableSet_singleton z)).inter
        (((hΦ z).measurable.comp measurable_snd) hB)
  refine ⟨hT, Measure.ext fun A hA => ?_⟩
  -- Apply the law on each measurable section. This only needs s-finiteness.
  rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA), Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  exact (hΦ (g x)).measure_preimage ((measurable_prodMk_left hA).nullMeasurableSet)

end FPPCurvature
