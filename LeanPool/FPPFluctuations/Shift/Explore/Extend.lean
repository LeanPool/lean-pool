/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.MeasureTheory.Measure.Prod

/-! Extending a coupling by identical coordinates outside the explored set. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace FPPFluctuations.Shift

variable {I Ξ : Type*} [MeasurableSpace Ξ]

open scoped Classical in
/-- Joining the two restrictions of an array along an index set and its complement. -/
def explorationJoin (s : Set I) (q : (s → Ξ) × ((sᶜ : Set I) → Ξ)) (i : I) : Ξ :=
  if hi : i ∈ s then q.1 ⟨i, hi⟩ else q.2 ⟨i, hi⟩

omit [MeasurableSpace Ξ] in
theorem explorationJoin_restrict (s : Set I) (q : (s → Ξ) × ((sᶜ : Set I) → Ξ)) :
    s.domRestrict (explorationJoin s q) = q.1 := by
  funext i
  exact dite_eq_left i.property

theorem explorationJoin_measurable (s : Set I) : Measurable (explorationJoin (Ξ := Ξ) s) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [explorationJoin, dite_eq_left hi]
    exact (measurable_pi_apply (⟨i, hi⟩ : s)).comp measurable_fst
  · simp only [explorationJoin, dite_eq_right hi]
    exact (measurable_pi_apply (⟨i, hi⟩ : (sᶜ : Set I))).comp measurable_snd

theorem explorationJoin_measurePreserving (s : Set I) (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    MeasurePreserving (explorationJoin s)
      ((Measure.infinitePi fun _ : s => ν).prod (Measure.infinitePi fun _ : (sᶜ : Set I) => ν))
      (Measure.infinitePi fun _ : I => ν) := by
  classical
  refine ⟨explorationJoin_measurable s, Measure.eq_infinitePi _ ?_⟩
  intro t U hU
  let L := t.preimage (Subtype.val : s → I) Subtype.val_injective.injOn
  let R := t.preimage (Subtype.val : (sᶜ : Set I) → I) Subtype.val_injective.injOn
  let UL := Set.pi (↑L : Set s) fun i => U i.val
  let UR := Set.pi (↑R : Set (sᶜ : Set I)) fun i => U i.val
  have he : explorationJoin s ⁻¹' Set.pi (↑t : Set I) U = UL ×ˢ UR := by
    ext q
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i hi
        have hqi := h i.val (Finset.mem_preimage.mp hi)
        simpa only [explorationJoin, dite_eq_left i.property] using hqi
      · intro i hi
        have hqi := h i.val (Finset.mem_preimage.mp hi)
        simpa only [explorationJoin, dite_eq_right i.property] using hqi
    · rintro ⟨hL, hR⟩ i hi
      by_cases hs : i ∈ s
      · simpa only [mem_preimage, explorationJoin, dite_eq_left hs] using hL ⟨i,
        hs⟩ (Finset.mem_preimage.mpr hi)
      · simpa only [mem_preimage, explorationJoin, dite_eq_right hs] using hR ⟨i,
        hs⟩ (Finset.mem_preimage.mpr hi)
  rw [Measure.map_apply (explorationJoin_measurable s)
    (MeasurableSet.pi t.countable_toSet hU), he, Measure.prod_prod]
  dsimp only [UL, UR]
  rw [Measure.infinitePi_pi (fun _ : s => ν) (s := L) (t := fun i => U i.val)
      (fun i hi => hU i (Finset.mem_preimage.mp hi)),
    Measure.infinitePi_pi (fun _ : (sᶜ : Set I) => ν) (s := R) (t := fun i => U i.val)
      (fun i hi => hU i (Finset.mem_preimage.mp hi))]
  have hL : range (Subtype.val : s → I) = s := Subtype.range_coe
  have hR : range (Subtype.val : (sᶜ : Set I) → I) = sᶜ := Subtype.range_coe
  dsimp only [L, R]
  rw [Finset.prod_preimage' (Subtype.val : s → I) t _ (fun i => ν (U i)),
    Finset.prod_preimage' (Subtype.val : (sᶜ : Set I) → I) t _ (fun i => ν (U i)), hL, hR]
  simpa only [mem_compl_iff] using Finset.prod_filter_mul_prod_filter_not t (· ∈ s) (fun i =>
    ν (U i))

theorem exploration_extend_coupling (s : Set I) (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (π : Measure ((s → Ξ) × (s → Ξ)))
    (h₁ : π.map Prod.fst = Measure.infinitePi fun _ => ν)
    (h₂ : π.map Prod.snd = Measure.infinitePi fun _ => ν) :
    ∃ full : Measure ((I → Ξ) × (I → Ξ)),
      full.map Prod.fst = Measure.infinitePi (fun _ => ν) ∧
      full.map Prod.snd = Measure.infinitePi (fun _ => ν) ∧
      full.map (Prod.map s.domRestrict s.domRestrict) = π := by
  let μ := Measure.infinitePi fun _ : (sᶜ : Set I) => ν
  have : IsProbabilityMeasure π := ⟨by
    calc
      π univ = π.map Prod.fst univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
      _ = 1 := h₁ ▸ measure_univ⟩
  let f (q : ((s → Ξ) × (s → Ξ)) × ((sᶜ : Set I) → Ξ)) :=
    (explorationJoin s (q.1.1, q.2), explorationJoin s (q.1.2, q.2))
  have hf : Measurable f := (explorationJoin_measurable s |>.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    ((explorationJoin_measurable s).comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  have hm := explorationJoin_measurePreserving s ν
  refine ⟨(π.prod μ).map f, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    change (π.prod μ).map (explorationJoin s ∘ Prod.map Prod.fst id) = _
    rw [← Measure.map_map hm.measurable (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map π μ measurable_fst measurable_id, h₁, Measure.map_id]
    exact hm.map_eq
  · rw [Measure.map_map measurable_snd hf]
    change (π.prod μ).map (explorationJoin s ∘ Prod.map Prod.snd id) = _
    rw [← Measure.map_map hm.measurable (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map π μ measurable_snd measurable_id, h₂, Measure.map_id]
    exact hm.map_eq
  · have hrestrict : Measurable (s.domRestrict (π := fun _ => Ξ)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    have hr := hrestrict.prodMap hrestrict
    rw [Measure.map_map hr hf]
    have he : Prod.map s.domRestrict s.domRestrict ∘ f = Prod.fst := by
      funext q
      exact Prod.ext (explorationJoin_restrict s (q.1.1, q.2))
        (explorationJoin_restrict s (q.1.2, q.2))
    rw [he]
    exact measurePreserving_fst.map_eq

end FPPFluctuations.Shift
