/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Finite
public import Mathlib.Data.Set.Countable

/-!
# Weighted BK on lattice configurations with atoms

No continuity, moment or shape hypothesis is needed. The finite-product result is transferred
through the actual iid finite-coordinate marginal.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BK

open R413 R413.WeightedBK

/-- Weighted BK for finite families of strict cheap witnesses, with atoms allowed. -/
theorem measure_disjPathEvent_le {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {q : ℕ} (Ps : Fin q → Set (Finset Edge × ℝ))
    (hPs : ∀ k, (Ps k).Finite) :
    P (disjPathEvent Ps) ≤ ∏ k, P (pathEvent (Ps k)) := by
  classical
  -- all edges used by some witness
  set T : Finset Edge := Finset.univ.biUnion fun k : Fin q => (hPs k).toFinset.biUnion Prod.fst
    with hTdef
  have hT : ∀ k, ∀ p ∈ Ps k, p.1 ⊆ T := by
    intro k p hp e he
    rw [hTdef, Finset.mem_biUnion]
    exact ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨p, (hPs k).mem_toFinset.2 hp, he⟩⟩
  have hPeq : P = Measure.infinitePi fun _ : Edge => F := eq_infinitePi_of_iIndepFun hP.1 hP.2
  have hmap : P.map (fun ω : Config => T.restrict ω) = Measure.pi fun _ : T => F := by
    rw [hPeq]
    exact Measure.infinitePi_map_restrict _
  have hmeas : Measurable fun ω : Config => T.restrict ω := Finset.measurable_restrict _
  calc P (disjPathEvent Ps)
      ≤ P ((fun ω : Config => T.restrict ω) ⁻¹'
          disjEv (fun k => subFamily T (Ps k) (hPs k))) :=
        measure_mono (preimage_disjEv_supset hPs hT)
    _ ≤ P.map (fun ω : Config => T.restrict ω) (disjEv (fun k => subFamily T (Ps k) (hPs k))) :=
        Measure.le_map_apply hmeas.aemeasurable _
    _ ≤ ∏ k, Measure.pi (fun _ : T => F) (pathEv (subFamily T (Ps k) (hPs k))) := by
        rw [hmap]
        exact Strict.BK.measure_disjEv_le F _
    _ = ∏ k, P (pathEvent (Ps k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← hmap, Measure.map_apply hmeas (measurableSet_pathEv _),
          preimage_pathEv (hPs k) (hT k)]

/-- Weighted BK for countable families, by increasing finite exhaustion. -/
theorem measure_disjPathEvent_le_countable {P : Measure Config} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {q : ℕ}
    (Ps : Fin q → Set (Finset Edge × ℝ)) (hPs : ∀ k, (Ps k).Countable) :
    P (disjPathEvent Ps) ≤ ∏ k, P (pathEvent (Ps k)) := by
  classical
  let f k := Set.enumerateCountable (hPs k) (∅, 0)
  let A (n : ℕ) (k : Fin q) : Set (Finset Edge × ℝ) :=
    Ps k ∩ f k '' (Finset.range n : Set ℕ)
  have hA n k : (A n k).Finite :=
    ((Finset.range n).finite_toSet.image (f k)).inter_of_right _
  have hmono : Monotone fun n => disjPathEvent (A n) := by
    intro n m hnm ω hω
    obtain ⟨w, hw, hd, hs⟩ := hω
    refine ⟨w, fun k => ⟨(hw k).1, ?_⟩, hd, hs⟩
    obtain ⟨j, hj, heq⟩ := (hw k).2
    exact ⟨j, Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hnm), heq⟩
  have heq : disjPathEvent Ps = ⋃ n : ℕ, disjPathEvent (A n) := by
    apply Subset.antisymm
    · rintro ω ⟨w, hw, hd, hs⟩
      have hex : ∀ k, ∃ j, f k j = w k := fun k =>
        Set.subset_range_enumerate (hPs k) (∅, 0) (hw k)
      choose j hj using hex
      let n := (Finset.univ.sup j) + 1
      refine mem_iUnion.2 ⟨n, w, fun k => ⟨hw k, j k, ?_, hj k⟩, hd, hs⟩
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ k)))
    · intro ω hω
      obtain ⟨n, w, hw, hd, hs⟩ := mem_iUnion.1 hω
      exact ⟨w, fun k => (hw k).1, hd, hs⟩
  rw [heq, hmono.measure_iUnion]
  apply iSup_le
  intro n
  exact (measure_disjPathEvent_le hP (A n) (hA n)).trans
    (Finset.prod_le_prod fun k _ => measure_mono (pathEvent_mono (inter_subset_left)))

end AhlbergHoffman.Strict.BK
