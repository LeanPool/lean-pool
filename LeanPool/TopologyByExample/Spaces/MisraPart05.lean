/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.MisraPart02
public import LeanPool.TopologyByExample.Spaces.MisraPart04

/-!
# Misra's spaces and related constructions (part 5)

Consolidated module combining the following components:
- `MisraSparseStageMaps`: Extending a continuous section from any finite sparse stage
- `MisraSparseDisconnectedness`: Total disconnectedness of the sparse Misra limit
- `MisraEnumeratedLimit`: Properties of the sparse limit with the countable-limit enumeration

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Extending a continuous section from any finite sparse stage -/

section
open Set Topology
namespace TopologyByExample.MisraSparse

variable {Y : Type*} [TopologicalSpace Y] (e : OmegaOne → OmegaOne)

/-- Extend a section from any stage through a finite number of later attachments. -/
noncomputable def futureSection {n m : ℕ} (h : n ≤ m)
    (f : MapSection Y e (layer e n)) : MapSection Y e (layer e m) :=
  Nat.leRecOn h (fun {_k} g ↦ g.next) f

@[simp] theorem futureSection_self (n : ℕ) (f : MapSection Y e (layer e n)) :
    futureSection e (le_refl n) f = f := Nat.leRecOn_self _

/-- One additional step takes the constant extension over each new copy. -/
theorem futureSection_succ {n m : ℕ} (h : n ≤ m) (f : MapSection Y e (layer e n)) :
    futureSection e (h.trans (Nat.le_succ m)) f = (futureSection e h f).next :=
  Nat.leRecOn_succ h _

/-- Values on old points are retained by the extended section. -/
theorem futureSection_step {n m : ℕ} (h : n ≤ m) (f : MapSection Y e (layer e n))
    (x : Stage e m) :
    (futureSection e (h.trans (Nat.le_succ m)) f).value (step e m x) =
      (futureSection e h f).value x := by
  rw [futureSection_succ e h]
  rfl

/-- Later sections and earlier pullbacks give a function at every stage. -/
noncomputable def sectionThread (n : ℕ) (f : MapSection Y e (layer e n)) (k : ℕ) :
    Stage e k → Y :=
  if h : n ≤ k then (futureSection e h f).value
  else f.value ∘ advance e (Nat.le_of_lt (Nat.lt_of_not_ge h))

/-- The section thread retains its starting function. -/
@[simp] theorem sectionThread_self (n : ℕ) (f : MapSection Y e (layer e n)) :
    sectionThread e n f n = f.value := by simp [sectionThread]

/-- The stage functions agree along every bonding map. -/
theorem sectionThread_step (n : ℕ) (f : MapSection Y e (layer e n)) (k : ℕ)
    (x : Stage e k) :
    sectionThread e n f (k + 1) (step e k x) = sectionThread e n f k x := by
  by_cases h : n ≤ k
  · rw [sectionThread, dite_eq_left (h.trans (Nat.le_succ k)),
      sectionThread, dite_eq_left h, futureSection_step e h]
  · by_cases h' : n ≤ k + 1
    · have he : n = k + 1 := by omega
      subst n
      rw [sectionThread_self, sectionThread, dite_eq_right h]
      change f.value (step e k x) = f.value (advance e _ x)
      congr 1
      exact ((advance_succ e (le_refl k) x).trans
        (congrArg (step e k) (advance_self e k x))).symm
    · rw [sectionThread, dite_eq_right h', sectionThread, dite_eq_right h]
      exact congrArg f.value (advance_succ_left e (by omega) x)

/-- Each stage function of a section thread is continuous. -/
theorem continuous_sectionThread (n : ℕ) (f : MapSection Y e (layer e n)) (k : ℕ) :
    Continuous (sectionThread e n f k) := by
  unfold sectionThread
  split_ifs with h
  · exact (futureSection e h f).continuous_value
  · exact f.continuous_value.comp (continuous_advance e _)

/-- Descend a section starting at an arbitrary finite stage to the whole sparse limit. -/
noncomputable def stageLimitMap (n : ℕ) (f : MapSection Y e (layer e n)) : Limit e → Y :=
  Quot.lift (fun p : Σ k, Stage e k ↦ sectionThread e n f p.1 p.2) (by
    intro a b h
    cases h with
    | step k x => exact (sectionThread_step e n f k x).symm)

/-- The descended map is continuous. -/
theorem continuous_stageLimitMap (n : ℕ) (f : MapSection Y e (layer e n)) :
    Continuous (stageLimitMap e n f) := by
  apply continuous_quot_lift
  exact continuous_sigma (continuous_sectionThread e n f)

/-- The descended map has the prescribed value on its starting stage. -/
theorem stageLimitMap_toLimit_self (n : ℕ) (f : MapSection Y e (layer e n)) (x : Stage e n) :
    stageLimitMap e n f (toLimit e n x) = f.value x := by
  change sectionThread e n f n x = f.value x
  rw [sectionThread_self]

end TopologyByExample.MisraSparse
end

/-! ## Total disconnectedness of the sparse Misra limit -/

section
open Set Topology
namespace TopologyByExample.MisraSparse
open MisraAttachment

/-- A new non-apex point is separated from the whole preceding stage by a continuous Boolean map. -/
theorem exists_new_separating_map (e : OmegaOne → OmegaOne) (he : Function.Injective e)
    (n : ℕ) (i : (layer e (n + 1)).Copies) (y : MisraE0)
    (hy : ∀ s, y ≠ MisraE0.apex s) :
    ∃ g : Limit e → Bool, Continuous g ∧
      g (toLimit e (n + 1) ((layer e (n + 1)).copyMap i y)) = true ∧
      ∀ x : Stage e n, g (toLimit e n x) = false := by
  classical
  obtain ⟨U, hU, hyU, ha, hpair⟩ := exists_invariant_neighbourhood e he y hy
  let t := attachment e (layer e n)
  let P := singlePatch t i U ha
  have hP : IsClopen P.set := isClopen_singlePatch t i hU ha
  let f : MapSection Bool e (layer e (n + 1)) := {
    value := P.set.boolIndicator
    continuous_value := (continuous_boolIndicator_iff_isClopen P.set).2 hP
    agrees := by
      intro j
      change P.set.boolIndicator (copy t j.1 (printedTargets e j.2 false)) =
        P.set.boolIndicator (copy t j.1 (printedTargets e j.2 true))
      change (if printedTargets e j.2 false ∈ P.fresh j.1 then true else false) =
        (if printedTargets e j.2 true ∈ P.fresh j.1 then true else false)
      change (if printedTargets e j.2 false ∈
          (if (j.1 : (layer e n).Copies × Edge) = i then U else ∅) then true else false) =
        (if printedTargets e j.2 true ∈
          (if (j.1 : (layer e n).Copies × Edge) = i then U else ∅) then true else false)
      by_cases hj : (j.1 : (layer e n).Copies × Edge) = i
      · simp only [hj, ite_true, hpair j.2]
      · simp only [hj, ite_false, notMem_empty] }
  refine ⟨stageLimitMap e (n + 1) f, continuous_stageLimitMap e (n + 1) f, ?_, ?_⟩
  · rw [stageLimitMap_toLimit_self]
    change P.set.boolIndicator (copy t i y) = true
    apply (P.set.mem_iff_boolIndicator _).1
    change y ∈ (if (i : (layer e n).Copies × Edge) = i then U else ∅)
    simpa only [ite_true] using hyU
  · intro x
    rw [toLimit_step e n x, stageLimitMap_toLimit_self]
    change P.set.boolIndicator (base t x) = false
    apply (P.set.notMem_iff_boolIndicator _).1
    exact notMem_empty x

/-- A preconnected subset meeting a finite stage cannot contain points born later. -/
theorem isPreconnected_subset_stage (e : OmegaOne → OmegaOne) (he : Function.Injective e)
    {C : Set (Limit e)} (hC : IsPreconnected C) (n : ℕ) (x : Stage e n)
    (hx : toLimit e n x ∈ C) : C ⊆ range (toLimit e n) := by
  intro z hz
  rcases old_or_later_birth e n z with ⟨a, rfl⟩ | ⟨k, hk, i, y, hy, rfl⟩
  · exact mem_range_self _
  · cases k with
    | zero => omega
    | succ k =>
      obtain ⟨g, hg, hnew, hold⟩ := exists_new_separating_map e he k i y hy
      have hnx : n ≤ k := by omega
      have hfalse : g (toLimit e n x) = false := by
        rw [← toLimit_advance e hnx x]
        exact hold _
      have hconst := (hC.image g hg.continuousOn).subsingleton
        ⟨toLimit e n x, hx, rfl⟩
        ⟨toLimit e (k + 1) ((layer e (k + 1)).copyMap i y), hz, rfl⟩
      rw [hfalse, hnew] at hconst
      cases hconst

/-- Sparse limits with injective enumeration parameter are totally disconnected. -/
theorem totallyDisconnectedSpace (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    TotallyDisconnectedSpace (Limit e) := by
  constructor
  intro C _ hC
  rcases C.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · subst C
    exact subsingleton_empty
  · obtain ⟨⟨n, x⟩, rfl⟩ := Quot.exists_rep z
    have hsub := isPreconnected_subset_stage e he hC n x hz
    exact ((isEmbedding_toLimit e n).isTotallyDisconnected_range.2 inferInstance) C hsub hC

end TopologyByExample.MisraSparse
end

/-! ## Properties of the sparse limit with the countable-limit enumeration -/

section
open Set Cardinal Topology

namespace TopologyByExample.MisraSparse.EnumeratedLimit

instance : TotallyDisconnectedSpace EnumeratedLimit :=
  MisraSparse.totallyDisconnectedSpace limitEnumeration injective_limitEnumeration

instance : Nonempty EnumeratedLimit := ⟨toLimit limitEnumeration 0 (MisraE0.apex false)⟩

/-- The enumerated sparse limit has cardinality aleph one. -/
theorem cardinality : #EnumeratedLimit = aleph 1 := cardinality_limit limitEnumeration

/-- The enumerated sparse limit is not Urysohn. -/
theorem not_t25Space : ¬T25Space EnumeratedLimit :=
  MisraSparse.not_t25Space limitEnumeration

/-- The enumerated sparse limit is not countably paracompact. -/
theorem not_countablyParacompactSpace : ¬CountablyParacompactSpace EnumeratedLimit :=
  MisraSparse.not_countablyParacompactSpace limitEnumeration

/-- The enumerated sparse limit is not countably compact. -/
theorem not_countablyCompactSpace : ¬CountablyCompactSpace EnumeratedLimit :=
  MisraSparse.not_countablyCompactSpace limitEnumeration

/-- The enumerated sparse limit fails the countable chain condition. -/
theorem not_countableChainCondition :
    ¬∀ S : Set (Set EnumeratedLimit), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable :=
  MisraSparse.not_countableChainCondition limitEnumeration

/-- The enumerated sparse limit is meagre. -/
theorem isMeagre_univ : IsMeagre (univ : Set EnumeratedLimit) :=
  MisraSparse.isMeagre_univ limitEnumeration

/-- The enumerated sparse limit is not pseudocompact. -/
theorem not_pseudocompactSpace : ¬PseudocompactSpace EnumeratedLimit :=
  MisraSparse.not_pseudocompactSpace limitEnumeration injective_limitEnumeration

/-- The enumerated sparse limit is not connected. -/
theorem not_connectedSpace : ¬ConnectedSpace EnumeratedLimit := not_connectedSpace_enumerated

/-- The enumerated sparse limit is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace EnumeratedLimit :=
  MisraSparse.not_locallyConnectedSpace limitEnumeration

/-- Each finite stage is a closed subspace of the concrete limit. -/
theorem closed_stage (n : ℕ) : IsClosedEmbedding (toLimit limitEnumeration n) :=
  isClosedEmbedding_toLimit limitEnumeration n

/-- Every finite stage image is nowhere dense in the concrete limit. -/
theorem nowhere_dense_stage (n : ℕ) : IsNowhereDense (range (toLimit limitEnumeration n)) :=
  isNowhereDense_range_toLimit limitEnumeration n

/-- A continuous real function on the concrete limit takes every natural-number value. -/
theorem unbounded_map : ∃ g : EnumeratedLimit → ℝ, Continuous g ∧ ∀ n : ℕ, ∃ x, g x = n :=
  exists_unbounded_map limitEnumeration injective_limitEnumeration

/-- Every open neighbourhood in the concrete limit contains a regular-open neighbourhood. -/
theorem regularOpen_neighbourhood {O : Set EnumeratedLimit} (hO : IsOpen O)
    {z : EnumeratedLimit} (hz : z ∈ O) :
    ∃ V : Set EnumeratedLimit, IsRegularOpen V ∧ z ∈ V ∧ V ⊆ O :=
  exists_regularOpen_neighbourhood limitEnumeration hO hz

/-- A preconnected subset meeting a finite stage lies entirely in that stage. -/
theorem preconnected_subset_stage {C : Set EnumeratedLimit} (hC : IsPreconnected C)
    (n : ℕ) (x : Stage limitEnumeration n) (hx : toLimit limitEnumeration n x ∈ C) :
    C ⊆ range (toLimit limitEnumeration n) :=
  isPreconnected_subset_stage limitEnumeration injective_limitEnumeration hC n x hx

end TopologyByExample.MisraSparse.EnumeratedLimit
end
