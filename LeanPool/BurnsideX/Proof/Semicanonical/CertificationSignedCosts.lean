/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationLocalCosts
public import LeanPool.BurnsideX.ART.Turns.CoverGraph
public import LeanPool.BurnsideX.ART.Turns.FiniteLocality
public import LeanPool.BurnsideX.ART.Turns.FiniteCornerChanges

/-! # Locality and bounded variation of the two actual oriented side profiles -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section SignedCosts

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- Holding a label's own bit fixed commutes with every other-label face.
The transported side uses its same prescribed core in either orientation. -/
theorem rank_certification_signed_face_at_fixed_side (own : Bool) (j : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j)
    (i : Fin N) (hi : i ∈ Finset.univ.erase j \ T) :
    RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
      (words (if own then insert j (insert i T) else insert i T))
      (signedOcc (if own then insert j T else T) j)
      (signedRoots (if own then insert j T else T) j) (sideCores j own)
      (signedLeft (if own then insert j T else T) j)
      (signedRight (if own then insert j T else T) j)
      (signedOcc (if own then insert j (insert i T) else insert i T) j)
      (signedRoots (if own then insert j (insert i T) else insert i T) j)
      (signedLeft (if own then insert j (insert i T) else insert i T) j)
      (signedRight (if own then insert j (insert i T) else insert i T) j) := by
  obtain ⟨hiDomain, hiNot⟩ := Finset.mem_sdiff.mp hi
  have hiNe := Finset.ne_of_mem_erase hiDomain
  have hjNot : j ∉ T := fun hj => Finset.notMem_erase j Finset.univ (hT hj)
  cases own with
  | false =>
    simpa only [Bool.false_eq_true, ite_false, ite_eq_right hjNot] using
      hSigned.face T i hiNot j hiNe.symm
  | true =>
    have hiNotInsert : i ∉ insert j T := by
      intro himem
      rcases Finset.mem_insert.mp himem with heq | hiT
      · exact hiNe heq
      · exact hiNot hiT
    simpa only [ite_true, Finset.insert_comm j i,
      ite_eq_left (Finset.mem_insert_self j T)] using
      hSigned.face (insert j T) i hiNotInsert j hiNe.symm

/-- In either orientation, a side's word, aligned root and marked caps
depend only on its actual immediate-neighbour choices. Absolute contexts
are deliberately not asserted equal across different ambient words. -/
theorem rank_certification_signed_side_locality [DecidableRel E]
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (own : Bool) (j : Fin N) (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j) :
    (signedOcc (if own then insert j T else T) j).2.1 =
        (signedOcc (if own then insert j (T.filter (E j)) else T.filter (E j)) j).2.1 ∧
      signedRoots (if own then insert j T else T) j =
        signedRoots (if own then insert j (T.filter (E j)) else T.filter (E j)) j ∧
      signedLeft (if own then insert j T else T) j =
        signedLeft (if own then insert j (T.filter (E j)) else T.filter (E j)) j ∧
      signedRight (if own then insert j T else T) j =
        signedRight (if own then insert j (T.filter (E j)) else T.filter (E j)) j := by
  classical
  let corner := fun U : Finset (Fin N) => if own then insert j U else U
  let value := fun U => ((signedOcc (corner U) j).2.1, signedRoots (corner U) j,
    signedLeft (corner U) j, signedRight (corner U) j)
  have hlocal : ∀ U ⊆ Finset.univ.erase j, ∀ i ∈ Finset.univ.erase j \ U,
      ¬E j i → value (insert i U) = value U := by
    intro U hU i hi hnot
    have ht := rank_certification_signed_face_at_fixed_side hSigned own j U hU i hi
    have hnot' : ¬E i j := fun he => hnot ((hE j i).mpr ((hE i j).mp he).symm)
    obtain ⟨hword, hroot, hleft, hright⟩ := ht.noninteracting hnot'
    exact Prod.ext hword (Prod.ext hroot (Prod.ext hleft hright))
  have heq := finite_subset_locality (E j) (Finset.univ.erase j) value hlocal T hT
  exact ⟨congrArg (fun v => v.1) heq, congrArg (fun v => v.2.1) heq,
    congrArg (fun v => v.2.2.1) heq, congrArg (fun v => v.2.2.2) heq⟩

/-- The actual relator core proves that the common measure denominator is
positive; this is not an additional hypothesis on the final theorem. -/
theorem rank_certification_signed_period_length_pos (hn : 0 < n) (hr : 0 < r) (j : Fin N) :
    0 < lengths j := by
  rw [← hSigned.core_period_length j false]
  apply List.length_pos_iff.mpr
  intro hnil
  exact (root_properties_of_pow_mem_relators n r hn hr (sideCoreRoots j false)
    (hSigned.core_relator j false)).1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hnil)

/-- Any two actual neighbour configurations of a fixed oriented side
differ by strictly fewer than 62 periods. The comparison charges differing
neighbours once, rather than comparing both corners with an initial word. -/
theorem rank_certification_signed_side_diameter
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (hn : 0 < n) (hr : 0 < r)
    (own : Bool) (j : Fin N) (T U : Finset (Fin N))
    (hT : T ⊆ Finset.univ.erase j) (hU : U ⊆ Finset.univ.erase j) :
    (signedOcc (if own then insert j T else T) j).2.1.length <
        (signedOcc (if own then insert j U else U) j).2.1.length + 62 * lengths j ∧
      (signedOcc (if own then insert j U else U) j).2.1.length <
        (signedOcc (if own then insert j T else T) j).2.1.length + 62 * lengths j := by
  classical
  let corner := fun V : Finset (Fin N) => if own then insert j V else V
  let body := fun V => (signedOcc (corner V) j).2.1
  have hface : ∀ V ⊆ Finset.univ.erase j, ∀ i ∈ Finset.univ.erase j \ V,
      (¬E j i → body (insert i V) = body V) ∧
      (body V).length < (body (insert i V)).length + 31 * lengths j ∧
      (body (insert i V)).length < (body V).length + 31 * lengths j := by
    intro V hV i hi
    have ht := rank_certification_signed_face_at_fixed_side hSigned own j V hV i hi
    refine ⟨?_, ht.length_lower_change, ht.length_upper_change⟩
    intro hnot
    exact (ht.noninteracting (fun he => hnot ((hE j i).mpr ((hE i j).mp he).symm))).1
  have hdegree := (linear_order_cover_graph_bounds E hE (Finset.univ.erase j)).2.2.2 j
  have hresult := finite_corner_word_change_bound (E j) (Finset.univ.erase j) body (lengths j)
    hface hdegree T U hT hU
  rcases hresult with heq | hbounds
  · have hpos := rank_certification_signed_period_length_pos hSigned hn hr j
    change (body T).length < (body U).length + 62 * lengths j ∧
      (body U).length < (body T).length + 62 * lengths j
    rw [heq]
    constructor <;> omega
  · exact hbounds

/-- The actual rational measures of both oriented profiles form a local
left/own/right cost table. Its denominator is proved positive, and the table
ignores a boundary bit exactly when that neighbour is absent. -/
theorem exists_rank_certification_signed_measure_table
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (hn : 0 < n) (hr : 0 < r) (j : Fin N) :
    0 < lengths j ∧ ∃ cost : Bool → Bool → Bool → ℚ,
      (∀ own T l r, T ⊆ Finset.univ.erase j →
        (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) →
        (∀ i, j ⋖ i → (i ∈ T ↔ r = true)) →
        ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) / (lengths j : ℚ) = cost l
            own r) ∧
      ((∀ i, ¬i ⋖ j) → ∀ own r, cost false own r = cost true own r) ∧
      ((∀ i, ¬j ⋖ i) → ∀ l own, cost l own false = cost l own true) := by
  classical
  let f := fun (own : Bool) (T : Finset (Fin N)) =>
    ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) / (lengths j : ℚ)
  have hlocal : ∀ own T, T ⊆ Finset.univ.erase j → f own T = f own (T.filter (E j)) := by
    intro own T hT
    have heq := (rank_certification_signed_side_locality hSigned hE own j T hT).1
    exact congrArg (fun w : List (Fin m × Bool) => (w.length : ℚ) / (lengths j : ℚ)) heq
  exact ⟨rank_certification_signed_period_length_pos hSigned hn hr j,
    exists_cover_neighbour_cost_table j E hE f hlocal⟩

end SignedCosts

end BurnsideX.Proof
