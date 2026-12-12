/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41NativeStaticSelection

/-! Identify the selected order-four rows in terms of literal occurrences.
No quotient choices remain in the complete-row filter. -/

@[expose] public section
namespace C173.Call41

open Call35 (Atom Row identityPairs rowValue scalarCov)
open Call32 (picksK4 fullMask)

/-- An unordered edge occurs in the original four-center row. -/
def originalEdge (r : Row (Fin 4)) (i j : Fin 4) : Prop :=
  Atom.pair .adjacency i j ∈ r ∨ Atom.pair .adjacency j i ∈ r

/-- Literal test for a row in the complete K4 class: no distinct identity
pair, no adjacency loop, and all six original edges present. -/
def literalK4 (r : Row (Fin 4)) : Prop :=
  (∀ i j, Atom.pair .identity i j ∈ r → i = j) ∧
  (∀ i, Atom.pair .adjacency i i ∉ r) ∧
  (∀ i j, i < j → originalEdge r i j)

private theorem hasEdge_original_eq
    (r : Row (Fin 4)) (h : ∀ i, seat r (by decide) i = i) (i j : Fin 4) :
    hasEdge r (by decide) i j ↔ originalEdge r i j := by
  unfold hasEdge originalEdge
  constructor
  · rintro ⟨k,l,hA,hs | hs⟩
    · rw [h k, h l] at hs
      rw [← hs.1, ← hs.2]
      exact Or.inl hA
    · rw [h k, h l] at hs
      rw [← hs.1, ← hs.2]
      exact Or.inr hA
  · intro hA
    rcases hA with hA | hA
    · exact ⟨i,j,hA,Or.inl ⟨h i,h j⟩⟩
    · exact ⟨j,i,hA,Or.inr ⟨h j,h i⟩⟩

private theorem mask_eq_full_iff (r : Row (Fin 4)) :
    rowMask r (by decide) = fullMask ↔ ∀ i j, i < j → hasEdge r (by decide) i j := by
  classical
  have hp : ∀ i j : Fin 4, i < j →
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide +kernel
  simp only [rowMask, fullMask, Prod.mk.injEq, decide_eq_true_eq]
  constructor
  · intro h i j hij
    rcases hp i j hij with h' | h' | h' | h' | h' | h' <;>
      obtain ⟨rfl,rfl⟩ := h'
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  · intro h
    exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide),
      h 0 3 (by decide),h 1 3 (by decide),h 2 3 (by decide)⟩

/-- An arbitrary row is selected by Call 32 precisely when it passes the
direct literal K4 test. The result also applies to generated Wick rows. -/
theorem picks_literalK4_iff (r : Row (Fin 4)) :
    picksK4 (literalClass r (by decide)) = true ↔ literalK4 r := by
  classical
  constructor
  · intro h
    have hloop : ¬hasLoop r (by decide) := by
      intro hl
      rw [literalClass, ite_eq_left hl] at h
      cases h
    have hmask : rowMask r (by decide) = fullMask := by
      rw [literalClass, ite_eq_right hloop] at h
      exact of_decide_eq_true h
    have hs : ∀ i, seat r (by decide) i = i := fun i ↦
      seat_identity_of_all_live r (by decide) (fullMask_all_live r (by decide) hmask) i
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      have he := (seat_eq_iff r (by decide) i j).2 (Quot.sound hij)
      rw [hs i, hs j] at he
      exact he
    · intro i hi
      exact hloop ⟨i,i,hi,rfl⟩
    · intro i j hij
      exact (hasEdge_original_eq r hs i j).1 ((mask_eq_full_iff r).1 hmask i j hij)
  · rintro ⟨hI,hN,hA⟩
    have hs : ∀ i, seat r (by decide) i = i := by
      intro i
      have hq := Classical.choose_spec (Quot.exists_rep (Quot.mk (identityPairs r) i))
      have he := congrArg (Quot.lift id hI) hq
      exact he
    have hloop : ¬hasLoop r (by decide) := by
      rintro ⟨i,j,hij,he⟩
      rw [hs i, hs j] at he
      exact hN j (he ▸ hij)
    rw [literalClass, ite_eq_right hloop]
    exact decide_eq_true ((mask_eq_full_iff r).2 (fun i j hij ↦
      (hasEdge_original_eq r hs i j).2 (hA i j hij)))

/-- The graph-selected sum has no hidden padding or representation weight:
it is the sum of the literal scalar weights over exactly the K4 rows. -/
theorem selected_eq_literalK4_filter {R : Type} [Lean.Grind.Field R]
    (rs : List (Row (Fin 4))) (m u b c : R) :
    Call32.selectedWeights (rs.map fun r ↦ (literalClass r (by decide), literalScale r (by decide) *
      rowValue (fun _ ↦ m) (scalarCov u b c) r)) =
      ((rs.filter (fun r ↦ @decide (literalK4 r) (Classical.propDecidable _))).map
        (rowValue (fun _ ↦ m) (scalarCov u b c))).sum := by
  classical
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [Call32.selectedWeights, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hk : literalK4 r
    · have hp := (picks_literalK4_iff r).2 hk
      have hloop : ¬hasLoop r (by decide) := by
        intro hl
        rw [literalClass, ite_eq_left hl] at hp
        cases hp
      have hmask : rowMask r (by decide) = fullMask := by
        rw [literalClass, ite_eq_right hloop] at hp
        exact of_decide_eq_true hp
      have hscale : literalScale (R := R) r (by decide) = 1 := by
        rw [literalScale, fullMask_padding_one r (by decide) hmask]
        have he := Lean.Grind.Field.mul_inv_cancel (α := R)
          (Ne.symm Lean.Grind.Field.zero_ne_one)
        rw [Lean.Grind.Semiring.one_mul] at he
        exact he
      simp only [hk, hp, decide_true, List.filter_cons, ↓reduceIte, List.map_cons,
        List.sum_cons, hscale, Lean.Grind.Semiring.one_mul, ih]
    · have hp : picksK4 (literalClass r (by decide)) = false :=
        Bool.eq_false_iff.2 (fun ht ↦ hk ((picks_literalK4_iff r).1 ht))
      simp only [hk, hp, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte, ih]
      grind

/-- Order four is exactly 192 times the scalar sum over the literal generated
K4 rows, with all lower orders separately known equal. -/
theorem staticWickNative_four_literalK4 {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (m u b c : R) :
    Call35.staticWickNative Call05.rookAdj 4 m u b c -
      Call35.staticWickNative Call05.shrikhandeAdj 4 m u b c =
      192 * (((Call35.coloredRows (Call35.quarticCenters 4).length (Call35.quarticCenters 4)).filter
        (fun r ↦ @decide (literalK4 r) (Classical.propDecidable _))).map
        (rowValue (fun _ ↦ m) (scalarCov u b c))).sum := by
  rw [staticWickNative_literal_selection 4 (by decide), selected_eq_literalK4_filter]

end C173.Call41
