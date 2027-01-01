/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Enumerate

/-! The executable pair order and bounded leaf compositions are exactly
those required by Definition 3.1. -/

@[expose] public section

namespace EN.Certificate

local notation "pairIndex" => LabelledPattern.pairIndex

/-- The pair array is in the order of the bit encoding. -/
theorem pairs_spec (n : Fin 6) :
    (pairs (n.val + 2)).size = (n.val + 2).choose 2 ∧
      ∀ (i j : Fin (n.val + 2)), i < j →
        (pairs (n.val + 2))[pairIndex i j]? = some (i.val, j.val) := by
  revert n
  decide +kernel

/-- Every entry in the array equals its decoded sorted pair. -/
theorem pair_index_of_lookup (n : Fin 6) (k : Fin ((n.val + 2).choose 2)) :
    ∃ i j : Fin (n.val + 2), i < j ∧ pairIndex i j = k.val ∧
      (pairs (n.val + 2))[k.val]? = some (i.val, j.val) := by
  obtain ⟨⟨⟨i, j⟩, ho⟩, hk⟩ := pairIndex_surj_small n k
  exact ⟨i, j, ho, hk, hk ▸ (pairs_spec n).2 i j ho⟩

/-- The lists of unordered vertex pairs indexed by active size. -/
def pairTables : Array (Array (Nat × Nat)) :=
  Array.ofFn fun n : Fin 6 => pairs (n.val + 2)

/-- Read the unordered pairs for the requested active size. -/
def pairsAt (n : Fin 6) : Array (Nat × Nat) :=
  pairTables[n.val]'(by simp [pairTables])

private theorem pairsAt_eq (n : Fin 6) : pairsAt n = pairs (n.val + 2) := by
  change (Array.ofFn (fun k : Fin 6 => pairs (k.val + 2)))[n.val]'(by simp) = _
  exact Array.getElem_ofFn _

/-- Read the encoded adjacency bit for the selected pair of positions. -/
def lookupBit (n : Fin 6) (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (b : Fin ((n.val + 2).choose 2)) : Bool :=
  match (pairsAt n)[b.val]? with
  | some (i, j) =>
    if hi : i < n.val + 2 then
      if hj : j < n.val + 2 then adj ⟨i, hi⟩ ⟨j, hj⟩ else false
    else false
  | none => false

private theorem lookupBit_eq (n : Fin 6) (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (b : Fin ((n.val + 2).choose 2)) : lookupBit n adj b = Stability.labeledBit adj b := by
  obtain ⟨i, j, horder, hindex, hp⟩ := pair_index_of_lookup n b
  have horig : lookupBit n adj b = adj i j := by
    simp [lookupBit, pairsAt_eq, hp, i.isLt, j.isLt]
  rw [horig]
  apply Bool.eq_iff_iff.mpr
  simp only [Stability.labeledBit, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(i, j), horder⟩, hindex, h⟩
  · rintro ⟨p, hkey, h⟩
    have he : p = ⟨(i, j), horder⟩ :=
      (Stability.pairIndex_spec_small n).2 (hkey.trans hindex.symm)
    simpa [he] using h

/-- Encode adjacencies by direct lookup of the sorted pair for each bit. -/
def encodeMaskFast (n : Fin 6) (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool) :
    Fin (2 ^ ((n.val + 2).choose 2)) :=
  ⟨Stability.packBits _ (lookupBit n adj), Stability.packBits_lt _ _⟩

theorem encodeMaskFast_eq (n : Fin 6) (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool) :
    encodeMaskFast n adj = Stability.encodeMask adj := by
  apply Fin.ext
  exact congrArg (Stability.packBits _) (funext (lookupBit_eq n adj))

/-- The executable leaf cases enumerate precisely the bounded compositions,
including the tuple with no inactive leaves. -/
theorem mem_leafVectors_iff {n budget : Nat} {xs : List Nat} :
    xs ∈ leafVectors n budget ↔ xs.length = n ∧ xs.sum ≤ budget := by
  induction n generalizing budget xs with
  | zero =>
    cases xs <;> simp [leafVectors]
  | succ n ih =>
    cases xs with
    | nil => simp [leafVectors]
    | cons head tail =>
      simp only [leafVectors, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.sum_cons]
      constructor
      · rintro ⟨v, hv, ys, hys, rfl, rfl⟩
        obtain ⟨hl, hs⟩ := ih.mp hys
        exact ⟨hl, by omega⟩
      · rintro ⟨hl, hs⟩
        exact ⟨head, by omega, tail, ih.mpr ⟨hl, by omega⟩, rfl, rfl⟩

end EN.Certificate
