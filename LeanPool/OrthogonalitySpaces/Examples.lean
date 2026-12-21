/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Fintype.Powerset
public import LeanPool.OrthogonalitySpaces.ClosedSets

/-!
# Two orthogonality spaces on four points

* `pathSpace`: the path `0 - 1 - 2 - 3`, two points being orthogonal when they are
  neighbours. Its closed sets are `∅, {1}, {2}, {0, 2}, {1, 3}` and the whole set
  (`closedFinsets_pathSpace`): the hexagon `O6`. It is not orthomodular
  (`not_isOrthomodular_pathSpace`): `{1} ≤ {1, 3}`, but `{1}^⊥ ∩ {1, 3} = ∅`.
* `pairsSpace`: `0 ⊥ 1` and `2 ⊥ 3` only. Its closed sets are `∅, {0}, {1}, {2}, {3}` and the
  whole set (`closedFinsets_pairsSpace`): the lattice `MO2`. It is orthomodular
  (`isOrthomodular_pairsSpace`) but not distributive (`not_distrib_pairsSpace`), so its
  ortholattice of closed sets is not a Boolean algebra.

The computations are done on finsets, through `perpFinset` and `closureFinset`, and decided.
-/

@[expose] public section

namespace LeanPool.OrthogonalitySpaces

open CompleteOrtholattice

namespace OrthogonalitySpace

section Finite

variable {E : Type*} [Fintype E] (S : OrthogonalitySpace E) [DecidableRel S.Orth]

/-- The orthogonal of a finset. -/
def perpFinset (A : Finset E) : Finset E := Finset.univ.filter fun x => ∀ y ∈ A, S.Orth x y

/-- The closure of a finset. -/
def closureFinset (A : Finset E) : Finset E := S.perpFinset (S.perpFinset A)

variable {S}

lemma coe_perpFinset (A : Finset E) : (S.perpFinset A : Set E) = S.perp A := by
  ext x
  simp [perpFinset, mem_perp]

lemma coe_closureFinset (A : Finset E) : (S.closureFinset A : Set E) = S.closure A := by
  rw [closureFinset, coe_perpFinset, coe_perpFinset, OrthogonalitySpace.closure]

variable (S) in
/-- The closed set of a closed finset. -/
def ofFinset (A : Finset E) (h : S.closureFinset A = A) : S.ClosedSet :=
  ⟨A, show S.closure (A : Set E) = A by rw [← coe_closureFinset, h]⟩

lemma val_ofFinset (A : Finset E) (h : S.closureFinset A = A) :
    (S.ofFinset A h).val = A := rfl

/-- The finset of a closed set. -/
noncomputable def toFinset (A : S.ClosedSet) : Finset E := by
  classical exact Finset.univ.filter (· ∈ A.val)

omit [DecidableRel S.Orth] in
lemma coe_toFinset (A : S.ClosedSet) : (toFinset A : Set E) = A.val := by
  ext x
  simp [toFinset]

lemma closureFinset_toFinset (A : S.ClosedSet) : S.closureFinset (toFinset A) = toFinset A := by
  apply Finset.coe_injective
  rw [coe_closureFinset, coe_toFinset, ClosedSet.closure_val]

variable [DecidableEq E]

lemma val_sup_orth_inf (b c : S.ClosedSet) :
    (b ⊔ (orth b ⊓ c)).val =
      S.closureFinset (toFinset b ∪ (S.perpFinset (toFinset b) ∩ toFinset c)) := by
  rw [ClosedSet.sup_val, ClosedSet.inf_val, ClosedSet.orth_val, coe_closureFinset]
  push_cast
  rw [coe_perpFinset, coe_toFinset, coe_toFinset]

/-- The orthomodular law for the closed sets, decided on finsets. -/
lemma isOrthomodular_of_finset
    (h : ∀ b c : Finset E, S.closureFinset b = b → S.closureFinset c = c → b ⊆ c →
      S.closureFinset (b ∪ (S.perpFinset b ∩ c)) = c) :
    IsOrthomodular S.ClosedSet := fun b c hbc => by
  apply Subtype.ext
  rw [val_sup_orth_inf, h _ _ (closureFinset_toFinset b) (closureFinset_toFinset c)
    (Finset.coe_subset.1 (by rw [coe_toFinset, coe_toFinset]; exact hbc)), coe_toFinset]

end Finite

/-! ### The path on four points -/

/-- Neighbours on the path `0 - 1 - 2 - 3`. -/
def PathRel (x y : Fin 4) : Prop := x.val + 1 = y.val ∨ y.val + 1 = x.val

instance : DecidableRel PathRel := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The orthogonality space of the path `0 - 1 - 2 - 3`. -/
def pathSpace : OrthogonalitySpace (Fin 4) :=
  ofIrreflexive PathRel (fun h => h.symm) (fun x h => by rcases h with h | h <;> omega)

instance : DecidableRel pathSpace.Orth := fun _ _ => inferInstanceAs (Decidable (PathRel _ _))

/-- The closed sets of the path: `∅, {1}, {2}, {0, 2}, {1, 3}` and the whole set, the
hexagon. -/
theorem closedFinsets_pathSpace :
    Finset.univ.filter (fun A : Finset (Fin 4) => pathSpace.closureFinset A = A) =
      {∅, {1}, {2}, {0, 2}, {1, 3}, Finset.univ} := by
  decide

/-- **The hexagon is not orthomodular.** In the closed sets of the path, `{1} ≤ {1, 3}` but
`{1} ⊔ ({1}^⊥ ⊓ {1, 3}) = {1}`. -/
theorem not_isOrthomodular_pathSpace : ¬ IsOrthomodular pathSpace.ClosedSet := by
  intro h
  have hb : pathSpace.closureFinset {1} = {1} := by decide
  have hc : pathSpace.closureFinset {1, 3} = {1, 3} := by decide
  have hbc : pathSpace.ofFinset {1} hb ≤ pathSpace.ofFinset {1, 3} hc := by
    rw [ClosedSet.le_iff_subset, val_ofFinset, val_ofFinset]
    exact Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (by simp))
  have key := congrArg Subtype.val (h _ _ hbc)
  rw [val_sup_orth_inf] at key
  have hb' : toFinset (pathSpace.ofFinset {1} hb) = {1} :=
    Finset.coe_injective (coe_toFinset _)
  have hc' : toFinset (pathSpace.ofFinset {1, 3} hc) = {1, 3} :=
    Finset.coe_injective (coe_toFinset _)
  rw [hb', hc'] at key
  have hval : pathSpace.closureFinset ({1} ∪ (pathSpace.perpFinset {1} ∩ {1, 3})) = {1} := by
    decide
  rw [hval] at key
  exact absurd (Finset.coe_injective key) (by decide)

/-! ### Two orthogonal pairs -/

/-- `0 ⊥ 1` and `2 ⊥ 3`, and nothing else. -/
def PairsRel (x y : Fin 4) : Prop := x.val / 2 = y.val / 2 ∧ x ≠ y

instance : DecidableRel PairsRel := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The orthogonality space of two orthogonal pairs. -/
def pairsSpace : OrthogonalitySpace (Fin 4) :=
  ofIrreflexive PairsRel (fun h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.2 rfl)

instance : DecidableRel pairsSpace.Orth := fun _ _ => inferInstanceAs (Decidable (PairsRel _ _))

/-- The closed sets of two orthogonal pairs: `∅`, the four points and the whole set, the
lattice `MO2`. -/
theorem closedFinsets_pairsSpace :
    Finset.univ.filter (fun A : Finset (Fin 4) => pairsSpace.closureFinset A = A) =
      {∅, {0}, {1}, {2}, {3}, Finset.univ} := by
  decide

/-- **`MO2` is orthomodular.** -/
theorem isOrthomodular_pairsSpace : IsOrthomodular pairsSpace.ClosedSet :=
  isOrthomodular_of_finset (by decide)

/-- **`MO2` is not distributive**: `{0} ⊓ ({2} ⊔ {3}) = {0}`, while
`({0} ⊓ {2}) ⊔ ({0} ⊓ {3}) = ∅`. -/
theorem not_distrib_pairsSpace :
    ¬ ∀ x y z : pairsSpace.ClosedSet, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  intro h
  have h0 : pairsSpace.closureFinset {0} = {0} := by decide
  have h2 : pairsSpace.closureFinset {2} = {2} := by decide
  have h3 : pairsSpace.closureFinset {3} = {3} := by decide
  have key := congrArg Subtype.val
    (h (pairsSpace.ofFinset {0} h0) (pairsSpace.ofFinset {2} h2) (pairsSpace.ofFinset {3} h3))
  simp only [ClosedSet.sup_val, ClosedSet.inf_val, val_ofFinset, ← Finset.coe_union,
    ← Finset.coe_inter, ← coe_closureFinset] at key
  exact absurd (Finset.coe_injective key) (by decide)

end OrthogonalitySpace

end LeanPool.OrthogonalitySpaces
