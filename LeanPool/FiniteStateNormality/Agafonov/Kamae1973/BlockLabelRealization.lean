/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Realizing finite count tables by labels

A finite observed fiber can be partitioned into prescribed label classes whenever
those class sizes sum to the fiber cardinality. This is the finite assignment
step in the proof of Kamae (1973), Theorem 3, finite painting lemma 12.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

private noncomputable def fiberSlotEquiv
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (v : V) :
    {i : I // observed i = v} ≃ Σ u : U, Fin (count u v) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    simpa using (hcount v).symm)

private noncomputable def assignedLabel
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (i : I) : U :=
  (fiberSlotEquiv observed count hcount (observed i) ⟨i, rfl⟩).1

private theorem assignedLabel_on_fiber
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (v : V) (i : {j : I // observed j = v}) :
    assignedLabel observed count hcount i.val =
      (fiberSlotEquiv observed count hcount v i).1 := by
  rcases i with ⟨i, rfl⟩
  rfl

private noncomputable def labelObservedFiberEquiv
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (u : U) (v : V) :
    {i : I // assignedLabel observed count hcount i = u ∧ observed i = v} ≃
      {i : {j : I // observed j = v} //
        assignedLabel observed count hcount i.val = u} where
  toFun i := ⟨⟨i.val, i.property.2⟩, i.property.1⟩
  invFun i := ⟨i.val.val, i.property, i.val.property⟩
  left_inv i := by
    apply Subtype.ext
    rfl
  right_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

private noncomputable def labelFiberPredicateEquiv
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (u : U) (v : V) :
    {i : {j : I // observed j = v} //
        assignedLabel observed count hcount i.val = u} ≃
      {i : {j : I // observed j = v} //
        (fiberSlotEquiv observed count hcount v i).1 = u} :=
  Equiv.subtypeEquivRight fun i => by
    rw [assignedLabel_on_fiber observed count hcount v i]

private noncomputable def slotFiberCountEquiv
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (u : U) (v : V) :
    {i : {j : I // observed j = v} //
        (fiberSlotEquiv observed count hcount v i).1 = u} ≃
      Fin (count u v) :=
  ((fiberSlotEquiv observed count hcount v).subtypeEquiv
    (p := fun i => (fiberSlotEquiv observed count hcount v i).1 = u)
    (q := fun s => s.1 = u)
    (fun _ => Iff.rfl)).trans
    (Equiv.sigmaSubtype u)

private noncomputable def labeledCountEquiv
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v})
    (u : U) (v : V) :
    {i : I // assignedLabel observed count hcount i = u ∧ observed i = v} ≃
      Fin (count u v) :=
  (labelObservedFiberEquiv observed count hcount u v).trans
    ((labelFiberPredicateEquiv observed count hcount u v).trans
      (slotFiberCountEquiv observed count hcount u v))

/-- If prescribed label counts sum to the size of every observed fiber, then
there is a labeling realizing all counts exactly. This is the finite assignment
in Kamae (1973), Theorem 3, finite painting lemma 12. -/
theorem exists_labeling_with_counts
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq U] [DecidableEq V]
    (observed : I → V) (count : U → V → ℕ)
    (hcount : ∀ v,
      ∑ u, count u v = Fintype.card {i : I // observed i = v}) :
    ∃ label : I → U,
      ∀ u v,
        Fintype.card {i : I // label i = u ∧ observed i = v} =
          count u v := by
  refine ⟨assignedLabel observed count hcount, ?_⟩
  intro u v
  simpa using Fintype.card_congr
    (labeledCountEquiv observed count hcount u v)

end

end Agafonov.Kamae1973
