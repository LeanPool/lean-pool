/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Common

/-!
# Functional dependencies and normalisation

A table is a type of rows `R` with attributes, functions out of `R`. The functional dependency
`X → Y` holds when two rows with the same `X` have the same `Y` (`Holds`). It is Mathlib's
`Function.FactorsThrough Y X` (`holds_iff_factorsThrough`).

* `exists_normalization_iff_holds`: the values of `Y` come from a separate table keyed injectively
  by `X`, with every entry used, exactly when `X → Y` holds. The separate table is determined up
  to a unique key-preserving bijection (`exists_equiv_range`).
* `check_iff`: `check` decides the dependency on a finite list of rows.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}

/-- The functional dependency `X → Y` on the rows `R`: rows with the same `X` have the same
`Y`. -/
def Holds (X : R → A) (Y : R → B) : Prop :=
  ∀ r s, X r = X s → Y r = Y s

theorem holds_iff_factorsThrough (X : R → A) (Y : R → B) :
    Holds X Y ↔ Function.FactorsThrough Y X :=
  ⟨fun h _ _ hrs ↦ h _ _ hrs, fun h _ _ hrs ↦ h hrs⟩

theorem holds_iff_exists_comp [Nonempty B] (X : R → A) (Y : R → B) :
    Holds X Y ↔ ∃ f : A → B, Y = f ∘ X := by
  rw [holds_iff_factorsThrough]
  exact Function.factorsThrough_iff Y

/-- A key determines every attribute. -/
theorem holds_of_injective {X : R → A} (hX : Function.Injective X) (Y : R → B) : Holds X Y :=
  fun _ _ h ↦ congrArg Y (hX h)

/-- **Lossless normalisation.** The values of `Y` come from a separate table `M`, keyed by an
injective `desig` with every entry used, exactly when `X → Y` holds. -/
theorem exists_normalization_iff (X : R → A) (Y : R → B) :
    (∃ (M : Type v) (key : R → M) (desig : M → A) (val : M → B),
        Function.Injective desig ∧ Function.Surjective key ∧
        (∀ r, desig (key r) = X r) ∧ ∀ r, val (key r) = Y r) ↔
      ∀ r s, X r = X s → Y r = Y s := by
  constructor
  · rintro ⟨M, key, desig, val, hinj, -, hd, hv⟩ r s h
    rw [← hv, ← hv, hinj ((hd r).trans (h.trans (hd s).symm))]
  · intro h
    refine ⟨Set.range X, fun r ↦ ⟨X r, r, rfl⟩, Subtype.val,
      fun m ↦ Y (Classical.choose m.2), Subtype.val_injective, ?_, fun _ ↦ rfl, fun r ↦ ?_⟩
    · rintro ⟨_, r, rfl⟩
      exact ⟨r, rfl⟩
    · exact h _ _ (Classical.choose_spec (⟨X r, r, rfl⟩ : Set.range X).2)

/-- The same statement with `Holds`. -/
theorem exists_normalization_iff_holds (X : R → A) (Y : R → B) :
    (∃ (M : Type v) (key : R → M) (desig : M → A) (val : M → B),
        Function.Injective desig ∧ Function.Surjective key ∧
        (∀ r, desig (key r) = X r) ∧ ∀ r, val (key r) = Y r) ↔ Holds X Y :=
  exists_normalization_iff X Y

/-- **The separate table is unique.** With an injective `desig` and every entry used, the
entries are in bijection with the values of the key that occur. -/
theorem exists_equiv_range {M : Type*} (key : R → M) (desig : M → A)
    (hinj : Function.Injective desig) (hsurj : Function.Surjective key) :
    ∃ e : M ≃ Set.range (fun r ↦ desig (key r)), ∀ m, (e m : A) = desig m := by
  have hmem : ∀ m, desig m ∈ Set.range (fun r ↦ desig (key r)) := fun m ↦ by
    obtain ⟨r, rfl⟩ := hsurj m
    exact ⟨r, rfl⟩
  refine ⟨Equiv.ofBijective (fun m ↦ ⟨desig m, hmem m⟩) ⟨fun m m' h ↦ hinj ?_, ?_⟩,
    fun _ ↦ rfl⟩
  · exact congrArg Subtype.val h
  · rintro ⟨_, r, rfl⟩
    exact ⟨key r, rfl⟩

/-! ## The check as an algorithm -/

/-- The dependency from the first to the second component, checked on a finite list of rows by
comparing every pair. -/
def check {K V : Type*} [DecidableEq K] [DecidableEq V] (rows : List (K × V)) : Bool :=
  rows.all fun p ↦ rows.all fun q ↦ !(p.1 == q.1) || p.2 == q.2

theorem check_iff {K V : Type*} [DecidableEq K] [DecidableEq V] (rows : List (K × V)) :
    check rows = true ↔ ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2 := by
  simp [check, imp_iff_not_or]

end LeanPool.RelationalDependencies
