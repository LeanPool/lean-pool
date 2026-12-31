/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.AtomCode
public import Mathlib.Data.Finset.Sort

/-! # Family code -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {M : Model K.τ} (hM : K.Mem M)

/-- The atomic diagrams of the hulls of all nonempty subsets of an `n`-tuple, together with
the equalities between names drawn from different hulls. Those cross-equalities are the
atomic formulas that mention entries of more than one enumeration. -/
@[ext]
structure FamilyCode (K : AbstractElementaryClass.{u}) (n : ℕ) where
  /-- The atomic code of the enumerated hull over a nonempty subset of the named tuple. -/
  code : {t : Finset (Fin n) // t.Nonempty} → AtomCode K
  /-- The relation identifying elements named by two different hull enumerations. -/
  link : (t u : {s : Finset (Fin n) // s.Nonempty}) → Enum K → Enum K → Prop

variable {n : ℕ} (base : Fin n → M.carrier)


theorem displayed_covered (t : {s : Finset (Fin n) // s.Nonempty}) {i : Fin n}
    (hi : i ∈ t.val) : base i ∈ (subHull hM base t).1 := by
  rw [subHull_eq hM base t]
  exact Or.inl ⟨i, hi, rfl⟩

/-- A preimage, in the hull, of each displayed element. -/
noncomputable def subsetPreimage (t : {s : Finset (Fin n) // s.Nonempty})
    (i : Fin t.val.card) : (subModel hM base t).carrier :=
  Classical.choose (subIncl_covers hM base t
    (displayed_covered hM base t (Finset.orderEmbOfFin_mem t.val rfl i)))

theorem subsetPreimage_spec (t : {s : Finset (Fin n) // s.Nonempty}) (i : Fin t.val.card) :
    subIncl hM base t (subsetPreimage hM base t i) = base (t.val.orderEmbOfFin rfl i) :=
  Classical.choose_spec (subIncl_covers hM base t
    (displayed_covered hM base t (Finset.orderEmbOfFin_mem t.val rfl i)))

theorem subsetPreimage_injective (hbase : Function.Injective base)
    (t : {s : Finset (Fin n) // s.Nonempty}) :
    Function.Injective (subsetPreimage hM base t) := by
  intro i j hij
  apply (t.val.orderEmbOfFin rfl).injective
  apply hbase
  rw [← subsetPreimage_spec hM base t i, ← subsetPreimage_spec hM base t j, hij]

theorem subModel_nonempty (t : {s : Finset (Fin n) // s.Nonempty}) :
    Nonempty (subModel hM base t).carrier :=
  ⟨subsetPreimage hM base t ⟨0, Finset.card_pos.mpr t.property⟩⟩

/-- The hull of a nonempty subset, enumerated so that the first names are its displayed
elements. -/
noncomputable def subsetEnumerated (hbase : Function.Injective base)
    (t : {s : Finset (Fin n) // s.Nonempty}) :
    Enumerated K :=
  let seed := subsetPreimage hM base t
  let hseed := subsetPreimage_injective hM base hbase t
  let hcard := subModel_card hM base t
  haveI : Nonempty (subModel hM base t).carrier := subModel_nonempty hM base t
  { model := subModel hM base t
    enum := enumOf (n := t.val.card) hcard seed hseed
    surj := enumOf_surjective (n := t.val.card) hcard seed hseed }

/-- The color of an `n`-tuple is the diagram of every nonempty subtuple, with names from
different subtuples identified when they name the same element of `M`. -/
noncomputable def readFamily (hbase : Function.Injective base) : FamilyCode K n where
  code t := AtomCode.read (subsetEnumerated hM base hbase t)
  link t u η ζ :=
    subIncl hM base t ((subsetEnumerated hM base hbase t).enum η) =
      subIncl hM base u ((subsetEnumerated hM base hbase u).enum ζ)

end
end AEC
