/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.FlagBase
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Counting distinct annihilating labels

Restriction to a complement bounds the label set. Translation gives a disjoint
copy when the labels evaluate to one on the all-one word.
-/

@[expose] public section

namespace Flag48
open LeanPool.ColumnGeometry LeanPool.ColumnGeometry.Sharp Finset Module

noncomputable section

open scoped Classical in
/-- Evaluation of a word at a position as a linear functional. -/
def col (V : Code) (i : Position) : Dual K V where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- Distinct ambient labels obtained from the blank positions of a subcode. -/
def labels (V U : Code) := (blank U).image (col V)

open scoped Classical in
lemma annihilate {U V : Code} {l : Dual K V} (h : l ∈ labels V U)
    (x : V) (hx : x.val ∈ U) : l x = 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hi).2 ⟨x, hx⟩

open scoped Classical in
lemma cap {U V : Code} (sub : U ≤ V) (S : Finset (Dual K V))
    (van : ∀ l ∈ S, ∀ x : V, x.val ∈ U → l x = 0) :
    S.card ≤ 2 ^ (finrank (ZMod 2) V - finrank (ZMod 2) U) := by
  obtain ⟨W, t⟩ := (U.submoduleOf V).exists_isCompl
  have d := Submodule.finrank_add_eq_of_isCompl t
  have h := (Submodule.submoduleOfEquivOfLe sub).finrank_eq
  have n : finrank (ZMod 2) W = finrank (ZMod 2) V - finrank (ZMod 2) U := by omega
  let : Free K W := Free.of_divisionRing K W
  let b := Module.finBasis K W
  let f : S → (Fin (finrank (ZMod 2) W) → K) := fun l i => l.val (b i).val
  have inj : Function.Injective f := by
    intro a c e
    have ew : a.val.domRestrict W = c.val.domRestrict W :=
      b.ext (fun i => congrFun e i)
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have z : x ∈ U.submoduleOf V ⊔ W := by rw [t.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp z
    rw [map_add, map_add, van _ a.property u hu, van _ c.property u hu]
    exact congrArg (0 + ·) (DFunLike.congr_fun ew ⟨w, hw⟩)
  have q := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, n, ZMod.card] at q
  exact q

open scoped Classical in
lemma oneD : (1 : Word) ∈ D :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

open scoped Classical in
lemma dimD : finrank (ZMod 2) D ≤ 9 := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span K {(1 : Word)})
  have ne : (1 : Word) ≠ 0 := fun t => one_ne_zero (α := K) (congrFun t 0)
  rw [finrank_span_singleton ne, show finrank (ZMod 2) C = 8 from spec.1] at a
  unfold D
  exact (Nat.le_add_right _ _).trans a.le

open scoped Classical in
/-- The all-one word in the extended code. -/
def unit : D := ⟨1, oneD⟩

open scoped Classical in
lemma one_eval {U : Code} {l : Dual K D} (h : l ∈ labels D U) : l unit = 1 := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp h
  rfl

open scoped Classical in
lemma capD {U : Code} (sub : U ≤ D) (S : Finset (Dual K D))
    (van : ∀ l ∈ S, ∀ x : D, x.val ∈ U → l x = 0)
    (one : ∀ l ∈ S, l unit = 1) :
    2 * S.card ≤ 2 ^ (9 - finrank (ZMod 2) U) := by
  by_cases p : S.Nonempty
  · obtain ⟨a, ha⟩ := p
    let T := S.image (fun l => a + l)
    have d : Disjoint S T := by
      apply disjoint_left.mpr
      intro l hl e
      obtain ⟨m, hm, rfl⟩ := mem_image.mp e
      have t := one _ hl
      rw [LinearMap.add_apply, one a ha, one m hm] at t
      exact (by decide : (1 : K) + 1 ≠ 1) t
    have q : T.card = S.card := card_image_of_injective _ (fun _ _ => add_left_cancel)
    rw [two_mul, ← show (S ∪ T).card = S.card + S.card from
      (card_union_of_disjoint d).trans (by rw [q])]
    apply le_trans (cap sub _ ?_) (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right dimD _))
    intro l hl x hx
    rcases mem_union.mp hl with h | h
    · exact van l h x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    rw [LinearMap.add_apply, van a ha x hx, van m hm x hx, add_zero]
  · simp [not_nonempty_iff_eq_empty.mp p]

end

end Flag48
