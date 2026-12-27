/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Latin squares, left and right division, and isotopy

A Latin square on `α` is a table `α → α → α` whose rows and columns are bijections. The file has the
left and right divisions, the product of two squares, and isotopy: a change of the rows, of the
columns and of the symbols.

Adapted from `PaperLib/Combinatorics/LatinSquare/Basic.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

@[expose] public section

namespace EulerOfficers

section ArrayPredicates

/-- An array `R : ι → α → β` is a Latin rectangle when every row `R i` is injective and every
column `fun i ↦ R i a` is injective. -/
def IsLatinRectangle {ι α β : Type*} (R : ι → α → β) : Prop :=
  (∀ i, Function.Injective (R i)) ∧ ∀ a, Function.Injective (fun i ↦ R i a)

/-- Characterization of `IsLatinRectangle` by injectivity of every row and every column. -/
@[simp, grind =]
lemma isLatinRectangle_iff {ι α β : Type*} {R : ι → α → β} :
    IsLatinRectangle R ↔
      (∀ i, Function.Injective (R i)) ∧ ∀ a, Function.Injective (fun i ↦ R i a) :=
  Iff.rfl

/-- A binary table `L : α → α → α` is a Latin square when every row `L i` and every column
`fun i ↦ L i j` is a bijection on `α`. -/
def IsLatinSquare {α : Type*} (L : α → α → α) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i ↦ L i j)

/-- Characterization of `IsLatinSquare` by bijectivity of every row and every column. -/
@[simp, grind =]
lemma isLatinSquare_iff {α : Type*} {L : α → α → α} :
    IsLatinSquare L ↔
      (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i ↦ L i j) :=
  Iff.rfl

end ArrayPredicates

/-! ### Bundled `LatinSquare` -/

/-- A bundled Latin square on a carrier `α`, equivalently a quasigroup multiplication table on `α`
whose rows and columns are all bijections. -/
structure LatinSquare (α : Type*) where
  /-- The underlying binary table `α → α → α`. -/
  toFun : α → α → α
  /-- Every row `j ↦ toFun i j` is a bijection on `α`. -/
  row_bijective : ∀ i : α, Function.Bijective (toFun i)
  /-- Every column `i ↦ toFun i j` is a bijection on `α`. -/
  col_bijective : ∀ j : α, Function.Bijective (fun i ↦ toFun i j)

namespace LatinSquare

section Basic

variable {α : Type*}

/-- Coercion of a bundled `LatinSquare α` to its underlying binary function `α → α → α`. -/
instance instCoeFun : CoeFun (LatinSquare α) (fun _ ↦ α → α → α) := ⟨LatinSquare.toFun⟩

/-- Two Latin squares are equal if and only if they agree at every row and column entry. -/
@[ext] lemma ext {L₁ L₂ : LatinSquare α} (h : ∀ i j, L₁ i j = L₂ i j) : L₁ = L₂ := by
  cases L₁; cases L₂; congr; ext i j; exact h i j

/-- Evaluating a bundled `LatinSquare` built from `f` returns `f i j`. -/
@[simp] lemma mk_apply (f : α → α → α) (hrow : ∀ i, Function.Bijective (f i))
    (hcol : ∀ j, Function.Bijective (fun i ↦ f i j)) (i j : α) :
    (⟨f, hrow, hcol⟩ : LatinSquare α) i j = f i j := rfl

/-- Every row of a bundled `LatinSquare` is injective. -/
theorem row_injective (L : LatinSquare α) (i : α) : Function.Injective (L i) :=
  (L.row_bijective i).injective

/-- Every column of a bundled `LatinSquare` is injective. -/
theorem col_injective (L : LatinSquare α) (j : α) : Function.Injective (fun i ↦ L i j) :=
  (L.col_bijective j).injective

/-! ### Row and column permutations and quasigroup divisions -/

/-- The `i`-th row of `L` packaged as a permutation of `α`. -/
noncomputable def rowEquiv (L : LatinSquare α) (i : α) : Equiv.Perm α :=
  Equiv.ofBijective (L i) (L.row_bijective i)

/-- Evaluating `L.rowEquiv i` at `j` returns the entry `L i j`. -/
@[simp, grind =] lemma rowEquiv_apply (L : LatinSquare α) (i j : α) : L.rowEquiv i j = L i j := rfl

/-- The `j`-th column of `L` packaged as a permutation of `α`. -/
noncomputable def colEquiv (L : LatinSquare α) (j : α) : Equiv.Perm α :=
  Equiv.ofBijective (fun i ↦ L i j) (L.col_bijective j)

/-- Left quasigroup division `i \ z`: the unique column `j` satisfying `L i j = z`. -/
noncomputable def ldiv (L : LatinSquare α) (i z : α) : α :=
  (L.rowEquiv i).symm z

/-- Right-inverse quasigroup cancellation law `L i (L.ldiv i z) = z` for left division. -/
@[simp, grind =] lemma apply_ldiv (L : LatinSquare α) (i z : α) : L i (L.ldiv i z) = z :=
  (L.rowEquiv i).apply_symm_apply z

/-- Left-inverse quasigroup cancellation law `L.ldiv i (L i j) = j` for left division. -/
@[simp, grind =] lemma ldiv_apply (L : LatinSquare α) (i j : α) : L.ldiv i (L i j) = j :=
  (L.rowEquiv i).symm_apply_apply j

/-- Left division `L.ldiv i z = j` holds if and only if `L i j = z`. -/
lemma ldiv_eq_iff {L : LatinSquare α} {i z j : α} : L.ldiv i z = j ↔ L i j = z :=
  ⟨fun h ↦ h ▸ L.apply_ldiv i z, fun h ↦ h ▸ L.ldiv_apply i j⟩

/-- Left division in a fixed row `i` is a bijection on `α`. -/
theorem ldiv_bijective (L : LatinSquare α) (i : α) : Function.Bijective (L.ldiv i) :=
  (L.rowEquiv i).symm.bijective

/-- Right quasigroup division `z / j`: the unique row `i` satisfying `L i j = z`. -/
noncomputable def rdiv (L : LatinSquare α) (z j : α) : α :=
  (L.colEquiv j).symm z

/-- Right-inverse quasigroup cancellation law `L (L.rdiv z j) j = z` for right division. -/
@[simp, grind =] lemma apply_rdiv (L : LatinSquare α) (z j : α) : L (L.rdiv z j) j = z :=
  (L.colEquiv j).apply_symm_apply z

/-- Left-inverse quasigroup cancellation law `L.rdiv (L i j) j = i` for right division. -/
@[simp, grind =] lemma rdiv_apply (L : LatinSquare α) (i j : α) : L.rdiv (L i j) j = i :=
  (L.colEquiv j).symm_apply_apply i

/-- Right division `L.rdiv z j = i` holds if and only if `L i j = z`. -/
lemma rdiv_eq_iff {L : LatinSquare α} {z j i : α} : L.rdiv z j = i ↔ L i j = z :=
  ⟨fun h ↦ h ▸ L.apply_rdiv z j, fun h ↦ h ▸ L.rdiv_apply i j⟩

/-! ### Reduced (normalized) Latin squares -/

/-- A Latin square `L` is reduced (or normalized) at `e : α` when `e` acts as a two-sided identity
for the table `L`, i.e., row `e` and column `e` are both the identity map on `α`. -/
def IsReducedAt (L : LatinSquare α) (e : α) : Prop :=
  (∀ j, L e j = j) ∧ ∀ i, L i e = i

/-! ### Finite injectivity and surjectivity criteria -/

/-- On a finite carrier `α`, a square table `L : α → α → α` is a Latin square if and only if its
rows and columns are injective (`IsLatinRectangle L`). -/
theorem isLatinSquare_iff_isLatinRectangle [Finite α] {L : α → α → α} :
    IsLatinSquare L ↔ IsLatinRectangle L := by
  simp [Finite.injective_iff_bijective]

end Basic

section Constructions

/-- Direct (Kronecker) product of two Latin squares `L₁` on `α` and `L₂` on `β`. -/
def prod {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) : LatinSquare (α × β) :=
  ⟨fun p q ↦ (L₁ p.1 q.1, L₂ p.2 q.2),
    fun p ↦ (L₁.row_bijective p.1).prodMap (L₂.row_bijective p.2),
    fun q ↦ (L₁.col_bijective q.1).prodMap (L₂.col_bijective q.2)⟩

/-- Evaluating `L₁.prod L₂` at `(p, q)` returns `(L₁ p.1 q.1, L₂ p.2 q.2)`. -/
@[simp, grind =] lemma prod_apply {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β)
    (p q : α × β) : (L₁.prod L₂) p q = (L₁ p.1 q.1, L₂ p.2 q.2) := rfl

end Constructions

section Isotopism

/-- An isotopism from `L₁ : LatinSquare α` to `L₂ : LatinSquare β` is a triple of bijections on
rows, columns, and symbols intertwining `L₁` and `L₂`. -/
@[ext]
structure Isotopism {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) where
  /-- Bijection between row indices. -/
  rowEquiv : α ≃ β
  /-- Bijection between column indices. -/
  colEquiv : α ≃ β
  /-- Bijection between symbol alphabets. -/
  symEquiv : α ≃ β
  /-- Compatibility of the symbol bijection with the row and column bijections. -/
  map_apply : ∀ i j : α, symEquiv (L₁ i j) = L₂ (rowEquiv i) (colEquiv j)

namespace Isotopism

/-- Composition of isotopisms in diagram order. -/
def trans {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β} {L₃ : LatinSquare γ}
    (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) : Isotopism L₁ L₃ :=
  ⟨φ.rowEquiv.trans ψ.rowEquiv, φ.colEquiv.trans ψ.colEquiv, φ.symEquiv.trans ψ.symEquiv,
    fun i j ↦ by simp [φ.map_apply, ψ.map_apply]⟩

end Isotopism

/-- Two Latin squares `L₁` and `L₂` are isotopic when there exists an isotopism between them. -/
def Isotopic {α β : Type*} (L₁ : LatinSquare α) (L₂ : LatinSquare β) : Prop :=
  Nonempty (Isotopism L₁ L₂)

/-- Isotopy of Latin squares is transitive. -/
theorem Isotopic.trans {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (h₁₂ : L₁.Isotopic L₂) (h₂₃ : L₂.Isotopic L₃) : L₁.Isotopic L₃ :=
  Nonempty.map2 Isotopism.trans h₁₂ h₂₃

/-- Pushforward of a Latin square `L` on `α` along row, column, and symbol permutations
`(σR, σC, σS)` of `α`, with `(i, j)`-entry `σS (L (σR.symm i) (σC.symm j))`. -/
def isotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) : LatinSquare α where
  toFun i j := σS (L (σR.symm i) (σC.symm j))
  row_bijective i := σS.bijective.comp ((L.row_bijective (σR.symm i)).comp σC.symm.bijective)
  col_bijective j := σS.bijective.comp ((L.col_bijective (σC.symm j)).comp σR.symm.bijective)

/-- Evaluating `L.isotopicMap σR σC σS` at `(i, j)` returns `σS (L (σR.symm i) (σC.symm j))`. -/
@[simp, grind =] lemma isotopicMap_apply {α : Type*} (L : LatinSquare α)
    (σR σC σS : Equiv.Perm α) (i j : α) :
    (L.isotopicMap σR σC σS) i j = σS (L (σR.symm i) (σC.symm j)) := rfl

/-- Canonical isotopism `(σR, σC, σS)` from `L` to `L.isotopicMap σR σC σS`. -/
def isotopismIsotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    Isotopism L (L.isotopicMap σR σC σS) := ⟨σR, σC, σS, fun _ _ ↦ by simp⟩

/-- Every Latin square `L` is isotopic to `L.isotopicMap σR σC σS`. -/
theorem isotopic_isotopicMap {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    L.Isotopic (L.isotopicMap σR σC σS) := ⟨L.isotopismIsotopicMap σR σC σS⟩

end Isotopism

end LatinSquare

end EulerOfficers
