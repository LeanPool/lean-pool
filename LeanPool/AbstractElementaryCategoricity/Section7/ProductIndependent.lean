/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.ProductType

/-! # Product independent -/

@[expose] public section

namespace AEC
section

universe u

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}

/-- A list of tuples in one extension of `A` (finite entries: `TupleList.FiniteEach`; bounded
entries, Lemma 7.12(2): `#(indexAt i) < μ`). -/
structure TupleList (W : WorkingScheme K S) {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible)
    (A : W.Object μ hμ) where
  /-- The type indexing the rows of the tuple list. -/
  δ : Type u
  /-- The common scheme object in which the rows are realized. -/
  host : W.Object μ hμ
  /-- The arrow including the fixed base into the list's host. -/
  incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ host)
  incl_arrow : W.permitted (X := A) (Y := host) incl
  /-- The coordinate type of the tuple in a chosen row. -/
  indexAt : δ → Type u
  /-- The occurrences realizing a row in the common host. -/
  val : (i : δ) → indexAt i → Occurrence K S (W.asSystem hμ host)

/-- A list of *finite* tuples (the default of Section 7). -/
class TupleList.FiniteEach (L : TupleList W hμ A) : Prop where
  finite_each : ∀ i, Finite (L.indexAt i)

theorem TupleList.finite_each (L : TupleList W hμ A) [L.FiniteEach] (i : L.δ) :
    Finite (L.indexAt i) :=
  TupleList.FiniteEach.finite_each i

/-- The type over `A` of one entry of a tuple list. -/
def TupleList.one (L : TupleList W hμ A) (i : L.δ) : TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i
  val := L.val i

/-- The joint type over `A` of a finite sublist. -/
def TupleList.subConcat (L : TupleList W hμ A) (n : ℕ) (ix : Fin n → L.δ) :
    TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := Σ i : Fin n, L.indexAt (ix i)
  val := fun p => L.val (ix p.1) p.2

/-- **Definition 7.10.** The list is product-independent over `A` when each finite sublist has
the product of its marginal types over `A`. -/
def ProductIndependent (L : TupleList W hμ A) : Prop :=
  ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
    ∃ joint : TupleOver K S W hμ A, ∃ e : (L.subConcat n ix).idx ≃ joint.idx,
      IsFiniteProduct n (fun i => L.one (ix i)) joint ∧
      SameGaloisType (L.subConcat n ix) joint e (Equiv.refl joint.idx)

end
end AEC
