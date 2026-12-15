/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# There are more ultrafilters on an infinite set than there are points

`Cardinal.mk_lt_mk_ultrafilter` : for an infinite type `α`, `#α < #(Ultrafilter α)`.

This is the set-theoretic input of Osofsky's finiteness theorem
    (`DartLean/Slop/QuasiFrobenius/PFRing.lean`).
The classical proofs (Osofsky, *A generalization of quasi-Frobenius rings*, J. Algebra **4**
(1966) 373–387, Lemma 6; Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 7.25) use **Tarski's
almost-disjoint family lemma** — for infinite `A` there is a family `𝔛` of subsets of `A` with
`|𝔛| > |A|`, `|X| = |A|` and `|X ∩ Y| < |A|` for `X ≠ Y` (Tarski, *Fund. Math.* **12** (1928),
p. 191).  Tarski's lemma is used there only to produce more than `|A|` **maximal ideals of the
Boolean algebra `𝒫 A`** (each `X ∈ 𝔛` is enlarged to a maximal one).  Counting ultrafilters
directly is both stronger and much cheaper: the "small sets" ideal that Tarski's almost-disjoint
family is engineered to produce is not needed at all.

The proof is the standard one: the family `{s : Finset α | a ∈ s}`, `a : α`, is an *independent*
family of subsets of `Finset α`, and `#(Finset α) = #α` for infinite `α`; so the `2 ^ #α`
selections give `2 ^ #α` distinct ultrafilters.  Concretely, the ultrafilter belonging to a
subset `g ⊆ α` is any ultrafilter refining the image of `atTop : Filter (Finset ↥g)` under
`Finset ↥g → Finset α`.
-/

@[expose] public section



universe u

namespace DartLean

open Filter

variable {α : Type u}

/-- The ultrafilter on `Finset α` attached to a subset `g ⊆ α`: it concentrates on the finite
subsets of `g`, and among those it is eventually above any prescribed one.  So it "contains" the
elements of `g` and none of the others (`mem_ultrafilterOfSet_iff`). -/
noncomputable def ultrafilterOfSet (g : Set α) : Ultrafilter (Finset α) :=
  Ultrafilter.of (Filter.map
    (fun t : Finset ↥g => t.map (Function.Embedding.subtype _)) atTop)

theorem mem_ultrafilterOfSet_iff (g : Set α) (a : α) :
    {s : Finset α | a ∈ s} ∈ ultrafilterOfSet g ↔ a ∈ g := by
  classical
  set emb := Function.Embedding.subtype (fun x => x ∈ g) with hemb
  set F : Filter (Finset α) := Filter.map (fun t : Finset ↥g => t.map emb) atTop with hF
  have hle : (↑(ultrafilterOfSet g) : Filter (Finset α)) ≤ F := Ultrafilter.of_le F
  constructor
  · intro h
    by_contra hag
    have hall : ∀ t : Finset ↥g, a ∉ t.map emb := by
      intro t hmem
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
      exact hag (hx ▸ x.property)
    have h2 : {s : Finset α | a ∉ s} ∈ F := by
      rw [hF, Filter.mem_map]
      exact Filter.univ_mem' (fun t => hall t)
    have h2' : {s : Finset α | a ∉ s} ∈ ultrafilterOfSet g := hle h2
    have hc : {s : Finset α | a ∈ s}ᶜ ∈ ultrafilterOfSet g := by
      simpa [Set.compl_ofPred] using h2'
    exact (Ultrafilter.compl_mem_iff_notMem.mp hc) h
  · intro hag
    refine hle ?_
    rw [hF, Filter.mem_map]
    refine Filter.mem_of_superset (Filter.eventually_ge_atTop ({⟨a, hag⟩} : Finset ↥g)) ?_
    intro t ht
    have : (⟨a, hag⟩ : ↥g) ∈ t := ht (Finset.mem_singleton_self _)
    exact Finset.mem_map.mpr ⟨_, this, rfl⟩

theorem ultrafilterOfSet_injective : Function.Injective (ultrafilterOfSet (α := α)) := by
  intro g g' h
  ext a
  rw [← mem_ultrafilterOfSet_iff g a, ← mem_ultrafilterOfSet_iff g' a, h]

/-- `2 ^ #α ≤ #(Ultrafilter (Finset α))`. -/
theorem two_pow_le_mk_ultrafilter_finset (α : Type u) :
    (2 : Cardinal.{u}) ^ Cardinal.mk α ≤ Cardinal.mk (Ultrafilter (Finset α)) := by
  rw [← Cardinal.mk_set]
  exact Cardinal.mk_le_of_injective ultrafilterOfSet_injective

/-- **There are more ultrafilters on an infinite set than there are points.**

This replaces Tarski's almost-disjoint family lemma in Osofsky's counting argument. -/
theorem Cardinal.mk_lt_mk_ultrafilter (α : Type u) [Infinite α] :
    Cardinal.mk α < Cardinal.mk (Ultrafilter α) := by
  have hfin : Cardinal.mk (Finset α) = Cardinal.mk α := Cardinal.mk_finset_of_infinite α
  obtain ⟨e⟩ := Cardinal.eq.mp hfin
  have hmap : Cardinal.mk (Ultrafilter (Finset α)) = Cardinal.mk (Ultrafilter α) :=
    Cardinal.mk_congr
      { toFun := Ultrafilter.map e
        invFun := Ultrafilter.map e.symm
        left_inv := by
          intro U
          simp [Ultrafilter.map_map]
        right_inv := by
          intro U
          simp [Ultrafilter.map_map] }
  calc Cardinal.mk α < (2 : Cardinal.{u}) ^ Cardinal.mk α := Cardinal.cantor _
    _ ≤ Cardinal.mk (Ultrafilter (Finset α)) := two_pow_le_mk_ultrafilter_finset α
    _ = Cardinal.mk (Ultrafilter α) := hmap

end DartLean
