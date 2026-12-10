/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Params
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.FixedPoint
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Logic.Small.Set

/-!
# Rudin's κ-Dowker space: the carrier and its topology

Fix an infinite cardinal `κ` and cardinal parameters `P : Params κ`, a strictly increasing family
`(λ_α)_{α < κ}` of regular cardinals above `κ`. Rudin's κ-Dowker space `Space P` consists of the
functions `f` on the initial ordinal of `κ` with `f α ≤ λ_α` for every `α` such that every value
`f α` has cofinality above `κ`, and for some `β` every value has cofinality at most `λ_β`.

The topology has as a basis the boxes `{h | l < h ≤ u}`, with strict and weak inequalities taken
coordinatewise. With `κ = ℵ₀` and `λ_n = ℵ_{n+1}` the same definition gives Rudin's original
Dowker space (those values need not satisfy the hypothesis `λ_α ^ κ = λ_α` of `Params`).

The points are functions into `Ordinal.{0}`, so `Space P` lives in `Type 1`; it is small
(`Space.small`), and is transported to `Type` where needed.

## Main results

* `TopologyByExample.KappaDowker.Space.basis`: the boxes form a basis.
* `TopologyByExample.KappaDowker.Space.isClopen_box`: boxes are clopen.
* `TopologyByExample.KappaDowker.Space.isOpen_iInter_of_mk_le`: an intersection of at most `κ`
  open sets is open.
* `TopologyByExample.KappaDowker.Space.isClopen_coord_le`: coordinate cuts are clopen.
* the space is Hausdorff.

The definitions and lemmas of this file are adapted from the library's formalization of Rudin's
Dowker space in `TopologyByExample.Spaces.RudinPart01` (the carrier, the boxes and their basis,
clopen boxes, the Hausdorff property, and the `P`-space and coordinate-cut lemmas), generalised
from countably many coordinates bounded by `ω_{n+1}` to `κ` many coordinates bounded by `λ_α`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace
open Cardinal hiding univ

namespace TopologyByExample.KappaDowker

variable {κ : Cardinal.{0}}

/-- Rudin's κ-Dowker space for the parameters `P`. -/
@[ext] structure Space (P : Params κ) : Type 1 where
  /-- The coordinate function. -/
  coord : Idx κ → Ordinal.{0}
  /-- Each coordinate is at most `λ_α`. -/
  le_top : ∀ i, coord i ≤ P.top i
  /-- Each coordinate has cofinality above `κ`. -/
  lt_cof : ∀ i, κ < (coord i).cof
  /-- The coordinate cofinalities are bounded by a single `λ_β`. -/
  bounded : ∃ β, ∀ i, (coord i).cof ≤ P.lam β

namespace Space

variable {P : Params κ}

/-- Every coordinate is positive. -/
theorem coord_pos (x : Space P) (i : Idx κ) : 0 < x.coord i := by
  apply pos_iff_ne_zero.2
  intro h
  have hc := x.lt_cof i
  rw [h, Ordinal.cof_zero] at hc
  exact (not_lt_zero hc).elim

/-- The basic box with strict lower bound `l` and weak upper bound `u`. -/
def box (l u : Idx κ → Ordinal.{0}) : Set (Space P) :=
  {x | ∀ i, l i < x.coord i ∧ x.coord i ≤ u i}

/-- The family of basic boxes. -/
def boxes : Set (Set (Space P)) := {U | ∃ l u, U = box l u}

instance : TopologicalSpace (Space P) := generateFrom boxes

/-- Basic boxes are open. -/
theorem isOpen_box (l u : Idx κ → Ordinal.{0}) : IsOpen (box (P := P) l u) :=
  isOpen_generateFrom_of_mem ⟨l, u, rfl⟩

/-- A point lies in the box bounded below by zero and above by itself. -/
theorem mem_box_zero_self (x : Space P) : x ∈ box 0 x.coord :=
  fun i ↦ ⟨x.coord_pos i, le_rfl⟩

/-- The whole space is a basic box. -/
theorem univ_mem_boxes : Set.univ ∈ boxes (P := P) := by
  refine ⟨0, P.top, ?_⟩
  ext x
  simp only [mem_univ, true_iff]
  exact fun i ↦ ⟨x.coord_pos i, x.le_top i⟩

/-- Intersections of basic boxes are basic boxes. -/
theorem inter_mem_boxes {U V : Set (Space P)} (hU : U ∈ boxes) (hV : V ∈ boxes) :
    U ∩ V ∈ boxes := by
  obtain ⟨l, u, rfl⟩ := hU
  obtain ⟨l', u', rfl⟩ := hV
  refine ⟨fun i ↦ max (l i) (l' i), fun i ↦ min (u i) (u' i), ?_⟩
  ext x
  simp only [box, mem_inter_iff, mem_ofPred_eq, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨h, h'⟩ i
    exact ⟨⟨(h i).1, (h' i).1⟩, (h i).2, (h' i).2⟩
  · intro h
    exact ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩

/-- The basic boxes form a topological basis. -/
theorem basis : IsTopologicalBasis (boxes (P := P)) := by
  simpa only [insert_eq_of_mem (univ_mem_boxes (P := P))] using
    isTopologicalBasis_of_subbasis_of_inter (r := boxes (P := P)) rfl
      (fun _ hU _ hV ↦ inter_mem_boxes hU hV)

/-- Every open neighbourhood of a point contains a basic box with that point as upper bound. -/
theorem exists_box_self_subset {x : Space P} {U : Set (Space P)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ l : Idx κ → Ordinal.{0}, (∀ i, l i < x.coord i) ∧ box l x.coord ⊆ U := by
  obtain ⟨V, ⟨l, u, rfl⟩, hxV, hVU⟩ := basis.exists_subset_of_mem_open hx hU
  refine ⟨l, fun i ↦ (hxV i).1, ?_⟩
  intro y hy
  exact hVU (fun i ↦ ⟨(hy i).1, (hy i).2.trans (hxV i).2⟩)

/-- A set is open as soon as each of its points is the upper bound of a box inside it. -/
theorem isOpen_of_forall_box {U : Set (Space P)}
    (h : ∀ x ∈ U, ∃ l : Idx κ → Ordinal.{0}, (∀ i, l i < x.coord i) ∧ box l x.coord ⊆ U) :
    IsOpen U := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨l, hl, hlU⟩ := h x hx
  exact ⟨box l x.coord, hlU, isOpen_box _ _, fun i ↦ ⟨hl i, le_rfl⟩⟩

/-- Basic boxes are closed. -/
theorem isClosed_box (l u : Idx κ → Ordinal.{0}) : IsClosed (box (P := P) l u) := by
  classical
  rw [← isOpen_compl_iff]
  apply isOpen_of_forall_box
  intro x hx
  change ¬ (∀ i, l i < x.coord i ∧ x.coord i ≤ u i) at hx
  obtain ⟨i, hi⟩ := not_forall.1 hx
  by_cases hlo : l i < x.coord i
  · have hhi : u i < x.coord i := lt_of_not_ge (fun h ↦ hi ⟨hlo, h⟩)
    refine ⟨Function.update 0 i (u i), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hhi
      · simpa only [Function.update_of_ne hj, Pi.zero_apply] using x.coord_pos j
    · intro y hy hyb
      have h1 : u i < y.coord i := by simpa only [Function.update_self] using (hy i).1
      exact (not_lt_of_ge (hyb i).2) h1
  · refine ⟨0, fun j ↦ x.coord_pos j, ?_⟩
    intro y hy hyb
    exact hlo ((hyb i).1.trans_le (hy i).2)

/-- Basic boxes are clopen. -/
theorem isClopen_box (l u : Idx κ → Ordinal.{0}) : IsClopen (box (P := P) l u) :=
  ⟨isClosed_box l u, isOpen_box l u⟩

/-- A strict coordinate inequality is witnessed by disjoint open neighbourhoods. -/
theorem exists_disjoint_nhds_of_coord_lt {x y : Space P} {i : Idx κ}
    (h : x.coord i < y.coord i) :
    ∃ U V : Set (Space P), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  refine ⟨box 0 x.coord, (box 0 x.coord)ᶜ, isOpen_box _ _,
    (isClosed_box _ _).isOpen_compl, mem_box_zero_self x, ?_, disjoint_compl_right⟩
  intro hy
  exact (not_lt_of_ge (hy i).2) h

instance : T2Space (Space P) where
  t2 x y hxy := by
    have hc : ∃ i, x.coord i ≠ y.coord i := by
      by_contra! h
      exact hxy (Space.ext (funext h))
    obtain ⟨i, hi⟩ := hc
    rcases lt_or_gt_of_ne hi with h | h
    · exact exists_disjoint_nhds_of_coord_lt h
    · obtain ⟨U, V, hUo, hVo, hyU, hxV, hUV⟩ := exists_disjoint_nhds_of_coord_lt h
      exact ⟨V, U, hVo, hUo, hxV, hyU, hUV.symm⟩

/-- At most `κ` strict lower bounds below a point have a common strict upper bound below it. -/
theorem exists_upper_bound_below {ι : Type} (hι : #ι ≤ κ) (x : Space P)
    (lower : ι → Idx κ → Ordinal.{0}) (h : ∀ j i, lower j i < x.coord i) :
    ∃ l : Idx κ → Ordinal.{0}, (∀ i, l i < x.coord i) ∧ ∀ j i, lower j i ≤ l i := by
  refine ⟨fun i ↦ ⨆ j, lower j i, fun i ↦ ?_, fun j i ↦ ?_⟩
  · exact Ordinal.iSup_lt_of_lt_cof (hι.trans_lt (x.lt_cof i)) (fun j ↦ h j i)
  · exact Ordinal.le_iSup (fun j ↦ lower j i) j

/-- An intersection of at most `κ` open sets is open. -/
theorem isOpen_iInter_of_mk_le {ι : Type} (hι : #ι ≤ κ) {U : ι → Set (Space P)}
    (hU : ∀ j, IsOpen (U j)) : IsOpen (⋂ j, U j) := by
  apply isOpen_of_forall_box
  intro x hx
  have hb (j : ι) := exists_box_self_subset (hU j) (mem_iInter.1 hx j)
  choose lower hlower hsub using hb
  obtain ⟨l, hl, hll⟩ := exists_upper_bound_below hι x lower hlower
  refine ⟨l, hl, fun y hy ↦ mem_iInter.2 fun j ↦ hsub j fun i ↦ ⟨?_, (hy i).2⟩⟩
  exact (hll j i).trans_lt (hy i).1

/-- Bounding one coordinate defines a clopen set. -/
theorem isClopen_coord_le (i : Idx κ) (a : Ordinal.{0}) :
    IsClopen {x : Space P | x.coord i ≤ a} := by
  classical
  have he : {x : Space P | x.coord i ≤ a} = box 0 (Function.update P.top i a) := by
    ext x
    constructor
    · intro hx j
      change x.coord i ≤ a at hx
      refine ⟨x.coord_pos j, ?_⟩
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hx
      · simpa only [Function.update_of_ne hj] using x.le_top j
    · intro hx
      change x.coord i ≤ a
      simpa only [Function.update_self] using (hx i).2
  rw [he]
  exact isClopen_box _ _

instance small : Small.{0} (Space P) := by
  let f : Space P → ∀ i : Idx κ, Iio (Order.succ (P.top i)) :=
    fun x i ↦ ⟨x.coord i, Order.lt_succ_iff.2 (x.le_top i)⟩
  refine small_of_injective (f := f) ?_
  intro x y hxy
  ext i
  exact congrArg Subtype.val (congrFun hxy i)

end Space

end TopologyByExample.KappaDowker
