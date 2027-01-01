/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Arbitrary arc relations and transversals

An arc is a directed traversal. Its identity in the type E distinguishes
parallel arcs. No restriction relates the two orientations of a pair.
A path realizes an output if some compatible sequence of states leads
from the terminal value back to that output at the starting vertex.

A path may use precisely the vertices and arcs allowed by its two
predicates, subject to simplicity. Removing a start vertex from the
entire tail enforces simplicity, including at the terminal vertex.
-/

@[expose] public section

namespace LabelTransversal

universe u v w z

/-- A directed network with a relation on values for each traversal and a fixed terminal value. -/
structure Network (V : Type u) (E : Type v) (A : Type w) where
  /-- The vertex where each traversal starts. -/
  src : E → V
  /-- The vertex where each traversal ends. -/
  dst : E → V
  /-- An input b from the tail may yield output a when act e b a holds.
  The relation may be empty, partial or multivalued. -/
  act : E → A → A → Prop
  /-- The value at the end of every path before applying the traversal relations backwards. -/
  terminal : A

variable {V : Type u} {E : Type v} {A : Type w} {I : Type z}

/-- A finite directed vertex-simple path, indexed by permitted vertices,
source, target and value. Each step uses one traversal and one compatible
input-output pair. A path can realize several values. -/
inductive Path (D : Network V E A) (allow : E → Prop) :
    (V → Prop) → V → V → A → Prop where
  /-- The path of length zero at a permitted vertex realizes the terminal value. -/
  | nil {U : V → Prop} {x : V} (hx : U x) :
      Path D allow U x x D.terminal
  /-- Prepend an allowed traversal whose source the tail avoids, using a compatible value pair. -/
  | step {U : V → Prop} (e : E) {t : V} {b a : A}
      (hs : U (D.src e)) (he : allow e) (rel : D.act e b a)
      (tail : Path D allow (fun x => U x ∧ x ≠ D.src e) (D.dst e) t b) :
      Path D allow U (D.src e) t a

/-- Fullness quantifies over every ordered pair of distinct permitted
vertices and every requested value. -/
def Full (D : Network V E A) (U : V → Prop) (allow : E → Prop) : Prop :=
  ∀ s t : V, U s → U t → s ≠ t → ∀ a : A, Path D allow U s t a

/-- The chosen representative of each part belongs to that part. -/
def Representatives (part : V → I) (r : I → V) : Prop :=
  ∀ i : I, part (r i) = i

/-- A vertex is selected by r exactly when it represents its own part. -/
def Selected (part : V → I) (r : I → V) (x : V) : Prop :=
  r (part x) = x

/-- Induced subgraphs retain every arc with both ends selected. -/
def EveryTransversalFull (D : Network V E A) (part : V → I) : Prop :=
  ∀ r : I → V, Representatives part r →
    Full D (Selected part r) (fun _ => True)

/-- Retain every traversal between different parts in either direction. -/
def Crossing (D : Network V E A) (part : V → I) (e : E) : Prop :=
  part (D.src e) ≠ part (D.dst e)

variable {D : Network V E A} {P Q : E → Prop}
variable {U : V → Prop} {s t : V} {a b : A}
variable {part : V → I} {r : I → V}

theorem Path.start (p : Path D P U s t a) : U s := by
  cases p with
  | nil hx => exact hx
  | step _ hs _ _ _ => exact hs

theorem Path.finish (p : Path D P U s t a) : U t := by
  induction p with
  | nil hx => exact hx
  | step _ _ _ _ _ ih => exact ih.1

/-- A path with coinciding ends cannot have taken a step. -/
theorem Path.value_at_same (p : Path D P U s t a) (h : s = t) :
    a = D.terminal := by
  cases p with
  | nil _ => rfl
  | step _ _ _ _ tail => exact False.elim ((Path.finish tail).2 h.symm)

/-- The first step follows from the path and distinctness of its ends. -/
theorem Path.first (p : Path D P U s t a) (hne : s ≠ t) :
    ∃ e : E, D.src e = s ∧ P e ∧ U (D.dst e) ∧ D.dst e ≠ s := by
  cases p with
  | nil _ => exact False.elim (hne rfl)
  | step e _ he _ tail =>
    have hd := Path.start tail
    exact ⟨e, rfl, he, hd⟩

/-- Retain the value of the actual tail. Its existence follows from the
given path and places no global condition on any arc relation. -/
theorem Path.first_value (p : Path D P U s t a) (hne : s ≠ t) :
    ∃ e : E, D.src e = s ∧ P e ∧ U (D.dst e) ∧ D.dst e ≠ s ∧
      ∃ b : A, Path D P (fun x => U x ∧ x ≠ s) (D.dst e) t b ∧ D.act e b a := by
  cases p with
  | nil _ => exact False.elim (hne rfl)
  | step e _ he rel tail =>
    have hd := Path.start tail
    exact ⟨e, rfl, he, hd.1, hd.2, _, tail, rel⟩

/-- Change the vertex and arc predicates without changing the value.
Only arcs whose ends are distinct and in the old vertex set matter. -/
theorem Path.transport (p : Path D P U s t a) :
    ∀ W : V → Prop, (∀ x : V, U x → W x) →
      (∀ e : E, U (D.src e) → U (D.dst e) → D.dst e ≠ D.src e → P e → Q e) →
      Path D Q W s t a := by
  induction p with
  | nil hx =>
    intro W incl _
    exact Path.nil (incl _ hx)
  | step e hs he rel tail ih =>
    intro W incl arcs
    have hd := Path.start tail
    refine Path.step (U := W) e (incl _ hs) (arcs e hs hd.1 hd.2 he) rel ?_
    refine ih (fun x => W x ∧ x ≠ D.src e) ?_ ?_
    · intro x hx
      exact ⟨incl x hx.1, hx.2⟩
    · intro f hu hv hne hf
      exact arcs f hu.1 hv.1 hne hf

/-- Prepending requires a tail that avoids the starting vertex everywhere. -/
theorem Path.prepend (e : E) (hs : U s) (es : D.src e = s) (he : P e)
    (value : D.act e b a)
    (tail : Path D P (fun x => U x ∧ x ≠ s) (D.dst e) t b) :
    Path D P U s t a := by
  subst s
  exact Path.step e hs he value tail

theorem selected_unique {x y : V}
    (hx : Selected part r x) (hy : Selected part r y) (h : part x = part y) :
    x = y :=
  (Eq.symm hx).trans ((congrArg r h).trans hy)

theorem selected_rep (hr : Representatives part r) (i : I) :
    Selected part r (r i) :=
  congrArg r (hr i)

theorem selected_iff_image (hr : Representatives part r) (x : V) :
    Selected part r x ↔ ∃ i : I, r i = x := by
  constructor
  · intro hx
    exact ⟨part x, hx⟩
  · rintro ⟨i, rfl⟩
    exact selected_rep hr i

/-- Keep every other representative literally unchanged. -/
theorem replace_representative [DecidableEq I]
    (hr : Representatives part r) (t : V) :
    ∃ r' : I → V, Representatives part r' ∧ Selected part r' t ∧
      ∀ i : I, i ≠ part t → r' i = r i := by
  let r' : I → V := fun i => if i = part t then t else r i
  refine ⟨r', ?_, ?_, ?_⟩
  · intro i
    change part (if i = part t then t else r i) = i
    by_cases h : i = part t
    · rw [ite_eq_left h]
      exact h.symm
    · rw [ite_eq_right h]
      exact hr i
  · change (if part t = part t then t else r (part t)) = t
    rw [ite_eq_left (Eq.refl (part t))]
  · intro i h
    change (if i = part t then t else r i) = r i
    rw [ite_eq_right h]

/-- Paths inside a transversal use only crossing arcs. The new vertex
predicate can still exclude a vertex omitted by that transversal. -/
theorem transversal_path {W : V → Prop}
    (p : Path D (fun _ => True) (Selected part r) s t a)
    (keep : ∀ x : V, Selected part r x → W x) :
    Path D (Crossing D part) W s t a := by
  refine Path.transport p W keep ?_
  intro e hu hv hne _
  intro h
  exact hne (selected_unique hv hu h.symm)

/-- The core argument only needs one initial section and decidable
equality of the part indices. -/
theorem full_of_representatives [DecidableEq I]
    (D : Network V E A) (part : V → I) (r₀ : I → V)
    (hr₀ : Representatives part r₀) (two : ∃ i j : I, i ≠ j)
    (tests : EveryTransversalFull D part) :
    Full D (fun _ => True) (Crossing D part) := by
  intro s t _ _ hne a
  obtain ⟨r₁, hr₁, hs, _⟩ := replace_representative hr₀ s
  obtain ⟨r₂, hr₂, ht, unchanged⟩ := replace_representative hr₁ t
  have keep : ∀ x : V, Selected part r₁ x → part x ≠ part t →
      Selected part r₂ x := by
    intro x hx h
    exact (unchanged (part x) h).trans hx
  by_cases same : part s = part t
  · -- Start in the first transversal, with a destination in a different part.
    have other : ∃ j : I, j ≠ part s := by
      obtain ⟨i, j, hij⟩ := two
      by_cases hi : i = part s
      · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨j, hj⟩ := other
    have hz := selected_rep hr₁ j
    have hsz : s ≠ r₁ j := by
      intro h
      exact hj ((hr₁ j).symm.trans (congrArg part h.symm))
    have initial := tests r₁ hr₁ s (r₁ j) hs hz hsz a
    obtain ⟨e, es, _, hw, hws, b, _, transition⟩ := Path.first_value initial hsz
    have diff : part (D.dst e) ≠ part s := by
      intro h
      exact hws (selected_unique hw hs h)
    have cross : Crossing D part e := by
      intro h
      exact diff (h.symm.trans (congrArg part es))
    have away : part (D.dst e) ≠ part t :=
      fun h => diff (h.trans same.symm)
    have hwt : D.dst e ≠ t := fun h => away (congrArg part h)
    -- Only the section law and the update are used to retain this vertex.
    have hw₂ := keep (D.dst e) hw away
    have suffixPath := tests r₂ hr₂ (D.dst e) t hw₂ ht hwt b
    refine Path.prepend (D := D) (P := Crossing D part) (U := fun _ => True)
      (s := s) (t := t) (a := a) (b := b) e True.intro es cross transition ?_
    refine transversal_path (W := fun x => True ∧ x ≠ s) suffixPath ?_
    intro x hx
    refine ⟨True.intro, ?_⟩
    intro hxs
    have hxt : part x = part t := (congrArg part hxs).trans same
    exact hne (hxs.symm.trans (selected_unique hx ht hxt))
  · -- The second transversal retains s and includes t.
    have hs₂ := keep s hs same
    have p := tests r₂ hr₂ s t hs₂ ht hne a
    exact transversal_path (W := fun _ => True) p (fun _ _ => True.intro)

/-- If every part is nonempty, there are at least two parts and all
transversal-induced subgraphs are full, deleting all within-part arcs
preserves fullness. The types may be infinite. -/
theorem full_after_deleting_internal_arcs
    (D : Network V E A) (part : V → I)
    (ontoParts : ∀ i : I, ∃ x : V, part x = i)
    (two : ∃ i j : I, i ≠ j)
    (tests : EveryTransversalFull D part) :
    Full D (fun _ => True) (Crossing D part) := by
  classical
  let r₀ : I → V := fun i => Classical.choose (ontoParts i)
  have hr₀ : Representatives part r₀ := fun i => Classical.choose_spec (ontoParts i)
  exact full_of_representatives D part r₀ hr₀ two tests

end LabelTransversal
