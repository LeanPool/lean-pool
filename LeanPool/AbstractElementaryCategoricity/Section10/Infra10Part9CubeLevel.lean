/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part9Defs
public import LeanPool.AbstractElementaryCategoricity.Section9.FaceRestrict

/-!
- result: Theorem 10.9 (No proper pair with unchanged points at one level)
- source: source/openai-tex/build/sections/10-geometry.tex:518-523
- step: For each n < ω choose an object $ J_{n} ∈ C_{n}. $ For every s ⊆ {1,..., n} choose an
  isomorphism $ e_{n,s}: J_{|s|} \longrightarrow P_{s} J_{n} $ such that these maps commute with all
  further face projections ...
- note: the data of the marked constructions `C_n` at the chosen level `λ` that the coherent
  systems use (`CubeLevel`).
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **The marked constructions at one level `λ` (Theorem 10.9, text.md 150–158).** These are the
  facts
about the objects of `C_n` at `λ` that the construction of the coherent systems `e_{n,s}` uses.

* `Obj n`, `faces`: the `C_n` objects at `λ` and their face families. All vertices have size `λ`.
* Marks: `occ X i` is the `i`-th mark of `X`, an occurrence at a vertex. Its label is the pair of
  its vertex and its `kind`, and labels are injective (`mark_ext`). For the iterated construction
  the
  kinds are the root names and the components of the axis marks. A name sits at every vertex, and
  the axis-`k` mark sits at the vertices whose least axis is `k`.
* `extend` is **Theorem 9.8** at `λ`. A boundary isomorphism `∂X ≅ ∂Y` that carries the proper marks
  label by label extends to a face isomorphism `X ≅ Y` that carries all marks.
* `restrict` is **Theorem 9.3**, retained axes. Retaining the axes listed by `u` gives a `C_m`
  object `P_u X`. Its marks are the marks of `X` located in that face, with the vertex read through
  `u`.
* `rootCopy`: the distinguished copy of `M₀` is part of the fixed names of the pointed scheme. These
  are marks of kind `nameKind a` at the root.
* `points`: "the P-points in the top of every `C_n` object are precisely those in its root."
* `axisKind`: one component of the axis mark. A one-axis object has it at its top vertex. In a
  two-axis object the marks of axes `0` and `1` are different in the top: "its new mark lies in the
  root of its upper one-axis layer, whereas the old mark is the nonalgebraic mark of that layer and
  is outside its root." -/
structure CubeLevel (K : AbstractElementaryClass.{u}) (D : MinimalData K) (lam : Cardinal.{u}) where
  /-- The type of pointed cube objects at each finite dimension. -/
  Obj : ℕ → Type u
  /-- The family of models and transitions along the faces of a cube object. -/
  faces : ∀ {n : ℕ}, Obj n → FaceFamily K n
  nonempty : ∀ n, Nonempty (Obj n)
  card_top : ∀ {n : ℕ} (X : Obj n), Model.card ((faces X).obj Set.univ) ≤ lam
  /-- The type distinguishing the kinds of marked occurrences. -/
  Kind : Type u
  /-- The index type of recorded occurrences of a cube object. -/
  idx : ∀ {n : ℕ}, Obj n → Type u
  /-- Read the face and the carrier element of a recorded occurrence. -/
  occ : ∀ {n : ℕ} (X : Obj n), idx X → Σ s : Set (Fin n), ((faces X).obj s).carrier
  /-- The kind attached to a recorded occurrence. -/
  kind : ∀ {n : ℕ} (X : Obj n), idx X → Kind
  mark_ext : ∀ {n : ℕ} (X : Obj n) (i j : idx X),
    (occ X i).1 = (occ X j).1 → kind X i = kind X j → i = j
  extend : ∀ {m : ℕ} (X Y : Obj m) (h : BoundaryMap K (faces X) (faces Y)), IsBoundaryIso h →
    (∀ (i : idx X) (hi : IsProper (occ X i).1), ∃ j : idx Y, kind Y j = kind X i ∧
      occ Y j = ⟨(occ X i).1, h.onFace hi (occ X i).2⟩) →
    (∀ j : idx Y, IsProper (occ Y j).1 →
      ∃ i : idx X, kind X i = kind Y j ∧ (occ X i).1 = (occ Y j).1) →
    ∃ e : (faces X).FaceIso (faces Y),
      (∀ (s : Set (Fin m)) (hs : IsProper s) (x : ((faces X).obj s).carrier),
        e.on s x = h.onFace hs x) ∧
      (∀ i : idx X, ∃ j : idx Y, kind Y j = kind X i ∧
        occ Y j = ⟨(occ X i).1, e.on _ (occ X i).2⟩) ∧
      (∀ j : idx Y, ∃ i : idx X, kind X i = kind Y j ∧ (occ X i).1 = (occ Y j).1)
  restrict : ∀ {m n : ℕ} (X : Obj n) (u : Fin m ↪o Fin n),
    ∃ (Y : Obj m) (ι : (faces Y).FaceIso ((faces X).restrict u)),
      (∀ i : idx Y, ∃ j : idx X, kind X j = kind Y i ∧
        occ X j = ⟨u '' (occ Y i).1, ι.on _ (occ Y i).2⟩) ∧
      (∀ j : idx X, (occ X j).1 ⊆ u '' Set.univ →
        ∃ i : idx Y, kind Y i = kind X j ∧ u '' (occ Y i).1 = (occ X j).1)
  /-- The occurrence kind assigned to a named point of the fixed base. -/
  nameKind : D.M0.carrier → Kind
  /-- The fixed-base embedding into the bottom face. -/
  rootCopy : ∀ {n : ℕ} (X : Obj n), Language.Embedding K.τ D.M0.carrier ((faces X).obj ∅).carrier
  rootCopy_strong : ∀ {n : ℕ} (X : Obj n), K.Strong (rootCopy X)
  rootCopy_delta : ∀ {n : ℕ} (X : Obj n), D.Delta ((faces X).obj ∅) (rootCopy X)
  rootCopy_mark : ∀ {n : ℕ} (X : Obj n) (a : D.M0.carrier),
    ∃ i : idx X, kind X i = nameKind a ∧ occ X i = ⟨∅, rootCopy X a⟩
  points : ∀ {n : ℕ} (X : Obj n) (y : ((faces X).obj Set.univ).carrier),
    InPointSet D ((faces X).obj Set.univ)
      (((faces X).incl (Set.empty_subset _)).comp (rootCopy X)) y →
    ∃ z, (faces X).incl (Set.empty_subset _) z = y
  /-- The occurrence kind assigned to the distinguished axis point. -/
  axisKind : Kind
  axis_mark : ∀ X : Obj 1, ∃ i : idx X, kind X i = axisKind ∧ (occ X i).1 = Set.univ
  axis_distinct : ∀ (X : Obj 2) (i j : idx X), kind X i = axisKind → kind X j = axisKind →
    (occ X i).1 = {0} → (occ X j).1 = {1} → (faces X).top (occ X i) ≠ (faces X).top (occ X j)

end
end AEC
