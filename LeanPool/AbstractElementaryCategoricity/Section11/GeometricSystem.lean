/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.AdmissibleFamily
public import LeanPool.AbstractElementaryCategoricity.Section10.GeomClosure
public import LeanPool.AbstractElementaryCategoricity.Section1.AbstractElementaryClass

/-! # Geometric system -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Definition 11.1.** A geometric system of shape `L`: pointed models `X_t` for each subset
of the axes, strong along inclusions, with a witnessing basis partition `(H_s)` of the top such
that `P(X_t)` is the closure of the pieces `H_s` for `s ⊆ t`. `pieceRank s` is the cardinality
of the active piece at `s`. At a uniform level every piece rank equals `level`. -/
structure GeometricSystem (K : AbstractElementaryClass.{u}) (n : ℕ)
    (L : Set (Finset (Fin n))) where
  admissible : Admissible n L
  /-- The cardinal level of the geometric system. -/
  level : Cardinal.{u}
  /-- The model at a vertex indexed by a face of the finite cube. -/
  vertex : Finset (Fin n) → Model K.τ
  inK : ∀ t, K.Mem (vertex t)
  /-- The embedding of the model at a face into the model at a containing face. -/
  le : ∀ {s t : Finset (Fin n)}, s ⊆ t →
    Language.Embedding K.τ (vertex s).carrier (vertex t).carrier
  le_strong : ∀ {s t : Finset (Fin n)} (h : s ⊆ t), K.Strong (le h)
  le_refl : ∀ s, le (Finset.Subset.refl s) = Language.Embedding.refl K.τ (vertex s).carrier
  le_trans : ∀ {s t u : Finset (Fin n)} (hst : s ⊆ t) (htu : t ⊆ u),
    le (hst.trans htu) = (le htu).comp (le hst)
  /-- The family of independent point sets in the model of each face. -/
  indep : (t : Finset (Fin n)) → Set (vertex t).carrier → Prop
  /-- The set of points in the relevant span at each face. -/
  inP : (t : Finset (Fin n)) → Set (vertex t).carrier
  /-- The distinguished part assigned to each selected face. -/
  piece : ∀ s, s ∈ L → Set (vertex s).carrier
  /-- The rank of the part assigned to each selected face. -/
  pieceRank : ∀ s, s ∈ L → Cardinal.{u}
  piece_card : ∀ s (hs : s ∈ L), #(piece s hs) = pieceRank s hs
  /-- `P(X_t)` is the closure of the pieces below `t`, computed inside the point set.
  The bare `InClosure` also contains every non-point. -/
  span : ∀ t, inP t = PointClosureOf (indep t)
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ piece s hs ∧ le hst z = y}

/-- The span of active pieces below `t`. -/
def GeometricSystem.lower {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (t : Finset (Fin n)) :
    Set (X.vertex t).carrier :=
  {x | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ y, y ∈ X.piece s hs ∧ X.le hst y = x}

theorem GeometricSystem.span_lower {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (t : Finset (Fin n)) :
    X.inP t = PointClosureOf (X.indep t) (X.lower t) := by
  simpa [GeometricSystem.lower] using X.span t

/-- The relative span `D_t(X) = cl(⋃_{r ⊂ t} P(X_r))`, inside the point set. -/
def RelativeSpan (K : AbstractElementaryClass.{u}) {n : ℕ} {L : Set (Finset (Fin n))}
    (X : GeometricSystem K n L) (t : Finset (Fin n)) : Set (X.vertex t).carrier :=
  PointClosureOf (X.indep t)
    {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y}

/-- An arrow of geometric systems is a commuting family of strong embeddings carrying a
witnessing partition of the domain into a witnessing partition of the codomain. Independence
of finite sets is preserved and reflected along each vertex map, so relative-span calculations
transport (Lemma 11.4). -/
structure GeometricArrow (K : AbstractElementaryClass.{u}) {n : ℕ} {L : Set (Finset (Fin n))}
    (X Y : GeometricSystem K n L) where
  /-- The component language embedding between the models at a face. -/
  onVertex : ∀ t, Language.Embedding K.τ (X.vertex t).carrier (Y.vertex t).carrier
  onVertex_strong : ∀ t, K.Strong (onVertex t)
  comm : ∀ {s t : Finset (Fin n)} (h : s ⊆ t),
    (onVertex t).comp (X.le h) = (Y.le h).comp (onVertex s)
  extends_piece : ∀ s (hs : s ∈ L),
    onVertex s '' X.piece s hs ⊆ Y.piece s hs
  indep_image : ∀ t (S : Set (X.vertex t).carrier),
    X.indep t S ↔ Y.indep t (onVertex t '' S)

end
end AEC
