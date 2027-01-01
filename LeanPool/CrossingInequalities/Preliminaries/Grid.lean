/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.Grid.RectGrid
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Coordinates and steps on rectangular grids
-/

@[expose] public section

namespace Combinatorics.Grid

section RectGridBridges

/-- The Manhattan ($\ell_1$) distance $|u_1 - v_1| + |u_2 - v_2|$ between two cells
$u = (u_1, u_2)$ and $v = (v_1, v_2)$ of the $m \times n$ rectangular grid
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def rectGridDist {m n : ℕ} (u v : Fin m × Fin n) : ℕ :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.rectGridDist`. -/
lemma rectGridDist_def {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u v = ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs := rfl

/-- Reflexivity of `Combinatorics.Grid.rectGridDist`. -/
@[simp, grind =] lemma rectGridDist_self {m n : ℕ} (u : Fin m × Fin n) :
    rectGridDist u u = 0 := by simp [rectGridDist_def]

/-- Symmetry of Manhattan distance on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma rectGridDist_comm {m n : ℕ} (u v : Fin m × Fin n) :
    rectGridDist u v = rectGridDist v u := by
  rw [rectGridDist_def, rectGridDist_def]; omega

/-- The finite $m \times n$ rectangular grid graph on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$,
in which two cells $u$ and $v$ are adjacent if and only if
`Combinatorics.Grid.rectGridDist` $u$ $v = 1$. -/
def rectGridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj u v := rectGridDist u v = 1
  symm := ⟨fun u v h ↦ (rectGridDist_comm v u).trans h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Adjacency in `Combinatorics.Grid.rectGridGraph` is unit Manhattan distance. -/
@[simp, grind =] lemma rectGridGraph_adj {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔ rectGridDist u v = 1 := Iff.rfl

/- Global `DecidableRel` instance on `(rectGridGraph m n).Adj` is safe because it is keyed on the
irreducible project constant `rectGridGraph` and cannot create typeclass diamonds. -/
/-- Adjacency in `Combinatorics.Grid.rectGridGraph` is decidable. -/
instance instDecidableRelRectGridGraphAdj (m n : ℕ) :
    DecidableRel (rectGridGraph m n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (rectGridDist u v = 1))

/-- Two grid cells have Manhattan distance $1$ if and only if they lie in the same row with
consecutive column indices or in the same column with consecutive row indices. -/
lemma rectGridDist_eq_one_iff {m n : ℕ} {u v : Fin m × Fin n} :
    rectGridDist u v = 1 ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) := by
  rw [rectGridDist_def, Fin.ext_iff, Fin.ext_iff]; omega

/-- Coordinate characterization of adjacency in `Combinatorics.Grid.rectGridGraph`: two cells are
adjacent if and only if they share a row with consecutive columns or share a column with
consecutive rows. -/
lemma rectGridGraph_adj_iff {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) ∨
        (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) :=
  rectGridDist_eq_one_iff

/-- `Combinatorics.Grid.rectGridGraph` $m$ $n$ coincides with the Cartesian box product
`SimpleGraph.boxProd` of `SimpleGraph.pathGraph` $m$ and `SimpleGraph.pathGraph` $n$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
theorem rectGridGraph_eq_boxProd (m n : ℕ) :
    rectGridGraph m n =
      SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n) := by
  ext u v
  rw [rectGridGraph_adj_iff, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
    SimpleGraph.pathGraph_adj]
  tauto

end RectGridBridges

section DirectionalSteps

/-- Predicate asserting that $(u, v)$ is a unit upward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 + 1 = u_1$ and $v_2 = u_2$). -/
def IsUpStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2

/-- Predicate asserting that $(u, v)$ is a unit downward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($u_1 + 1 = v_1$ and $v_2 = u_2$). -/
def IsDownStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2

/-- Predicate asserting that $(u, v)$ is a unit leftward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 = u_1$ and $v_2 + 1 = u_2$). -/
def IsLeftStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2

/-- Predicate asserting that $(u, v)$ is a unit rightward step in $\mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ ($v_1 = u_1$ and $u_2 + 1 = v_2$). -/
def IsRightStep {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2

/-- Coordinate characterization of `Combinatorics.Grid.IsUpStep`. -/
@[simp, grind =] lemma isUpStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsUpStep u v ↔ (v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsDownStep`. -/
@[simp, grind =] lemma isDownStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsDownStep u v ↔ (u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsLeftStep`. -/
@[simp, grind =] lemma isLeftStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsLeftStep u v ↔ v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2 := Iff.rfl

/-- Coordinate characterization of `Combinatorics.Grid.IsRightStep`. -/
@[simp, grind =] lemma isRightStep_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsRightStep u v ↔ v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2 := Iff.rfl

/- Global `Decidable` instances on directional step predicates are safe because each is keyed on
its dedicated irreducible predicate in `Combinatorics.Grid`. -/
/-- Decidability of `Combinatorics.Grid.IsUpStep`. -/
instance instDecidableIsUpStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsUpStep u v) :=
  inferInstanceAs (Decidable ((v.1 : ℕ) + 1 = u.1 ∧ v.2 = u.2))

/-- Decidability of `Combinatorics.Grid.IsDownStep`. -/
instance instDecidableIsDownStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsDownStep u v) :=
  inferInstanceAs (Decidable ((u.1 : ℕ) + 1 = v.1 ∧ v.2 = u.2))

/-- Decidability of `Combinatorics.Grid.IsLeftStep`. -/
instance instDecidableIsLeftStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsLeftStep u v) :=
  inferInstanceAs (Decidable (v.1 = u.1 ∧ (v.2 : ℕ) + 1 = u.2))

/-- Decidability of `Combinatorics.Grid.IsRightStep`. -/
instance instDecidableIsRightStep {m n : ℕ} (u v : Fin m × Fin n) : Decidable (IsRightStep u v) :=
  inferInstanceAs (Decidable (v.1 = u.1 ∧ (u.2 : ℕ) + 1 = v.2))

/-- Reversing the endpoints exchanges `Combinatorics.Grid.IsUpStep` and
`Combinatorics.Grid.IsDownStep`. -/
lemma isUpStep_symm_iff {m n : ℕ} {u v : Fin m × Fin n} : IsUpStep v u ↔ IsDownStep u v := by
  simp [eq_comm]

/-- Reversing the endpoints exchanges `Combinatorics.Grid.IsLeftStep` and
`Combinatorics.Grid.IsRightStep`. -/
lemma isLeftStep_symm_iff {m n : ℕ} {u v : Fin m × Fin n} : IsLeftStep v u ↔ IsRightStep u v := by
  simp [eq_comm]

/-- An upward step is not a downward step. -/
lemma IsUpStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsDownStep u v := by simp only [isUpStep_iff, isDownStep_iff] at h ⊢; omega

/-- An upward step is not a leftward step. -/
lemma IsUpStep.not_isLeftStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsLeftStep u v := by simp only [isUpStep_iff, isLeftStep_iff, Fin.ext_iff] at h ⊢; omega

/-- An upward step is not a rightward step. -/
lemma IsUpStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    ¬ IsRightStep u v := by simp only [isUpStep_iff, isRightStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A downward step is not a leftward step. -/
lemma IsDownStep.not_isLeftStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    ¬ IsLeftStep u v := by simp only [isDownStep_iff, isLeftStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A downward step is not a rightward step. -/
lemma IsDownStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    ¬ IsRightStep u v := by simp only [isDownStep_iff, isRightStep_iff, Fin.ext_iff] at h ⊢; omega

/-- A leftward step is not an upward step. -/
lemma IsLeftStep.not_isUpStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsUpStep u v := fun hu ↦ hu.not_isLeftStep h

/-- A leftward step is not a downward step. -/
lemma IsLeftStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsDownStep u v := fun hd ↦ hd.not_isLeftStep h

/-- A leftward step is not a rightward step. -/
lemma IsLeftStep.not_isRightStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    ¬ IsRightStep u v := by simp only [isLeftStep_iff, isRightStep_iff] at h ⊢; omega

/-- A rightward step is not a downward step. -/
lemma IsRightStep.not_isDownStep {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    ¬ IsDownStep u v := fun hd ↦ hd.not_isRightStep h

/-- Every upward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsUpStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsUpStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨h.2.symm, Or.inr h.1⟩)

/-- Every downward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsDownStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsDownStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inr ⟨h.2.symm, Or.inl h.1⟩)

/-- Every leftward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsLeftStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsLeftStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨h.1.symm, Or.inr h.2⟩)

/-- Every rightward step is an edge of `Combinatorics.Grid.rectGridGraph`. -/
lemma IsRightStep.adj {m n : ℕ} {u v : Fin m × Fin n} (h : IsRightStep u v) :
    (rectGridGraph m n).Adj u v :=
  rectGridGraph_adj_iff.mpr (Or.inl ⟨h.1.symm, Or.inl h.2⟩)

/-- Exact directional partition of adjacency in `Combinatorics.Grid.rectGridGraph`: two cells are
adjacent if and only if the step $(u, v)$ is upward, downward, leftward, or rightward. -/
theorem rectGridGraph_adj_iff_step {m n : ℕ} {u v : Fin m × Fin n} :
    (rectGridGraph m n).Adj u v ↔
      IsUpStep u v ∨ IsDownStep u v ∨ IsLeftStep u v ∨ IsRightStep u v := by
  rw [rectGridGraph_adj_iff, isUpStep_iff, isDownStep_iff, isLeftStep_iff, isRightStep_iff]
  simp only [eq_comm (a := v.1), eq_comm (a := v.2)]
  tauto

end DirectionalSteps

/-- `Combinatorics.Grid.rectGridGraph` $m$ $n$ is preconnected for all $m, n \in \mathbb{N}$. -/
theorem preconnected_rectGridGraph (m n : ℕ) : (rectGridGraph m n).Preconnected := by
  rw [rectGridGraph_eq_boxProd]
  exact (SimpleGraph.preconnected_pathGraph m).boxProd (SimpleGraph.preconnected_pathGraph n)

/-- For nonempty dimensions ($m, n \ge 1$), `Combinatorics.Grid.rectGridGraph` $m$ $n$
is connected. -/
theorem connected_rectGridGraph {m n : ℕ} [NeZero m] [NeZero n] :
    (rectGridGraph m n).Connected :=
  ⟨preconnected_rectGridGraph m n⟩

end Combinatorics.Grid
