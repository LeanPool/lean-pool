/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Points
public import LeanPool.KPZDirectedLandscape.TASEP.Array.SortedRows
public import Mathlib.Data.Fintype.Prod
import Mathlib.Probability.ConditionalProbability

/-! A subset of the optional sites is equivalent to a family of finite site sets. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The selected sites at one level of an optional subset. -/
noncomputable def rectangleRowSites {N : ℕ} {L U : ℤ}
    (S : Finset (RectanglePoint N L U)) (n : Fin N) : Finset ↥(Finset.Icc L U) :=
  Finset.univ.filter fun z => (n, z) ∈ S

open Classical in
@[simp] theorem mem_rectangleRowSites {N : ℕ} {L U : ℤ}
    {S : Finset (RectanglePoint N L U)} {n : Fin N} {z : ↥(Finset.Icc L U)} :
    z ∈ rectangleRowSites S n ↔ (n, z) ∈ S := by
  simp [rectangleRowSites]

open Classical in
/-- Collect the site sets of all levels into one optional subset. -/
noncomputable def rectangleSites {N : ℕ} {L U : ℤ}
    (rows : Fin N → Finset ↥(Finset.Icc L U)) : Finset (RectanglePoint N L U) :=
  Finset.univ.filter fun p => p.2 ∈ rows p.1

open Classical in
@[simp] theorem mem_rectangleSites {N : ℕ} {L U : ℤ}
    {rows : Fin N → Finset ↥(Finset.Icc L U)} {p : RectanglePoint N L U} :
    p ∈ rectangleSites rows ↔ p.2 ∈ rows p.1 := by
  simp [rectangleSites]

open Classical in
@[simp] theorem rectangleRowSites_rectangleSites {N : ℕ} {L U : ℤ}
    (rows : Fin N → Finset ↥(Finset.Icc L U)) (n : Fin N) :
    rectangleRowSites (rectangleSites rows) n = rows n := by
  ext z
  simp

open Classical in
@[simp] theorem rectangleSites_rectangleRowSites {N : ℕ} {L U : ℤ}
    (S : Finset (RectanglePoint N L U)) : rectangleSites (rectangleRowSites S) = S := by
  ext p
  rcases p with ⟨n, z⟩
  simp

open Classical in
/-- The layer counts of an increasing triangular array. -/
def rectangleBalanced {N : ℕ} {L U : ℤ} (S : Finset (RectanglePoint N L U)) : Prop :=
  ∀ n : Fin N, (rectangleRowSites S n).card = n.val + 1

open Classical in
/-- Increasing arrays in the rectangle, with their bounds and row order. -/
abbrev RectangleSortedArray (N : ℕ) (L U : ℤ) :=
  {A : ParticleArray N // A ∈ rectangleArrays N L U ∧ ∀ n, StrictMono (A n)}

open Classical in
/-- Read off the increasing rows from a balanced subset. -/
noncomputable def rectangleSortedArrayEquiv (N : ℕ) (L U : ℤ) :
    RectangleSortedArray N L U ≃ {S : Finset (RectanglePoint N L U) // rectangleBalanced S} :=
  (arrayRectangleRowsEquiv N L U).trans
    { toFun := fun rows =>
        ⟨rectangleSites (fun n => (rows n).val), fun n => by
          rw [rectangleRowSites_rectangleSites]
          exact (rows n).property⟩
      invFun := fun S n => ⟨rectangleRowSites S.val n, S.property n⟩
      left_inv := fun rows => by
        funext n
        apply Subtype.ext
        exact rectangleRowSites_rectangleSites _ _
      right_inv := fun S => Subtype.ext (rectangleSites_rectangleRowSites S.val) }

open Classical in
/-- Membership in the encoded subset is membership in the corresponding array row. -/
theorem mem_rectangleSortedArrayEquiv {N : ℕ} {L U : ℤ} (A : RectangleSortedArray N L U)
    (p : RectanglePoint N L U) :
    p ∈ (rectangleSortedArrayEquiv N L U A).val ↔ arrayHasPoint A.val (p.1, p.2.val) := by
  change p ∈ rectangleSites (fun n => (arrayRectangleRowsEquiv N L U A n).val) ↔ _
  rw [mem_rectangleSites]
  exact mem_arrayRectangleRowsEquiv A p.1 p.2

end KPZDirectedLandscape.TASEP
