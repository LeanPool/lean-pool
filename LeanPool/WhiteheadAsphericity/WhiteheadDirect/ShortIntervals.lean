/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CollapseCharts

/-!
# Intervals before and after erasing letters

A copy of a surviving disk is indexed by the same lift number as before.
The path on its lower edge is constant on each of the deleted intervals,
including both endpoints. All copies use exactly the same subdivision.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

/-- Decide whether the letter of an original occurrence survives the deletion. -/
def keepPos (m : Model) (L : Finset (Fin m.letters)) (p : Fin m.positions) : Bool :=
  decide (m.X.letter (m.W.start p) ∉ L)

theorem filtered (j : Fin m.faces) :
    Deletion.shorten m.X L (P.tgt.presented.words j) =
      ((P.tgt.positions j).filter (keepPos m L)).map m.W.start := by
  change Deletion.shorten m.X L ((P.tgt.positions j).map m.W.start) = _
  rw [Deletion.shorten, List.filter_map]
  rfl

theorem filtered_ne (j : Fin m.faces)
    (short : Deletion.shorten m.X L (P.tgt.presented.words j) ≠ []) :
    (P.tgt.positions j).filter (keepPos m L) ≠ [] := by
  intro eq
  apply short
  rw [P.filtered, eq, List.map_nil]

theorem continuous_chart (A : Stage.{u}) (j : RelCWComplex.cell A.carrier 2) :
    Continuous (chart A j) := by
  let := A.internal
  exact continuousOn_iff_continuous_domRestrict.mp
    (RelCWComplex.continuousOn (C := (univ : Set A.carrier)) 2 j)

/-- The retained source disk chart before changing its boundary parametrization. -/
def before (j : Fin m.faces) (hj : j ∉ F) (k : Fin (m.X.k j)) :
    C(Disk 2, (P.sourceStage F L h).carrier) :=
  ⟨_, continuous_chart (P.sourceStage F L h) (P.newDisks F L h ⟨⟨j, k⟩, hj⟩)⟩

theorem erased_interval (j : Fin m.faces) (hj : j ∉ F) (k : Fin (m.X.k j))
    (p : Fin m.positions) (u v : List (Fin m.positions))
    (word : P.tgt.positions j = u ++ p :: v) (gone : keepPos m L p = false)
    (s t : I) (s0 : (v.length : ℝ) ≤ (s : ℝ) * (P.tgt.positions j).length)
    (s1 : (s : ℝ) * (P.tgt.positions j).length ≤ (v.length : ℝ) + 1)
    (t0 : (v.length : ℝ) ≤ (t : ℝ) * (P.tgt.positions j).length)
    (t1 : (t : ℝ) * (P.tgt.positions j).length ≤ (v.length : ℝ) + 1) :
    P.before F L h j hj k (Rose.square s 0) = P.before F L h j hj k (Rose.square t 0) := by
  have atZero (x : I) (x0 : (v.length : ℝ) ≤ (x : ℝ) * (P.tgt.positions j).length)
      (x1 : (x : ℝ) * (P.tgt.positions j).length ≤ (v.length : ℝ) + 1) :
      P.before F L h j hj k (Rose.square x 0) =
        P.sourceProj F L h (m.walk P.src.edge (m.disks.endAt p k.val) 0) := by
    let a : I := ⟨(x : ℝ) * (P.tgt.positions j).length - v.length,
      sub_nonneg.mpr x0, sub_le_iff_le_add'.mpr x1⟩
    have mem : m.X.letter (m.W.start p) ∈ L := by simpa [keepPos] using gone
    have eq := P.quotient_bottom F L h j hj k p u v word a x (add_sub_cancel _ _).symm
    rw [ite_eq_left mem] at eq
    exact eq
  exact (atZero s s0 s1).trans (atZero t t0 t1).symm

/-- An old unit interval has an actual point at every parameter value. -/
theorem time_exists {α : Type*} (l u : List α) (p : α) (v : List α) (word : l = u ++ p :: v)
    (t : I) : ∃ s : I, (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (t : ℝ) := by
  have le : v.length + 1 ≤ l.length := by simp [word]
  have lt : 0 < (l.length : ℝ) := by exact_mod_cast (show 0 < l.length by omega)
  have bound : (v.length : ℝ) + 1 ≤ (l.length : ℝ) := by exact_mod_cast le
  exact ⟨⟨(v.length + (t : ℝ)) / l.length, div_nonneg (add_nonneg (Nat.cast_nonneg _)
    t.property.1) lt.le, (div_le_one lt).mpr ((add_le_add_right t.property.2 _).trans bound)⟩,
    div_mul_cancel₀ _ lt.ne'⟩

end WhiteheadDirect.Model.Polygon
