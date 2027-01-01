/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import LeanPool.LiYau.Book.Flat

/-! # A single copy of the spine and the glued distance -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}

/-- A point of the book with a page index and a nonnegative normal coordinate. -/
structure Point (N d : ℕ) where
  /-- The page index, with index zero reserved for points on the spine. -/
  idx : Fin N
  /-- The tangential and normal coordinates of the point in its page. -/
  flat : Flat d
  nonneg : 0 ≤ flat.snd
  spine : flat.snd = 0 → idx.val = 0

variable {x y : Point N d}

/-- Represent a point in the indicated page by reflecting points of other pages. -/
def view (x : Point N d) (i : Fin N) := if x.idx = i then x.flat else mirror x.flat

@[simp] theorem view_self (x : Point N d) : view x x.idx = x.flat := by simp [view]

theorem view_injective : Function.Injective (view (N := N) (d := d)) := by
  rintro ⟨i,u,a,b⟩ ⟨j,v,c,e⟩ h
  have t := congrFun h i
  simp only [view,ite_true] at t
  by_cases q : j = i
  · subst j
    simp at t
    subst v
    rfl
  rw [ite_eq_right_iff.mpr (fun l => (q l).elim)] at t
  have m := congrArg WithLp.snd t
  rw [mirror_snd] at m
  exact (q (Fin.ext ((e (by linarith)).trans (b (by linarith)).symm))).elim

instance : MetricSpace (Point N d) := MetricSpace.induced view view_injective inferInstance
instance : MeasurableSpace (Point N d) := borel _
instance : BorelSpace (Point N d) := ⟨rfl⟩

theorem view_le (x y : Point N d) (i : Fin N) : dist (view x i) (view y i) ≤ dist x y :=
  dist_le_pi_dist (view x) (view y) i

theorem distance (x y : Point N d) : dist x y = dist x.flat (view y x.idx) := by
  refine le_antisymm ?_ (by simpa using view_le x y x.idx)
  refine (dist_pi_le_iff (r := dist x.flat (view y x.idx)) (f := view x) (g :=
    view y) dist_nonneg).mpr fun i => ?_
  by_cases h : x.idx = i
  · subst i; simp
  by_cases e : y.idx = x.idx
  · simp [view,e,h,mirror_isometry.dist_eq]
  simp only [view,h,e,ite_false]
  split
  · exact (mirror_swap _ _).le
  rw [mirror_isometry.dist_eq]
  exact mirror_gap x.nonneg y.nonneg

theorem flat_lip : LipschitzWith 1 (Point.flat (N := N) (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [distance,NNReal.coe_one,one_mul,view]
  split
  · exact le_rfl
  exact mirror_gap x.nonneg y.nonneg

end
end LiYau.Book
