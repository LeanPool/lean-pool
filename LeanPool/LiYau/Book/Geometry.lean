/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Fold
public import LeanPool.LiYau.BallGeodesic

/-! # The glued metric is proper and geodesic -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

@[simp] theorem pair_self (x : Point N d) (j : Fin N) : pair x.idx j x.flat = x := by
  rw [pair_pos _ _ x.nonneg,put_self]

@[simp] theorem pair_other (y : Point N d) (i : Fin N) : pair i y.idx (view y i) = y := by
  rw [view]
  split
  · subst i; exact pair_self _ _
  rw [pair_flip,pair_self]

theorem pair_bound (i j : Fin N) (u v : Flat d) : dist (pair i j u) (pair i j v) ≤ dist u v := by
  simpa using (pair_lip i j).dist_le_mul u v

instance : ProperSpace (Point N d) := by
  constructor
  intro x r
  let K := closedBall x.flat r
  have b : IsCompact (⋃ i : Fin N, fold i '' K) :=
    isCompact_iUnion fun i => (isCompact_closedBall _ _).image (pair_lip i i).continuous
  refine b.of_isClosed_subset isClosed_closedBall fun y h => ?_
  refine mem_iUnion.mpr ⟨y.idx,y.flat,?_,pair_self y y.idx⟩
  exact mem_closedBall.mpr ((show dist y.flat x.flat ≤ dist y x by
    simpa using flat_lip.dist_le_mul y x).trans (mem_closedBall.mp h))

instance : GeodesicSpace (Point N d) := by
  apply BallIntersection.geodesic
  intro x y r s p q h
  rw [distance,add_comm] at h
  obtain ⟨u,i,j⟩ := exists_dist_lt_lt p q h
  refine ⟨pair x.idx y.idx u,?_,?_⟩
  · rw [dist_comm]
    simpa using (pair_bound x.idx y.idx _ _).trans_lt i
  simpa using (pair_bound x.idx y.idx _ _).trans_lt j

theorem fold_open (i : Fin N) (h : u ∈ upper d) : (fold i u).idx = i := by
  have j : 0 < u.snd := h
  rw [fold,pair_pos _ _ j.le]
  simp [put,j.ne']

theorem fold_mem (i : Fin N) (h : 0 ≤ u.snd) : (fold i u).flat = u := by
  rw [fold,pair_pos _ _ h,put_flat]

theorem same_near (x : Point N d) (h : dist y x < x.flat.snd) : y.idx = x.idx := by
  by_contra e
  have j := snd_lip.dist_le_mul x.flat (view y x.idx)
  rw [← distance,dist_comm x y,view,ite_eq_right_iff.mpr (fun k => (e k).elim),
    Real.dist_eq,mirror_snd,NNReal.coe_one,one_mul] at j
  linarith [le_abs_self (x.flat.snd - -y.flat.snd),y.nonneg]

end
end LiYau.Book
