/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interface

/-! # Properness from intersection of open balls -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau

variable {X : Type*} [MetricSpace X]

/-- Strict triangle inequalities are sufficient for two open balls to meet. -/
def BallIntersection (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ {r s : ℝ}, 0 < r → 0 < s → dist x y < r+s →
    ∃ z, dist z x < r ∧ dist z y < s

namespace BallIntersection
variable (h : BallIntersection X)
include h

theorem expand (x : X) {r s δ : ℝ} (p : 0 ≤ r) (q : 0 < δ) (i : s < r + δ) :
    closedBall x s ⊆ thickening δ (closedBall x r) := by
  intro y hy
  rw [mem_thickening_iff]
  have z := (mem_closedBall.mp hy).trans_lt i
  rcases p.eq_or_lt with rfl|p
  · exact ⟨x,mem_closedBall_self le_rfl,by simpa using z⟩
  obtain ⟨w,a,b⟩ := h x y p q (by rwa [dist_comm])
  exact ⟨w,mem_closedBall.mpr a.le,by rwa [dist_comm]⟩

theorem radii_open [LocallyCompactSpace X] (x : X) :
    IsOpen {r : ℝ | IsCompact (closedBall x r)} := by
  apply Metric.isOpen_iff.mpr
  intro r hr
  change IsCompact (closedBall x r) at hr
  rcases lt_or_ge r 0 with p|p
  · refine ⟨-r,by linarith,?_⟩
    intro s hs
    rw [mem_ball,Real.dist_eq] at hs
    change IsCompact (closedBall x s)
    rw [closedBall_eq_empty.mpr (by linarith [(abs_lt.mp hs).2] : s < 0)]
    exact isCompact_empty
  obtain ⟨V,o,i,k⟩ := exists_isOpen_superset_and_isCompact_closure hr
  obtain ⟨δ,q,e⟩ := hr.exists_thickening_subset_open o i
  refine ⟨δ,q,?_⟩
  intro s hs
  rw [mem_ball,Real.dist_eq] at hs
  exact k.of_isClosed_subset isClosed_closedBall
    ((h.expand x p q (by linarith [(abs_lt.mp hs).2] : s < r+δ)).trans
      (e.trans subset_closure))

theorem radii_closed [CompleteSpace X] (x : X) :
    IsClosed {r : ℝ | IsCompact (closedBall x r)} := by
  apply isClosed_of_closure_subset
  intro r hr
  change IsCompact (closedBall x r)
  rcases lt_trichotomy r 0 with p|rfl|p
  · rw [closedBall_eq_empty.mpr p]
    exact isCompact_empty
  · rw [closedBall_zero]
    exact isCompact_singleton
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_iff.mpr ?_,
    isClosed_closedBall.isComplete⟩
  intro ε he
  obtain ⟨s,hs,i⟩ := Metric.mem_closure_iff.mp hr (min r (ε/2)) (by positivity)
  rw [Real.dist_eq,lt_min_iff] at i
  have a : 0 ≤ s := by linarith [(abs_lt.mp i.1).2]
  have b : r < s + ε/2 := by linarith [(abs_lt.mp i.2).2]
  change IsCompact (closedBall x s) at hs
  obtain ⟨t,k,j⟩ := totallyBounded_iff.mp hs.totallyBounded (ε/2) (by positivity)
  refine ⟨t,k,?_⟩
  intro y hy
  obtain ⟨z,hz,u⟩ := mem_thickening_iff.mp (h.expand x a (by positivity) b hy)
  obtain ⟨w,hw,v⟩ := mem_iUnion₂.mp (j hz)
  exact mem_iUnion₂.mpr ⟨w,hw,mem_ball.mpr (by linarith [mem_ball.mp v,dist_triangle y z w])⟩

theorem proper [LocallyCompactSpace X] [CompleteSpace X] : ProperSpace X := by
  constructor
  intro x r
  have e : IsClopen {s : ℝ | IsCompact (closedBall x s)} := ⟨h.radii_closed x,h.radii_open x⟩
  have t := e.eq_univ ⟨0,by simp⟩
  exact show r ∈ {s : ℝ | IsCompact (closedBall x s)} by rw [t]; exact mem_univ _

end BallIntersection
end LiYau
