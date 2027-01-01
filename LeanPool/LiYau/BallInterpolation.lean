/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BallProper

/-! # Exact interpolation between endpoints and on finite time grids -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau

variable {X : Type*} [MetricSpace X]

namespace BallIntersection

variable [ProperSpace X] (h : BallIntersection X)
include h

theorem interpolate (x y : X) {r s : ℝ} (p : 0 ≤ r) (q : 0 ≤ s) (t : dist x y ≤ r + s) :
    ∃ z, dist x z ≤ r ∧ dist z y ≤ s := by
  let f := fun z => max (dist z x - r) (dist z y - s)
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨z,_,e⟩ := (isCompact_closedBall x (r+1)).exists_isMinOn
    ⟨x,mem_closedBall_self (by linarith)⟩ c.continuousOn
  have b : f z ≤ 0 := by
    by_contra! i
    obtain ⟨ε,a,l⟩ := exists_between (lt_min zero_lt_one i)
    obtain ⟨w,j,k⟩ := h x y (show 0 < r+ε by linarith) (show 0 < s+ε by linarith)
      (by linarith)
    have m : f w < ε := max_lt (by linarith) (by linarith)
    exact (lt_min_iff.mp l).2.not_ge ((e (show w ∈ closedBall x (r+1) from
      mem_closedBall.mpr (by linarith [(lt_min_iff.mp l).1]))).trans m.le)
  exact ⟨z,by rw [dist_comm]; exact sub_nonpos.mp (max_le_iff.mp b).1,
    sub_nonpos.mp (max_le_iff.mp b).2⟩

/-- The closed unit interval used to parameterize paths. -/
abbrev Time := Icc (0:ℝ) 1

theorem finite_grid (D : ℝ) (p : 0 ≤ D) (y : X) (T : Finset Time) (x : X) (a : ℝ)
    (b : ∀ i ∈ T, a ≤ (i : ℝ)) (r : dist x y ≤ D * (1 - a)) :
    ∃ g : Time → X,
      (∀ i ∈ T, dist x (g i) ≤ D * ((i:ℝ)-a) ∧ dist (g i) y ≤ D * (1-(i:ℝ))) ∧
      ∀ i ∈ T, ∀ j ∈ T, (i:ℝ) ≤ j → dist (g i) (g j) ≤ D * ((j:ℝ)-i) := by
  classical
  induction T using Finset.induction_on_min generalizing a x with
  | empty => exact ⟨fun _ => x,by simp⟩
  | insert i T hi ih =>
    have ai := b i (Finset.mem_insert_self _ _)
    obtain ⟨z,u,v⟩ := h.interpolate x y
      (mul_nonneg p (sub_nonneg.mpr ai))
      (mul_nonneg p (sub_nonneg.mpr i.property.2)) (by linarith)
    obtain ⟨g,e,k⟩ := ih z i (fun j hj => (hi j hj).le) v
    let f := fun t => if t = i then z else g t
    have fi : f i = z := ite_eq_left rfl
    have fj {j} (hj : j ∈ T) : f j = g j := ite_eq_right (hi j hj).ne'
    refine ⟨f,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rwa [fi,and_iff_left v]
      rw [fj hj]
      exact ⟨(dist_triangle x z (g j)).trans (by linarith [(e j hj).1]),(e j hj).2⟩
    intro j hj l hl hjl
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rcases Finset.mem_insert.mp hl with rfl|hl
      · simp
      rw [fi,fj hl]
      exact (e l hl).1
    rcases Finset.mem_insert.mp hl with rfl|hl
    · rename_i hJ
      exact ((hi j hJ).not_ge hjl).elim
    rw [fj hj,fj hl]
    exact k j hj l hl hjl

end BallIntersection
end LiYau
