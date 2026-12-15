/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-! # Separation estimates for paths with opposite arrival-time bounds -/

public section

open Set Metric

namespace FPPFluctuations.Strip

/-- An incoming path can meet an outgoing path only near the outgoing path's origin. -/
theorem top_mem_ball_of_opposite_bounds {X : Type*} [MetricSpace X]
    {m E e R : ℝ} {a b x : X} {D : X → ℝ} (hm : 0 < m)
    (hE : |D a - D b| ≤ e) (hR : 2 * E + e < m * R)
    (hin : D x ≤ D a + E - m * dist a x)
    (hout : D b + m * dist b x - E ≤ D x) :
    x ∈ ball b R := by
  have hda := (le_abs_self (D a - D b)).trans hE
  have hdist : 0 ≤ m * dist a x := mul_nonneg hm.le dist_nonneg
  apply mem_ball.mpr
  rw [dist_comm, ← mul_lt_mul_iff_right₀ hm]
  linarith only [hda, hdist, hR, hin, hout]

/-- A path with a one-sided arrival-time bound stays away from the other disk when the centers
are sufficiently far apart. The inequalities with both signs permit either direction of travel. -/
theorem top_disjoint_closedBall_of_arrival_bounds {X : Type*} [MetricSpace X] {P : Set X}
    {m M E e R : ℝ} {a b : X} {D : X → ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (he : |D a - D b| ≤ e) (hsep : E + e + M * R < m * (dist a b - R))
    (hD : ∀ x ∈ P, |D x - D b| ≤ M * dist x b)
    (hprogress : ∀ x ∈ P, D x ≤ D a + E - m * dist a x ∨
      D a + m * dist a x - E ≤ D x) :
    Disjoint P (closedBall b R) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hxb
  have hd := mem_closedBall.mp hxb
  have htri := dist_triangle a x b
  have h₁ := mul_le_mul_of_nonneg_left (show dist a b - R ≤ dist a x by
    linarith only [hd, htri]) hm
  have h₂ := (hD x hx).trans (mul_le_mul_of_nonneg_left hd hM)
  obtain ⟨hl, hu⟩ := abs_le.mp h₂
  obtain ⟨hal, hau⟩ := abs_le.mp he
  rcases hprogress x hx with hi | ho
  · linarith only [hi, hl, hau, h₁, hsep]
  · linarith only [ho, hu, hal, h₁, hsep]

end FPPFluctuations.Strip
