/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Exit

/-! # Short radial coordinates near any point of a finite metric graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace MetricGraph
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

variable {ι : Type*} {a b c d : ℝ}
namespace Network
variable (G : Network ι X) {i j : ι}

/-- The local radius conditions that rule out short excursions between distinct graph edges. -/
structure Small (x : X) (r : ℝ) : Prop where
  pos : 0 < r
  unique : ∀ i, ∀ b ∈ G.exits i x, dist ((G.edge i).γ b) x < 4*r → (G.edge i).γ b = x
  apart : ∀ i, ∀ b ∈ G.exits i x, ∀ d ∈ G.exits i x, |b-d| < 4*r → b = d

theorem small [Finite ι] (x : X) : ∃ r : ℝ, G.Small x r := by
  have t {p : ℝ} (h : 0 < p) : ∀ᶠ r in 𝓝[>] (0:ℝ), ¬ p < 4*r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < p/4 by positivity))] with r hr
    change r < p/4 at hr
    linarith
  have b : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∀ b ∈ G.exits i x,
      dist ((G.edge i).γ b) x < 4*r → (G.edge i).γ b = x := by
    refine eventually_all.mpr fun i => (G.finite_exits i x).eventually_all.mpr fun s _ => ?_
    by_cases e : (G.edge i).γ s = x
    · exact Eventually.of_forall fun _ _ => e
    exact (t (dist_pos.mpr e)).mono fun _ h l => (h l).elim
  have d : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∀ b ∈ G.exits i x, ∀ d ∈ G.exits i x,
      |b-d| < 4*r → b = d := by
    refine eventually_all.mpr fun i => (G.finite_exits i x).eventually_all.mpr fun s _ =>
      (G.finite_exits i x).eventually_all.mpr fun u _ => ?_
    by_cases e : s = u
    · exact Eventually.of_forall fun _ _ => e
    exact (t (abs_pos.mpr (sub_ne_zero.mpr e))).mono fun _ h l => (h l).elim
  obtain ⟨r,p,q,w⟩ := (eventually_mem_nhdsWithin.and (b.and d)).exists
  exact ⟨r,p,q,w⟩

/-- The part of an edge reaching the given point from an exit at the base point. -/
structure Arm (x y : X) where
  /-- The edge containing this arm. -/
  idx : ι
  /-- The parameter of the exit from which the arm starts. -/
  tip : ℝ
  /-- The edge parameter of the point reached by the arm. -/
  pt : ℝ
  origin : tip ∈ G.exits idx x
  center : (G.edge idx).γ tip = x
  onEdge : pt ∈ (G.edge idx).dom
  val : (G.edge idx).γ pt = y
  radius : |pt-tip| = dist y x

variable {G}
theorem Small.arm (h : G.Small x r) (a : y ∈ ball x r) : Nonempty (G.Arm x y) := by
  obtain ⟨i,s,j,k⟩ := G.cover y
  subst y
  obtain ⟨t,b,e⟩ := G.exit j x
  have p := h.unique i t b (by linarith [mem_ball.mp a,abs_nonneg (s-t),h.pos])
  rw [p,dist_self,add_zero] at e
  exact ⟨i,t,s,b,p,j,rfl,e⟩

theorem Small.internal (h : G.Small x r) (a : y ∈ ball x r) (n : y ≠ x)
    (j : s ∈ (G.edge i).dom) (e : (G.edge i).γ s = y) : s ∈ interior (G.edge i).dom := by
  by_contra l
  exact n (e.symm.trans (h.unique i s ⟨j,.inr ⟨j,l⟩⟩ (by rw [e];linarith [mem_ball.mp a,h.pos])))

end Network
end MetricGraph
end
end LiYau
