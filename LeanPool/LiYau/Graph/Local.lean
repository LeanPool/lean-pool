/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Distance
public import LeanPool.LiYau.Tree.Local

/-! # Local four-point geometry from radial coordinates -/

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

/-- Twice the common initial travel represented by the local tree distance formula. -/
def shared (x y z : X) := dist y x + dist z x - dist y z

variable {G}
theorem Small.triple (h : G.Small x r) (p : y ∈ ball x r) (q : z ∈ ball x r)
    (w : u ∈ ball x r) :
    shared x y z ≤ shared x y u ∨ shared x u z ≤ shared x y u := by
  by_contra! e
  have b : 0 ≤ shared x y u := by
    unfold shared
    linarith [dist_triangle y x u,dist_comm u x]
  obtain ⟨a⟩ := h.arm p
  obtain ⟨c⟩ := h.arm q
  obtain ⟨d⟩ := h.arm w
  have j := h.short p q a c (sub_pos.mp (b.trans_lt e.1))
  have k := h.short w q d c (sub_pos.mp (b.trans_lt e.2))
  have f := same_label a d (j.trans k.symm)
  unfold shared at e
  rw [f] at e
  rcases le_total (dist y x) (dist u x) with i|i
  · rw [abs_of_nonpos (sub_nonpos.mpr i)] at e
    linarith [dist_triangle z y x,dist_comm z y]
  rw [abs_of_nonneg (sub_nonneg.mpr i)] at e
  linarith [dist_triangle z u x,dist_comm z u]

theorem Small.branch (h : G.Small x r) : Tree.Branching x r := by
  intro a i b j c k d l
  have u := h.triple i k j
  have v := h.triple i l j
  have w := h.triple k i l
  have m := h.triple k j l
  unfold shared at u v w m
  rw [dist_comm c a,dist_comm d a] at w
  rw [dist_comm c b,dist_comm d b] at m
  by_contra! n
  rw [max_lt_iff] at n
  rcases u with h₁|h₁ <;> rcases v with h₂|h₂ <;> rcases w with h₃|h₃ <;>
    rcases m with h₄|h₄ <;> linarith

include G in
theorem localTree [Finite ι] : Tree.LocalTree X := by
  intro x
  obtain ⟨r,h⟩ := G.small x
  exact ⟨r,h.pos,h.branch⟩

end Network
end MetricGraph
end
end LiYau
