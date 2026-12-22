/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Exit

/-! # Covering a metric graph ball by compact coordinate intervals -/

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

/-- The portions of an edge within the chosen parameter distance of its finite ends. -/
def ends (i : ι) (r : ℝ) :=
  (G.edge i).γ '' Icc 0 r ∪
    (G.edge i).γ '' Icc (sSup (G.edge i).dom - r) (sSup (G.edge i).dom)

theorem near_end {t : ℝ} (a : s ∈ (G.edge i).dom) (b : (G.edge i).tip t) (h : |s - t| ≤ r) :
    (G.edge i).γ s ∈ G.ends i r := by
  rcases (G.edge i).tip_cases b with e|⟨L,p,f,e⟩
  · rw [e,sub_zero,abs_of_nonneg ((G.edge i).nonneg a)] at h
    exact .inl ⟨s,⟨(G.edge i).nonneg a,h⟩,rfl⟩
  rw [e,abs_le] at h
  rw [f] at a
  right
  rw [f,csSup_Icc p.le]
  exact ⟨s,⟨by linarith,a.2⟩,rfl⟩

theorem cover_ball (x : X) (r : ℝ) : ∃ (i : ι) (s : ℝ),
    closedBall x r ⊆ (G.edge i).γ '' Icc (s-r) (s+r) ∪ ⋃ j, G.ends j r := by
  obtain ⟨i,s,a,b⟩ := G.cover x
  refine ⟨i,s,?_⟩
  intro y h
  obtain ⟨j,u,c,e⟩ := G.cover y
  subst y
  obtain ⟨v,⟨d,w⟩,k⟩ := G.exit c x
  have t := (le_add_of_nonneg_right (dist_nonneg (x := (G.edge j).γ v) (y := x)) :
    |u-v| ≤ _).trans (k.le.trans (mem_closedBall.mp h))
  by_cases q : v ∈ interior (G.edge j).dom
  · have l := w.resolve_right (fun g => g.2 q)
    obtain ⟨rfl,rfl⟩ := G.glue q a (l.trans b.symm)
    left
    rw [abs_le] at t
    exact ⟨u,⟨by linarith,by linarith⟩,rfl⟩
  exact .inr (mem_iUnion.mpr ⟨j,G.near_end c ⟨d,q⟩ t⟩)

include G in
theorem proper [Finite ι] : ProperSpace X := by
  constructor
  intro x r
  obtain ⟨i,s,b⟩ := G.cover_ball x r
  have k (j) : IsCompact (G.ends j r) :=
    (isCompact_Icc.image (G.edge j).lip.continuous).union
      (isCompact_Icc.image (G.edge j).lip.continuous)
  exact ((isCompact_Icc.image (G.edge i).lip.continuous).union
    (isCompact_iUnion k)).of_isClosed_subset isClosed_closedBall b

end Network
end MetricGraph
end
end LiYau
