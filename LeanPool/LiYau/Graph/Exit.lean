/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.MetricEdge

/-! # An exact exit formula from the infimum over walks -/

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

/-- Edge parameters mapping to the base point or lying at an endpoint. -/
def exits (i : ι) (y : X) := {s | s ∈ (G.edge i).dom ∧
  ((G.edge i).γ s = y ∨ (G.edge i).tip s)}

theorem finite_tips (i : ι) : {s | (G.edge i).tip s}.Finite := by
  rcases (G.edge i).shape with ⟨L,h,e⟩|e
  · refine (finite_singleton L |>.insert 0).subset fun s hs => ?_
    change (G.edge i).tip s at hs
    simp only [Edge.tip,e,interior_Icc,mem_Icc,mem_Ioo] at hs
    simp only [mem_insert_iff,mem_singleton_iff]
    grind
  refine (finite_singleton 0).subset fun s hs => ?_
  change (G.edge i).tip s at hs
  simp only [Edge.tip,e,interior_Ici,mem_Ici,mem_Ioi,not_lt] at hs
  exact le_antisymm hs.2 hs.1

theorem finite_exits (i : ι) (y : X) : (G.exits i y).Finite := by
  let S := {s | s ∈ interior (G.edge i).dom ∧ (G.edge i).γ s = y}
  have t : S.Subsingleton := fun _ h _ k =>
    (G.glue h.1 (interior_subset k.1) (h.2.trans k.2.symm)).2
  refine (t.finite.union (G.finite_tips i)).subset ?_
  rintro s ⟨a,b|b⟩
  · by_cases c : s ∈ interior (G.edge i).dom
    · exact .inl ⟨c,b⟩
    exact .inr ⟨a,c⟩
  exact .inr b

theorem walk_exit (w : Walk G.edge x y r) :
    ∀ {i : ι} {s : ℝ}, s ∈ (G.edge i).dom → (G.edge i).γ s = x →
      ∃ t ∈ G.exits i y, |s-t| + dist ((G.edge i).γ t) y ≤ r := by
  induction w with
  | stay x =>
    intro i s h e
    exact ⟨s,⟨h,.inl e⟩,by simp [e]⟩
  | @step y r j a b p q w ih =>
    intro i s h e
    by_cases t : s ∈ interior (G.edge i).dom
    · obtain ⟨rfl,rfl⟩ := G.glue t p e
      obtain ⟨u,h₁,h₂⟩ := ih q rfl
      exact ⟨u,h₁,by linarith [abs_sub_le s b u]⟩
    exact ⟨s,⟨h,.inr ⟨h,t⟩⟩,by simpa [e] using (Walk.step j p q w).bound⟩

theorem exit (h : s ∈ (G.edge i).dom) (y : X) :
    ∃ t ∈ G.exits i y, |s-t| + dist ((G.edge i).γ t) y = dist ((G.edge i).γ s) y := by
  let f (t : ℝ) := |s-t| + dist ((G.edge i).γ t) y
  have k : Continuous f :=
    (continuous_const.sub continuous_id).abs.add ((G.edge i).lip.continuous.dist continuous_const)
  obtain ⟨t,a,b⟩ := (G.finite_exits i y).isCompact.exists_isMinOn
    ⟨0,(G.edge i).start.1,.inr (G.edge i).start⟩ k.continuousOn
  refine ⟨t,a,le_antisymm (le_of_not_gt fun l => ?_) ((dist_triangle _ ((G.edge i).γ t) _).trans
    (add_le_add_left ((G.edge i).bound s t) _))⟩
  obtain ⟨r,p,w⟩ := G.approach _ _ _ l
  obtain ⟨u,d,e⟩ := G.walk_exit w h rfl
  exact p.not_ge ((b d).trans e)

end Network
end MetricGraph
end
end LiYau
