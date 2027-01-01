/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Graph.Cover
public import LeanPool.LiYau.BallGeodesic

/-! # Geodesics from interpolation on near-minimizing walks -/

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

theorem walk_split {E : ι → Edge X} (w : Walk E x y r) :
    ∀ a : ℝ, 0 ≤ a → a ≤ r → ∃ z, dist x z ≤ a ∧ dist z y ≤ r-a := by
  induction w with
  | stay x =>
    intro a h i
    exact ⟨x,by simpa,by simpa⟩
  | @step y r j s t p q w ih =>
    intro a h i
    rcases le_total a |s-t| with e|e
    · have b : ∃ v, |s-v| = a ∧ |v-t| = |s-t|-a := by
        rcases le_total s t with m|m
        · rw [abs_of_nonpos (sub_nonpos.mpr m)] at e ⊢
          refine ⟨s+a,?_,?_⟩ <;> rw [abs_of_nonpos (by linarith)] <;> linarith
        rw [abs_of_nonneg (sub_nonneg.mpr m)] at e ⊢
        refine ⟨s-a,?_,?_⟩ <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      obtain ⟨v,j₁,j₂⟩ := b
      exact ⟨(E j).γ v,((E j).bound s v).trans_eq j₁,
        (dist_triangle _ ((E j).γ t) _).trans (by linarith [(E j).bound v t,w.bound])⟩
    obtain ⟨z,l,m⟩ := ih (a-|s-t|) (by linarith) (by linarith)
    exact ⟨z,(dist_triangle _ ((E j).γ t) _).trans (by linarith [(E j).bound s t]),by linarith⟩

include G
theorem intersect : BallIntersection X := by
  intro x y r s p q i
  obtain ⟨l,h,w⟩ := G.approach x y _ i
  by_cases b : l < s
  · exact ⟨x,by simpa,w.bound.trans_lt b⟩
  obtain ⟨a,j,k⟩ := exists_between (show l-s < min l r by rw [lt_min_iff];constructor <;> linarith)
  rw [lt_min_iff] at k
  obtain ⟨z,d,e⟩ := walk_split w a (by linarith) k.1.le
  exact ⟨z,by rw [dist_comm]; exact d.trans_lt k.2,by linarith⟩

theorem geodesic [Finite ι] : GeodesicSpace X := by
  let : ProperSpace X := G.proper
  exact G.intersect.geodesic

end Network
end MetricGraph
end
end LiYau
