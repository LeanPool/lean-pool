/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Segment

/-! # Local four-point geometry and stability of interior points -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


/-- The tree four-point inequality for points in a fixed open metric ball. -/
def Branching (x : X) (r : ℝ) : Prop :=
  ∀ a ∈ ball x r, ∀ b ∈ ball x r, ∀ c ∈ ball x r, ∀ d ∈ ball x r,
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)

/-- The four-point inequality holds in a sufficiently small ball around each point. -/
def LocalTree (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r > 0, Branching x r

theorem FourPoint.localTree (p : FourPoint X) : LocalTree X :=
  fun _ => ⟨1,one_pos,fun a _ b _ c _ d _ => p a b c d⟩

theorem Branching.move (p : Branching x r) (a : y ∈ ball x r) (b : z ∈ ball x r)
    (c : u ∈ ball x r) (e : dist y z = dist y x + dist z x) (t : dist y u < dist y x) :
    dist u z = dist u x + dist z x := by
  have j := p y a z b x (mem_ball_self (pos_of_mem_ball a)) u c
  rw [dist_comm x u,dist_comm z u] at j
  rcases le_max_iff.mp j with h|h
  · linarith [dist_triangle u x z,dist_comm z x]
  linarith [dist_nonneg (x := u) (y := x)]

theorem Branching.contains (p : Branching x r) (A : Segment X)
    (a : 0 < dist (A.γ 0) x) (b : 0 < dist (A.γ A.len) x)
    (e : A.len = dist (A.γ 0) x + dist (A.γ A.len) x)
    (h : A.len + dist (A.γ 0) x < r) : x ∈ A.inside := by
  let t := dist (A.γ 0) x
  have i : t ∈ Ioo 0 A.len := ⟨a,by dsimp [t];linarith⟩
  have j := A.unit le_rfl i.1.le i.2.le
  have k := A.unit i.1.le i.2.le le_rfl
  have l := p (A.γ 0) (mem_ball.mpr (by linarith)) (A.γ A.len)
    (mem_ball.mpr (by linarith)) x (mem_ball_self (by linarith)) (A.γ t)
    (mem_ball.mpr (by linarith [dist_triangle (A.γ t) (A.γ 0) x,dist_comm (A.γ t) (A.γ 0)]))
  rw [A.ends,dist_comm (A.γ A.len) (A.γ t),dist_comm x] at l
  refine ⟨t,i,dist_le_zero.mp ?_⟩
  dsimp [t] at *
  rcases le_max_iff.mp l with q|q <;> linarith


theorem sides {A : Segment X} (h : x ∈ A.inside) (a : 0 < r) :
    ∃ (s : ℝ) (u v : X), 0 < s ∧ 8*s < r ∧ dist u x = s ∧ dist v x = s ∧ dist u v = 2*s := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨s,p,q⟩ := exists_between (show 0 < min t (min (A.len-t) (r/8)) by
    exact lt_min ht.1 (lt_min (sub_pos.mpr ht.2) (by positivity)))
  simp only [lt_min_iff] at q
  refine ⟨s,A.γ (t-s),A.γ (t+s),p,by linarith,?_,?_,?_⟩
  · rw [A.unit (by linarith) (by linarith) ht.2.le]; ring
  · rw [dist_comm,A.unit ht.1.le (by linarith) (by linarith)]; ring
  rw [A.unit (by linarith) (by linarith) (by linarith)]; ring

theorem perturb (p : Branching x r) (a : 0 < s) (b : 8 * s < r)
    (i : dist y x = s) (j : dist z x = s) (k : dist y z = 2 * s)
    (m : dist y u < s / 2) (n : dist z v < s / 2) :
    u ≠ v ∧ ∀ A : Segment X, A.γ 0 = u → A.γ A.len = v → x ∈ A.inside := by
  have c := dist_triangle y u x
  have d := dist_triangle z v x
  have e := dist_triangle u y x
  have f := dist_triangle v z x
  rw [dist_comm u y] at e
  rw [dist_comm v z] at f
  have g : u ∈ ball x r := mem_ball.mpr (by linarith)
  have l : z ∈ ball x r := mem_ball.mpr (by linarith)
  have w := p.move (mem_ball.mpr (show dist y x < r by linarith)) l g (by linarith) (by linarith)
  rw [dist_comm u z] at w
  have o := p.move l g (mem_ball.mpr (show dist v x < r by linarith)) (by linarith) (by linarith)
  rw [dist_comm v u] at o
  refine ⟨dist_pos.mp (by linarith),fun A h t => p.contains A ?_ ?_ ?_ ?_⟩ <;>
    have F := A.ends <;> rw [h,t] at F <;> simp only [h,t] <;> linarith

end Tree
end
end LiYau
