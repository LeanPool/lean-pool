/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Neighborhood

/-! # Uniform finite nets for products in a balanced subgroup -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau.Balanced
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

theorem power_net [IsIsometricSMul X X] (a : UniformConjugation X)
    {K : Set (X × ℝ)} (k : IsCompact K) (i : Improves K) {ε : ℝ} (p : 0 < ε) :
    ∃ S : Finset X, ∀ n : ℕ, ∀ x t, (x,t) ∈ cost K (n+1) →
      ∃ z ∈ S, dist x (z^(n+1)) ≤ ((n:ℝ)+1)*ε := by
  obtain ⟨s,l,m⟩ := Metric.mem_nhds_iff.mp (a (ball 1 ε) (ball_mem_nhds _ p))
  let T := Prod.fst '' K
  obtain ⟨S,j⟩ := (k.image continuous_fst).elim_finite_subcover
    (fun z : T => ball (z:X) s) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self l⟩)
  classical
  refine ⟨S.image Subtype.val,fun n x t h => ?_⟩
  obtain ⟨y,w,r,rfl⟩ := power k i h
  obtain ⟨z,hz,h₁⟩ := mem_iUnion₂.mp (j (show y ∈ T from ⟨(y,w),r,rfl⟩))
  have v : (z:X)⁻¹*y ∈ ball (1:X) s := by
    rw [mem_ball,← dist_mul_left (z:X),mul_inv_cancel_left,mul_one];exact h₁
  refine ⟨z,Finset.mem_image_of_mem _ hz,?_⟩
  rw [dist_comm,← Nat.cast_succ]
  exact powers (x:=(z:X)) (y:=y) (ε:=ε) (m v) _

/-- A fixed neighborhood in which products of any given length have bounded covering number
at every fixed fraction of that length. -/
def Net (Z : Subgroup X) (U : Set X) : Prop :=
  ∀ ε > (0:ℝ), ∃ S : Finset X, ∀ n : ℕ, ∀ l : List X, l.length = n+1 →
    (∀ x ∈ l, x ∈ Z ∧ x ∈ U) → ∃ z ∈ S, dist l.prod (z^(n+1)) ≤ ((n:ℝ)+1)*ε

theorem subgroup_net [IsIsometricSMul X X] (Z : Subgroup X) [LocallyCompactSpace Z]
    (a : UniformConjugation Z) (c : LocalCost Z)
    (s : ∀ U ∈ 𝓝 (1 : Z), (fun z => z * z) '' U ∈ 𝓝 (1 : Z)) :
    ∃ U ∈ 𝓝 (1:X), Net Z U := by
  have : IsIsometricSMul Z Z := ⟨fun z => Isometry.of_dist_eq fun x y =>
    dist_mul_left (z:X) (x:X) (y:X)⟩
  obtain ⟨K,k,i,b⟩ := neighborhood a s c
  rw [nhds_subtype] at b
  obtain ⟨U,u,v⟩ := Filter.mem_comap.mp b
  have f (l : List X) (h : ∀ x ∈ l, x ∈ Z ∧ x ∈ U) :
      ∃ y : Z, (y:X) = l.prod ∧ ∃ t, (y,t) ∈ cost K l.length := by
    induction l with
    | nil => exact ⟨1,rfl,0,rfl⟩
    | cons x l ih =>
      obtain ⟨m,n⟩ := h x (by simp)
      obtain ⟨y,r,w,g⟩ := ih (fun z j => h z (by simp [j]))
      obtain ⟨⟨z,t⟩,e,j⟩ := v (show (⟨x,m⟩:Z) ∈ Subtype.val ⁻¹' U from n)
      change z = _ at j
      subst z
      exact ⟨_,by rw [List.prod_cons,← r];rfl,_,cons e g⟩
  classical
  refine ⟨U,u,fun ε p => ?_⟩
  obtain ⟨S,t⟩ := power_net a k i p
  refine ⟨S.image Subtype.val,fun n l j h => ?_⟩
  obtain ⟨y,r,w,g⟩ := f l h
  rw [j] at g
  obtain ⟨z,k,d⟩ := t n y w g
  exact ⟨z,Finset.mem_image_of_mem _ k,by rw [← r,← Subgroup.coe_pow];exact d⟩

end
end LiYau.Balanced
