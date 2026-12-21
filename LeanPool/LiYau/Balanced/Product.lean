/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Net

/-! # Small products in a normal part and a balanced subgroup -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau.Balanced
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

variable [IsIsometricSMul X X] {δ ε : ℝ} {S U : Set X} {Z : Subgroup X}

/-- A factorization of small group elements with one factor in the subgroup and one with
controlled conjugates. -/
def Small (S : Set X) (Z : Subgroup X) (U : Set X) (δ : ℝ) : Prop :=
  ∀ x : X, dist x 1 < δ → ∃ y z, x = y*z ∧ z ∈ Z ∧ z ∈ U ∧ ∀ g ∈ Z, g*y*g⁻¹ ∈ S

/-- Uniform bounds on the number of linearly growing balls needed to cover products of
elements of the set. -/
def Cover (S : Set X) : Prop :=
  ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ T : Finset X, T.card ≤ M ∧
    ∀ l : List X, l.length = n+1 → (∀ x ∈ l, x ∈ S) →
      ∃ w ∈ T, dist l.prod w ≤ ((n : ℝ) + 1) * ε

omit [IsTopologicalGroup X] in
theorem separate_product (h : BallIntersection X) (p : 0 < δ) (k : Small S Z U δ)
    {n : ℕ} {x : X} (b : dist x 1 < ((n : ℝ) + 1) * δ) :
    ∃ l m : List X, l.length = n + 1 ∧ m.length = n + 1 ∧ (∀ y ∈ l, y ∈ S) ∧
      (∀ y ∈ m, y ∈ Z ∧ y ∈ U) ∧ x = l.prod*m.prod := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,z,e,i,j,g⟩ := k x (by simpa using b)
    exact ⟨[y],[z],rfl,rfl,by simpa using g 1 Z.one_mem,by simp [i,j],by simpa using e⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at b
    obtain ⟨y,i,j⟩ := h 1 x (by positivity : 0 < ((n:ℝ)+1)*δ) p (by rwa [dist_comm])
    obtain ⟨l,m,e,f,g,r,a⟩ := ih i
    obtain ⟨v,w,z,u,o,t⟩ :=
      k (y⁻¹*x) (by rw [← dist_mul_left y,mul_inv_cancel_left,mul_one,dist_comm];exact j)
    have d := t m.prod (Z.list_prod_mem fun z i => (r z i).1)
    refine ⟨l ++ [m.prod*v*m.prod⁻¹],m ++ [w],by simp [e],by simp [f],?_,?_,?_⟩
    · simpa only [List.mem_append,List.mem_singleton] using
        (show ∀ x, x ∈ l ∨ x = m.prod*v*m.prod⁻¹ → x ∈ S from
          fun x j => j.elim (g _) (fun q => q.symm ▸ d))
    · intro x j
      simp only [List.mem_append,List.mem_singleton] at j
      exact j.elim (r _) (fun q => q.symm ▸ And.intro u o)
    · rw [List.prod_append,List.prod_append,List.prod_singleton,List.prod_singleton]
      have t : x = y*(v*w) := by rw [← z,mul_inv_cancel_left]
      rw [t,a]
      group

omit [IsTopologicalGroup X] in
theorem long_conjugate (h : BallIntersection X) (p : 0 < δ)
    (k : ∀ x : X, dist x 1 < δ → ∀ g ∈ Z, dist (g*x*g⁻¹) 1 < 1)
    {n : ℕ} {x : X} (b : dist x 1 < ((n:ℝ)+1)*δ) {g : X} (j : g ∈ Z) :
    dist (g*x*g⁻¹) 1 ≤ (n:ℝ)+1 := by
  induction n generalizing x with
  | zero => simpa using (k x (by simpa using b) g j).le
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at b
    obtain ⟨y,i,l⟩ := h 1 x (by positivity : 0 < ((n:ℝ)+1)*δ) p (by rwa [dist_comm])
    have e :=
      k (y⁻¹*x) (by rw [← dist_mul_left y,mul_inv_cancel_left,mul_one,dist_comm];exact l) g j
    rw [Nat.cast_succ,add_comm ((n:ℝ)+1)]
    refine (dist_triangle _ (g*y*g⁻¹) _).trans (add_le_add ?_ (ih i))
    rw [← dist_mul_left (g*y*g⁻¹),mul_one,show g*y*g⁻¹*(g*(y⁻¹*x)*g⁻¹) = g*x*g⁻¹ by group] at e
    exact e.le

end
end LiYau.Balanced
