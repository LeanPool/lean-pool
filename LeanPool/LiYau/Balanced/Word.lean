/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Analysis.Normed.Order.Lattice

/-! # Minimum cost factorization in a balanced neighborhood -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

variable (K : Set (X × ℝ))

/-- The group products of words of length `n`, paired with the sum of their costs. -/
def cost : ℕ → Set (X × ℝ)
  | 0 => {(1,0)}
  | n+1 => (fun p : (X × ℝ) × (X × ℝ) => (p.1.1 * p.2.1, p.1.2 + p.2.2)) '' (K ×ˢ cost n)

variable {K} {x y : X} {r s : ℝ} {n : ℕ}

omit [IsTopologicalGroup X] [MetricSpace X] in
theorem cons (a : (x, r) ∈ K) (b : (y, s) ∈ cost K n) : (x*y,r+s) ∈ cost K (n+1) :=
  ⟨((x,r),(y,s)),⟨a,b⟩,rfl⟩

omit [IsTopologicalGroup X] [MetricSpace X] in
theorem split (a : (x, r) ∈ cost K (n + 1)) :
    ∃ y s z t, (y,s) ∈ K ∧ (z,t) ∈ cost K n ∧ x = y*z ∧ r = s+t := by
  obtain ⟨⟨⟨y,s⟩,⟨z,t⟩⟩,⟨b,c⟩,e⟩ := a
  exact ⟨y,s,z,t,b,c,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩

theorem compact (k : IsCompact K) (n : ℕ) : IsCompact (cost K n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih =>
    rw [cost]
    exact (k.prod ih).image (by fun_prop)

omit [IsTopologicalGroup X] [MetricSpace X] in
/-- Distinct letters can be replaced by a repeated letter with the same product and lower cost. -/
def Improves (K : Set (X × ℝ)) : Prop :=
  ∀ x r, (x,r) ∈ K → ∀ y s, (y,s) ∈ K → x ≠ y →
    ∃ z t, (z,t) ∈ K ∧ z*z = x*y ∧ t+t < r+s

omit [IsTopologicalGroup X] [MetricSpace X] in
theorem first (i : Improves K) (a : (x, r) ∈ K) (b : (y, s) ∈ cost K n)
    (h : ∀ t, (x * y, t) ∈ cost K (n + 1) → r + s ≤ t) : y = x^n := by
  induction n generalizing x y r s with
  | zero =>
    change (y,s) = (1,0) at b
    simpa using congrArg Prod.fst b
  | succ n ih =>
    obtain ⟨u,v,z,t,c,d,rfl,rfl⟩ := split b
    have e : x = u := by
      by_contra q
      obtain ⟨w,j,l,o,p⟩ := i x r a u v c q
      have m := cons l (cons l d)
      rw [← mul_assoc,o,mul_assoc] at m
      linarith [h _ m]
    subst u
    have g : z = x^n := ih c d (by
      intro q l
      linarith [h _ (cons a l)])
    rw [g,pow_succ']

theorem power (k : IsCompact K) (i : Improves K) (a : (x, r) ∈ cost K (n + 1)) :
    ∃ y s, (y,s) ∈ K ∧ x = y^(n+1) := by
  let S := cost K (n+1) ∩ {p | p.1 = x}
  have o : IsCompact S := (compact k _).inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨⟨w,t⟩,⟨p,h⟩,l⟩ := o.exists_isMinOn ⟨(x,r),a,rfl⟩ continuous_snd.continuousOn
  change w = x at h
  subst w
  obtain ⟨y,s,z,q,b,c,rfl,rfl⟩ := split p
  refine ⟨y,s,b,?_⟩
  rw [first i b c (fun _ m => l ⟨m,rfl⟩),pow_succ']

end Balanced
end
end LiYau
