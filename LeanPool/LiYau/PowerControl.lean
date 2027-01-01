/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Sheaves.Presheaf

/-! # Integrating a power bound for the derivative of a normed-space curve -/

@[expose] public section

open Set Filter Topology
namespace LiYau
noncomputable section
namespace PowerControl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {r s α C : ℝ}


theorem difference (hr : 0 < r) (l : r ≤ s) (a : α ≠ 0)
    (b : ∀ u ∈ Icc r s, ∃ v, HasDerivAt f v u ∧ ‖v‖ ≤ C * u ^ (α - 1)) :
    ‖f s - f r‖ ≤ C / α * (s ^ α - r ^ α) := by
  let B := fun u : ℝ => C / α * (u ^ α - r ^ α)
  have d (u : ℝ) (i : u ∈ Icc r s) : HasDerivAt B (C * u ^ (α-1)) u := by
    have e := (((hasDerivAt_id' u).rpow_const (p := α) (Or.inl (hr.trans_le i.1).ne')).sub_const
      (r ^ α)).const_mul (C/α)
    convert e using 1
    field_simp
  have t (u) (i : u ∈ Icc r s) : HasDerivAt (fun y => f y - f r) (deriv f u) u := by
    obtain ⟨_,e,_⟩ := b u i
    exact e.differentiableAt.hasDerivAt.sub_const _
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y => f y - f r) (f' := deriv f) (B := B) (B' := fun u => C * u ^ (α-1))
    (fun u i => (t u i).continuousAt.continuousWithinAt)
    (fun u i => (t u (Ico_subset_Icc_self i)).hasDerivWithinAt)
    (by simp [B]) (fun u i => (d u i).continuousAt.continuousWithinAt)
    (fun u i => (d u (Ico_subset_Icc_self i)).hasDerivWithinAt) ?_ (right_mem_Icc.mpr l)
  intro u i
  obtain ⟨v,e,k⟩ := b u (Ico_subset_Icc_self i)
  rwa [e.deriv]


theorem improve (hr : 0 < r) (l : r ≤ 1) (a : α < 0) (c : 0 ≤ C)
    (b : ∀ u ∈ Icc r 1, ∃ v, HasDerivAt f v u ∧ ‖v‖ ≤ C * u ^ (α - 1)) :
    ‖f r‖ ≤ (‖f 1‖ + C / (-α)) * r ^ α := by
  have j := difference hr l a.ne b
  rw [norm_sub_rev,Real.one_rpow,show C / α * (1 - r ^ α) =
    C / (-α) * (r ^ α - 1) by ring] at j
  have p := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr l a.le
  have k := div_nonneg c (neg_nonneg.mpr a.le)
  nlinarith [norm_le_norm_sub_add (f r) (f 1),mul_le_mul_of_nonneg_left p (norm_nonneg (f 1))]

variable {X : Type*} (q : ℝ → ℝ → X → E) (U : Set X)

/-- A bound with exponent minus one half minus n in the small positive parameter. -/
def Growth (n : ℕ) : Prop :=
  ∀ t > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ s ∈ Ioc (0:ℝ) 1,
    ‖q t s x‖ ≤ C * s ^ (-(1/2:ℝ) - n)

/-- Control the parameter derivative at t by a constant times the norm at half that time. -/
def Step : Prop :=
  ∀ t > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ U, ∀ s ∈ Ioc (0:ℝ) 1,
    ∃ v, HasDerivAt (fun r => q t r x) v s ∧ ‖v‖ ≤ M * ‖q (t/2) s x‖

theorem descend (l : Step q U) {n : ℕ} (b : Growth q U (n + 1)) : Growth q U n := by
  intro t ht
  obtain ⟨C,c,k⟩ := b t ht
  obtain ⟨D,d,j⟩ := b (t/2) (half_pos ht)
  obtain ⟨M,m,h⟩ := l t ht
  let α : ℝ := -(1/2:ℝ) - n
  have a : α < 0 := by unfold α; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨C + M*D / (-α),add_nonneg c (div_nonneg (mul_nonneg m d) (neg_nonneg.mpr a.le)),fun x
    hx r hr => ?_⟩
  have z := k x hx 1 (right_mem_Ioc.mpr zero_lt_one)
  rw [Real.one_rpow,mul_one] at z
  refine le_trans (improve (f := fun u => q t u x) hr.1 hr.2 a (mul_nonneg m d) ?_)
    (mul_le_mul_of_nonneg_right (add_le_add_left z _) (Real.rpow_nonneg hr.1.le _))
  intro u hu
  have i : u ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans_le hu.1,hu.2⟩
  obtain ⟨v,e,g⟩ := h x hx u i
  refine ⟨v,e,(g.trans (mul_le_mul_of_nonneg_left (j x hx u i) m)).trans_eq ?_⟩
  rw [← mul_assoc,Nat.cast_succ,← sub_sub]

end PowerControl
end
end LiYau
