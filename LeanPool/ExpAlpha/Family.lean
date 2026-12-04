/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Wronskian
public import Mathlib.RingTheory.PiTensorProduct
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Families of functions P_a exp(ω_a x) indexed by an arbitrary finite type; relations among them.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]

/-- `twist u` as a linear map -/
noncomputable def twistLin (u : K) : K[X] →ₗ[K] K[X] := derivative + u • LinearMap.id

omit [CharZero K] in
theorem twistLin_apply (u : K) (p : K[X]) : twistLin u p = twist u p := by
  classical
  simp [twistLin, twist, Polynomial.smul_eq_C_mul]

omit [Fintype ι] [CharZero K] in
theorem iterate_twist_sum (u : K) (m : ℕ) (s : Finset ι) (f : ι → K[X]) :
    (twist u)^[m] (∑ a ∈ s, f a) = ∑ a ∈ s, (twist u)^[m] (f a) := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← twistLin_apply, map_sum]

omit [CharZero K] in
theorem iterate_twist_C_mul (u c : K) (m : ℕ) (p : K[X]) :
    (twist u)^[m] (C c * p) = C c * (twist u)^[m] p := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    unfold twist
    rw [derivative_C_mul]
    ring

omit [CharZero K] in
theorem iterate_twist_zero (u : K) (m : ℕ) : (twist u)^[m] (0 : K[X]) = 0 := by
  classical
  have h := iterate_twist_C_mul u 0 m (0 : K[X])
  simpa using h

open Classical in
/-- relations among the functions `P_a exp(ω_a x)`: for every exponent `u`,
`∑_{ω_a = u} κ_a P_a = 0` -/
def relSub (ω : ι → K) (P : ι → K[X]) : Submodule K (ι → K) where
  carrier := {κ | ∀ u : K, ∑ a, (if ω a = u then C (κ a) * P a else 0) = 0}
  add_mem' := by
    intro x y hx hy u
    have h : ∀ a, (if ω a = u then C ((x + y) a) * P a else 0)
        = (if ω a = u then C (x a) * P a else 0) + (if ω a = u then C (y a) * P a else 0) := by
      intro a
      split_ifs <;> simp [add_mul]
    simp only [h, Finset.sum_add_distrib, hx u, hy u, add_zero]
  zero_mem' := by
    intro u
    simp
  smul_mem' := by
    intro c x hx u
    have h : ∀ a, (if ω a = u then C ((c • x) a) * P a else 0)
        = C c * (if ω a = u then C (x a) * P a else 0) := by
      intro a
      split_ifs <;> simp [mul_assoc]
    simp only [h, ← Finset.mul_sum, hx u, mul_zero]

/-- combinations vanishing to order `T` at `x0` (general index type) -/
def vanishG (ω : ι → K) (P : ι → K[X]) (x0 : K) (T : ℕ) : Submodule K (ι → K) where
  carrier := {lam | ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0}
  add_mem' := by
    intro a b ha hb m hm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha m hm, hb m hm, add_zero]
  zero_mem' := by
    intro m _
    simp
  smul_mem' := by
    intro c a ha m hm
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha m hm, mul_zero]

omit [CharZero K] in
/-- a relation among the functions kills all derivatives, as polynomials -/
theorem sum_C_mul_Q_of_mem_relSub (ω : ι → K) (P : ι → K[X]) (κ : ι → K)
    (hκ : κ ∈ relSub ω P) (m : ℕ) : ∑ a, C (κ a) * Q ω P m a = 0 := by
  classical
  have h1 : ∀ a, C (κ a) * Q ω P m a
      = ∑ u ∈ Finset.univ.image ω, (if ω a = u then C (κ a) * Q ω P m a else 0) := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∀ u : K, ∑ a, (if ω a = u then C (κ a) * Q ω P m a else 0)
      = (twist u)^[m] (∑ a, (if ω a = u then C (κ a) * P a else 0)) := by
    intro u
    rw [iterate_twist_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with h
    · unfold Q
      rw [h, iterate_twist_C_mul]
    · exact (iterate_twist_zero u m).symm
  calc ∑ a, C (κ a) * Q ω P m a
      = ∑ a, ∑ u ∈ Finset.univ.image ω, (if ω a = u then C (κ a) * Q ω P m a else 0) :=
        Finset.sum_congr rfl (fun a _ => h1 a)
    _ = ∑ u ∈ Finset.univ.image ω, ∑ a, (if ω a = u then C (κ a) * Q ω P m a else 0) :=
        Finset.sum_comm
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        rw [h2 u, hκ u, iterate_twist_zero]

omit [CharZero K] in
theorem relSub_le_vanishG (ω : ι → K) (P : ι → K[X]) (x0 : K) (T : ℕ) :
    relSub ω P ≤ vanishG ω P x0 T := by
  classical
  intro κ hκ m _
  have h := congrArg (Polynomial.eval x0) (sum_C_mul_Q_of_mem_relSub ω P κ hκ m)
  rw [Polynomial.eval_finsetSum] at h
  simpa using h

end ExpAlpha
