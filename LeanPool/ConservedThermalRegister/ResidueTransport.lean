/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.BlockAssembly
public import LeanPool.ConservedThermalRegister.FiniteDeficit
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Exact transfer of carry estimates to unbounded integer inputs -/

@[expose] public section

namespace C200.Entropy.Pulse
open Finset Code
noncomputable section

private theorem rhas {n : ℕ} (q : ℤ → ℝ) (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) (r : U3.G n) :
    HasSum (fun k : ℤ => if (k : U3.G n) = r then q k else 0) (periodMass n q r) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (f := q) _ _ norm.summable <;> intro k <;> split <;> simp [h]

/-- Every real test on the finite residue group has its exact expectation under the original law. -/
theorem period_test (d : ℕ) {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) (f : U3.G d → ℝ) :
    HasSum (fun k : ℤ => q k * f (k : U3.G d)) (∑ a, periodMass d q a * f a) := by
  classical
  have H := hasSum_sum (s := univ) (fun (a : U3.G d) _ => (rhas q hq qn a).mul_right (f a))
  simpa [ite_mul] using H

/-- Congruence at a full dyadic depth implies congruence at every smaller depth. -/
theorem reduce_eq {m d : ℕ} (hm : m ≤ d) {z v : ℤ} (e : (z : U3.G d) = (v : U3.G d)) :
    (z : U3.G m) = (v : U3.G m) := by
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact dvd_trans (pow_dvd_pow _ hm) h

/-- Reducing the least signed representatives from a larger full group gives the *exact* smaller
law. -/
theorem period_drop {d m : ℕ} (hm : m ≤ d) {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) :
    push (periodMass d q) (fun a : U3.G d => (a.valMinAbs : U3.G m)) = periodMass m q := by
  classical
  funext g
  let f := fun r : U3.G d => if (r.valMinAbs : U3.G m) = g then (1 : ℝ) else 0
  have H := period_test d hq qn f
  have X (k : ℤ) : q k * f k = if (k : U3.G m) = g then q k else 0 := by
    have eq := reduce_eq hm (z := (k : U3.G d).valMinAbs) (v := k) (ZMod.coe_valMinAbs _)
    simp [f, eq]
  simp_rw [X] at H
  convert H.unique (rhas q hq qn g) using 1
  unfold push; apply sum_congr rfl; intro a _
  simp [f]

private theorem iid_push {A B : Type*} [Fintype A] (n : ℕ) (P : A → ℝ) (f : A → B) (y
  : Fin n → B) :
    push (iid P) (fun x : Fin n → A => fun i => f (x i)) y = iid (push P f) y := by
  classical
  unfold push iid
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro x _
  by_cases h : (fun i => f (x i)) = y
  · simp [show ∀ i, f (x i) = y i from fun i => congrFun h i]
  · have hn : ∃ i, f (x i) ≠ y i := by simpa [funext_iff] using h
    obtain ⟨j, hj⟩ := hn
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm

private theorem push_comp' {A B C : Type*} [Fintype A] [Fintype B]
    (P : A → ℝ) (f : A → B) (g : B → C) : push P (g ∘ f) = push (push P f) g := by
  classical
  funext z
  have H := push_mean P f (fun b => if g b = z then (1 : ℝ) else 0)
  simpa [push, mul_ite, Function.comp_def] using H.symm

private theorem law_push {A : Type*} [Fintype A] (m : ℕ) (P : A → ℝ) (s : A → ℤ) :
    iidCharge m s P = push (iid P) (fun x : Fin m → A => U3.Q (fun i => s (x i))) := by
  classical
  funext g; unfold iidCharge push
  apply sum_congr rfl; intro x _
  split_ifs <;> rfl

/-- Any full deeper residue alphabet, with signed least representatives, gives the same
unbounded charge law at the smaller depth. No cutoff, no tail hypothesis. -/
theorem signed_charge_eq {d m : ℕ} (hm : m ≤ d) {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1) :
    iidCharge m (fun a : U3.G d => a.valMinAbs) (periodMass d q) = registerLaw m q := by
  classical
  let f := fun a : U3.G d => (a.valMinAbs : U3.G m)
  let F := fun x : Fin m → U3.G d => fun i => f (x i)
  let G := fun y : Fin m → U3.G m => U3.Q (fun i => rep (y i))
  have eq : (fun x : Fin m → U3.G d => U3.Q (fun i => (x i).valMinAbs)) = G ∘ F := by
    funext x
    change U3.Q _ = U3.Q _
    rw [←blockValue_Q, ←blockValue_Q]
    unfold blockValue
    apply sum_congr rfl; intro i _
    simp [F, f, rep]
  have pf := period_drop hm hq qn
  have pi : push (iid (periodMass d q)) F = iid (periodMass m q) := by
    funext y
    rw [show push (iid (periodMass d q)) F y = iid (push (periodMass d q) f) y from
      iid_push m _ f y]
    rw [show push (periodMass d q) f = periodMass m q from pf]
  rw [law_push, eq, push_comp', pi, registerLaw, law_push]
end
end C200.Entropy.Pulse
