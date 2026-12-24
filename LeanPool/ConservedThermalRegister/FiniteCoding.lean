/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CarryEncoding
public import Mathlib.Algebra.BigOperators.Field

/-! # Finite entropy accounting for a reconstructing block descriptor -/

@[expose] public section

namespace C200.Entropy.Pulse.Code
open Finset
noncomputable section
variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]

/-- Real mass of a finite deterministic observation. -/
def push (P : X → ℝ) (f : X → Y) (y : Y) : ℝ := by
  classical exact ∑ x, if f x = y then P x else 0
/-- Shannon entropy in natural logarithms. -/
def H (P : X → ℝ) : ℝ := ∑ x, P x * (-Real.log (P x))

omit [Fintype Y] in
theorem push_nonneg {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (f : X → Y) (y : Y) : 0 ≤ push P f y := by
  classical apply sum_nonneg; intro x _; split <;> simp [hp]

/-- Expectations commute exactly with finite deterministic observation. -/
theorem push_mean (P : X → ℝ) (f : X → Y) (l : Y → ℝ) :
    ∑ y, push P f y * l y = ∑ x, P x * l (f x) := by
  classical
  unfold push; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl
  intro x _; simp [ite_mul]

theorem push_sum (P : X → ℝ) (f : X → Y) : ∑ y, push P f y = ∑ x, P x := by
  simpa using push_mean P f (fun _ => 1)

omit [Fintype Y] in
theorem atom_le_push {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (f : X → Y) (x : X) : P x ≤ push P f (f x)
  := by
  classical
  let a := fun j => if f j = f x then P j else 0
  have hh : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; split <;> simp [hp]
  simpa only [a, push, ite_true] using single_le_sum (f := a) (fun j _ => hh j) (mem_univ x)

/-- Gibbs upper entropy bound against any subprobability code, with zeros permitted outside the
actual support. -/
theorem H_le_code {P R : X → ℝ} (hp : ∀ x, 0 ≤ P x) (pn : ∑ x, P x = 1)
    (hr : ∀ x, 0 ≤ R x) (rn : ∑ x, R x ≤ 1) (dom : ∀ x, 0 < P x → 0 < R x) :
    H P ≤ ∑ x, P x * (-Real.log (R x)) := by
  have ea (x : X) : P x * (-Real.log (P x)) ≤ P x * (-Real.log (R x)) + R x - P x := by
    rcases (hp x).eq_or_lt with z|z
    · simp [←z, hr]
    · have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (dom x z) z)) z.le
      rw [Real.log_div (dom x z).ne' z.ne'] at t
      have mul : P x * (R x / P x) = R x := by field_simp
      simp only [mul_sub, mul, mul_one] at t; linarith
  have h := sum_le_sum (s := univ) (fun x _ => ea x)
  simp only [sum_sub_distrib, sum_add_distrib, pn] at h
  dsimp [H]; linarith

/-- Entropy of any observation reconstructed exactly from a possibly redundant descriptor is
at most the expected (subprobability) code length of that descriptor. -/
theorem descriptor_bound {P : X → ℝ} (hp : ∀ x, 0 ≤ P x) (pn : ∑ x, P x = 1)
    (desc : X → D) (decode : D → Y) (f : X → Y) (exactly : ∀ x, decode (desc x) = f x)
    {R : D → ℝ} (hr : ∀ d, 0 ≤ R d) (rn : ∑ d, R d ≤ 1) (dom : ∀ x, 0 < P x → 0 < R (desc x)) :
    H (push P f) ≤ ∑ x, P x * (-Real.log (R (desc x))) := by
  classical
  let S := push R decode
  have light (x : X) : R (desc x) ≤ S (f x) := exactly x ▸ atom_le_push hr decode (desc x)
  have dom' (y : Y) (hy : 0 < push P f y) : 0 < S y := by
    by_contra! h
    have bad (x : X) (eq : f x = y) : P x = 0 := by
      by_contra hh
      have pos := dom x (lt_of_le_of_ne (hp x) (Ne.symm hh))
      linarith [eq ▸ light x]
    have nothing : push P f y = 0 := by
      apply sum_eq_zero; intro x _; split <;> simp_all
    linarith
  have a := H_le_code (push_nonneg hp f) ((push_sum P f).trans pn)
    (push_nonneg hr decode) ((push_sum R decode).trans_le rn) dom'
  rw [push_mean] at a
  refine a.trans (sum_le_sum (fun x _ => ?_))
  rcases (hp x).eq_or_lt with z|z
  · simp [←z]
  · apply mul_le_mul_of_nonneg_left _ z.le
    exact neg_le_neg (Real.log_le_log (dom x z) (light x))

end
end C200.Entropy.Pulse.Code
