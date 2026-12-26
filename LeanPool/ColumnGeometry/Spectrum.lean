/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.SmallDirection
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Character sums of 43 projective labels

Zero belongs to the middle layer by convention. Its other elements have weight 24.
Orthogonality gives a convolution for the three levels and excludes a nonzero period.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Obstruction
open Finset Low

noncomputable section

variable {G : Type} [AddCommGroup G]

open scoped Classical in
/-- The integral character of a binary value. -/
def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

open scoped Classical in
private theorem sign_add : ∀ u v : ZMod 2, sign (u + v) = sign u * sign v :=
  LeanPool.ColumnGeometry.sign_add

open scoped Classical in
private theorem orthogonal {H : Type*} [AddCommGroup H] [Fintype H] (f : H →+ ZMod 2) :
    ∑ x, sign (f x) = if ∀ x, f x = 0 then (Fintype.card H : ℤ) else 0 :=
  LeanPool.ColumnGeometry.orthogonal f

open scoped Classical in
/-- Sum of the 43 characters at a group element. -/
def spec (c : Fin 43 → G →+ ZMod 2) (x : G) : ℤ := ∑ i, sign (c i x)

open scoped Classical in
/-- Indicator of the identity element. -/
def delta (x : G) : ℤ := if x = 0 then 1 else 0

open scoped Classical in
/-- The spectral level, with level one assigned to zero. -/
def B (c : Fin 43 → G →+ ZMod 2) (x : G) : ℤ := (3 + 48 * delta x - spec c x) / 8

open scoped Classical in
/-- Boolean indicator of the middle level, including zero. -/
def mid (c : Fin 43 → G →+ ZMod 2) (x : G) := decide (B c x = 1)

open scoped Classical in
/-- Integer indicator of level two. -/
def hi (c : Fin 43 → G →+ ZMod 2) (x : G) : ℤ := if B c x = 2 then 1 else 0

open scoped Classical in
/-- Nonzero, pairwise distinct labels with three permitted nonidentity character sums. -/
structure Spectrum (c : Fin 43 → G →+ ZMod 2) : Prop where
  nz : ∀ i, c i ≠ 0
  inj : Function.Injective c
  weights : ∀ x, x ≠ 0 → spec c x = 3 ∨ spec c x = -5 ∨ spec c x = -13

variable {c : Fin 43 → G →+ ZMod 2} (p : Spectrum c)

open scoped Classical in
@[simp] lemma spec_zero (c : Fin 43 → G →+ ZMod 2) : spec c 0 = 43 := by
  simp [spec, sign]

open scoped Classical in
@[simp] lemma B_zero (c : Fin 43 → G →+ ZMod 2) : B c 0 = 1 := by
  norm_num [B, delta]

include p

open scoped Classical in
lemma values (x : G) :
    8 * B c x + spec c x = 3 + 48 * delta x ∧
    (B c x = 0 ∨ B c x = 1 ∨ B c x = 2) := by
  by_cases h : x = 0
  · subst x; norm_num [delta]
  have u := p.weights x h
  simp only [B, delta, ite_eq_right h]
  omega

open scoped Classical in
lemma parts (x : G) :
    B c x = bit (mid c x) + 2 * hi c x ∧
    B c x * B c x = bit (mid c x) + 4 * hi c x := by
  rcases (values p x).2 with a | a | a <;> simp [mid, hi, a, bit]

variable [Fintype G]

open scoped Classical in
lemma spec_sum : ∑ x, spec c x = 0 := by
  unfold spec
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [orthogonal, ite_eq_right]
  exact fun h => p.nz i (AddMonoidHom.ext h)

open scoped Classical in
lemma orth (i j : Fin 43) :
    ∑ y, sign (c i y) * sign (c j y) = if i = j then (Fintype.card G : ℤ) else 0 := by
  have he : (∀ x, (c i + c j) x = 0) ↔ i = j := by
    constructor
    · intro a
      exact p.inj (AddMonoidHom.ext fun x =>
        (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v) _ _ (a x))
    · rintro rfl x
      exact (by decide : ∀ u : ZMod 2, u + u = 0) _
  have z := orthogonal (c i + c j)
  simp only [AddMonoidHom.add_apply, sign_add] at z
  rw [z]
  simp only [AddMonoidHom.add_apply] at he
  simp only [he]

open scoped Classical in
lemma spec_corr (x : G) :
    ∑ y, spec c y * spec c (y + x) = (Fintype.card G : ℤ) * spec c x := by
  simp only [spec, sum_mul, mul_sum, map_add, sign_add, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, orth p]
  simp

omit p in
open scoped Classical in
lemma delta_left (f : G → ℤ) : ∑ y, delta y * f y = f 0 := by
  simp [delta, ite_mul]

omit p in
open scoped Classical in
lemma delta_right (e : ∀ x : G, x + x = 0) (x : G) (f : G → ℤ) :
    ∑ y, delta (y + x) * f y = f x := by
  have eq (y : G) : y + x = 0 ↔ y = x := by
    rw [← show x + x = 0 from e x, add_left_inj]
  simp [delta, eq, ite_mul]

variable (n : Fintype.card G = 128)

include n

open scoped Classical in
lemma sum_B : ∑ y, B c y = 54 := by
  have t := sum_congr (rfl : (univ : Finset G) = univ) (fun y _ => (values p y).1)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, spec_sum p] at t
  norm_num [delta, n] at t
  omega

open scoped Classical in
lemma convolution (e : ∀ x : G, x + x = 0) (x : G) :
    ∑ y, B c y * B c (y + x) = 24 - 4 * B c x + 60 * delta x := by
  have r (y : G) : 64 * (B c y * B c (y + x)) =
      9 + 144 * delta y + 144 * delta (y + x) + 2304 * (delta (y + x) * delta y)
      - 3 * spec c y - 3 * spec c (y + x)
      - 48 * (delta y * spec c (y + x)) - 48 * (delta (y + x) * spec c y)
      + spec c y * spec c (y + x) := by
    have a := (values p y).1
    have b := (values p (y + x)).1
    rw [show spec c y = 3 + 48 * delta y - 8 * B c y by omega,
        show spec c (y + x) = 3 + 48 * delta (y + x) - 8 * B c (y + x) by omega]
    ring
  have a := sum_congr (rfl : (univ : Finset G) = univ) (fun y _ => r y)
  have b := delta_left (fun y => spec c (y + x))
  simp only [zero_add] at b
  have d : ∑ y : G, delta y = 1 := by simp [delta]
  have dd := shift e univ full delta x (mem_univ _)
  have ds := shift e univ full (spec c) x (mem_univ _)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, delta_right e x, b,
    spec_corr p, dd, d, ds, spec_sum p, sum_const, card_univ, nsmul_eq_mul, n] at a
  norm_num at a
  have u := (values p x).1
  omega

open scoped Classical in
lemma weights28 (e : ∀ x : G, x + x = 0) : wt univ (mid c) = 28 ∧ ∑ y, hi c y = 13 := by
  have b := sum_B p n
  have a := convolution p n e 0
  simp only [add_zero, B_zero, delta, ite_true] at a
  have s := sum_congr (rfl : (univ : Finset G) = univ) (fun y _ => (parts p y).1)
  have t := sum_congr (rfl : (univ : Finset G) = univ) (fun y _ => (parts p y).2)
  rw [sum_add_distrib, ← mul_sum] at s t
  unfold wt
  rw [s] at b
  rw [t] at a
  constructor <;> linarith

open scoped Classical in
lemma period_free (e : ∀ x : G, x + x = 0) (z : G) (h : z ∈ Per univ (mid c)) : z = 0 := by
  by_contra nz
  have hz := (pmem univ (mid c) z).mp h
  have a := convolution p n e z
  have lo : wt univ (mid c) ≤ ∑ y, B c y * B c (y + z) := by
    refine sum_le_sum fun y _ => ?_
    have t := hz.2 y (mem_univ y)
    rcases (values p y).2 with l | l | l <;>
      rcases (values p (y + z)).2 with r | r | r <;> simp [bit, mid, l, r] at t ⊢
  have w := (weights28 p n e).1
  have u := (values p z).2
  simp [delta, nz] at a
  omega

omit n p [Fintype G] in
open scoped Classical in
lemma restricted (e : ∀ x : G, x + x = 0) (H : Finset G) (hc : closed H) (hn : H.card = 64) :
    64 ∣ ∑ x ∈ H, spec c x := by
  unfold spec
  rw [sum_comm]
  refine dvd_sum fun i _ => ?_
  by_cases h : ∀ y ∈ H, c i y = 0
  · rw [sum_congr (rfl : H = H)
      (show ∀ y ∈ H, sign (c i y) = 1 from fun y hy => by simp [sign, h y hy])]
    simp [hn]
  push Not at h
  obtain ⟨a, h, u⟩ := h
  have r := shift e H hc (fun y => sign (c i y)) a h
  simp only [map_add, sign_add, show sign (c i a) = -1 by simp [sign, u], mul_neg_one,
    sum_neg_distrib] at r
  omega

open scoped Classical in
lemma unique_high (e : ∀ x : G, x + x = 0) (H : Finset G) (hc : closed H) (hn : H.card = 64)
    (inside : ∀ x, mid c x = true → x ∈ H) :
    ∃ l ∈ H, B c l = 2 ∧ ∀ v ∈ H, B c v = 2 → v = l := by
  have u : ∑ x ∈ H, bit (mid c x) = 28 := by
    rw [← (weights28 p n e).1]
    refine sum_subset (subset_univ H) fun x _ nx => ?_
    have z : mid c x ≠ true := fun a => nx (inside x a)
    simp [bit, z]
  have m := sum_congr (rfl : H = H) fun x _ => (values p x).1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at m
  have o := sum_congr (rfl : H = H) fun x _ => (parts p x).1
  rw [sum_add_distrib, ← mul_sum] at o
  have v : ∑ x ∈ H, delta x = 1 := by simp [delta, hc.1]
  rw [v, sum_const, hn] at m
  have lo := sum_nonneg (s := H) (fun x _ => (show 0 ≤ hi c x by unfold hi; split <;> decide))
  have d := restricted (c := c) e H hc hn
  norm_num at m
  have nonneg : 0 ≤ ∑ x ∈ H, spec c x := by
    unfold spec
    rw [sum_comm]
    refine sum_nonneg fun i _ => ?_
    by_cases h : ∀ y ∈ H, c i y = 0
    · refine sum_nonneg fun y hy => ?_
      simp [sign, h y hy]
    push Not at h
    obtain ⟨a, h, v'⟩ := h
    have r := shift e H hc (fun y => sign (c i y)) a h
    simp only [map_add, sign_add, show sign (c i a) = -1 by simp [sign, v'], mul_neg_one,
      sum_neg_distrib] at r
    omega
  rw [o, u] at m
  obtain ⟨k, hk⟩ := d
  have eq : ∑ x ∈ H, hi c x = 1 := by omega
  unfold hi at eq
  rw [sum_boole, Nat.cast_eq_one] at eq
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp eq
  have t : ∀ x, x ∈ H ∧ B c x = 2 ↔ x = l := by
    intro x
    have h := mem_filter (s := H) (p := fun v => B c v = 2) (a := x)
    rw [hl, mem_singleton] at h
    exact h.symm
  exact ⟨l, ((t l).mpr rfl).1, ((t l).mpr rfl).2, fun x i j => (t x).mp ⟨i, j⟩⟩

end

end LeanPool.ColumnGeometry.Obstruction
