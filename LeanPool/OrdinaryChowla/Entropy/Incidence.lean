/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Paired
public import LeanPool.OrdinaryChowla.Erase.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual divisor row incidences

A tuple of prime choices gives one step. Its weight reads the old weight,
the divisibility mark of the step, and the product of the extra marks.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

/-- Normalized exclusion of a prime. -/
def exclusion (p z : ℕ) : ℝ := if p ∣ z then 0 else (1 - (p : ℝ)⁻¹)⁻¹

theorem exclusion_nonneg {p : ℕ} (hp : p.Prime) (z : ℕ) : 0 ≤ exclusion p z := by
  unfold exclusion
  split
  · exact le_rfl
  · have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le))

theorem mark_le (p z : ℕ) : mark p z ≤ p := by
  unfold mark
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem mark_mul_of_coprime {p q : ℕ} (hpq : p.Coprime q) (z : ℕ) :
    mark (p * q) z = mark p z * mark q z := by
  by_cases hp : p ∣ z
  · by_cases hq : q ∣ z
    · simp [mark, hp, hq, hpq.mul_dvd_of_dvd_of_dvd hp hq]
    · have h : ¬ p * q ∣ z := fun h => hq (dvd_of_mul_left_dvd h)
      simp [mark, h, hq]
  · have h : ¬ p * q ∣ z := fun h => hp (dvd_of_mul_right_dvd h)
    simp [mark, h, hp]

theorem mark_prod_of_coprime {ι : Type*} {p : ι → ℕ}
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (z : ℕ) (S : Finset ι) :
    mark (∏ i ∈ S, p i) z = ∏ i ∈ S, mark (p i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, mark_mul_of_coprime, ih]
    exact Nat.Coprime.prod_right fun j hj => hp (fun he => hi (he ▸ hj))

section Bin

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Extra mark in a prime bin. -/
def extra (r : T → ℕ) (z : ℕ) (t : T) : ℝ :=
  extraMark (fun s => mark (r s) z) (fun s => exclusion (r s) z) t

/-- The weight contributed by one complete bin. -/
def binWeight (r : T → ℕ) (z : ℕ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ t, mark (r t) z * extra r z t

theorem extra_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) (t : T) :
    0 ≤ extra r z t :=
  extraMark_nonneg (fun s => mark_nonneg (r s) z) (fun s => exclusion_nonneg (hp s) z) t

theorem binWeight_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) :
    0 ≤ binWeight r z :=
  mul_nonneg (by positivity) (sum_nonneg fun t _ => mul_nonneg
    (mark_nonneg _ _) (extra_nonneg hp z t))

end Bin

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {B : Type*} {N : ℕ}
  (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)

/-- Product of the selected primes. -/
def step (r : ∀ i, T i → ℕ) (d : ∀ i, T i) : ℕ := ∏ i, r i (d i)

/-- Incidence of a step at a position of the new word. -/
def incidence (b : B) (v : Fin N) (d : ∀ i, T i) : ℝ :=
  (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
    mark (step r d) (z b + v) * ∏ i, extra (r i) (z b + v) (d i)

variable (hp : ∀ i t, (r i t).Prime)
  (hsep : ∀ i j t u, r i t = r j u → i = j)

include hp hsep in
omit [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem mark_step (d : ∀ i, T i) (y : ℕ) :
    mark (step r d) y = ∏ i, mark (r i (d i)) y := by
  refine mark_prod_of_coprime (fun i j hij => ?_) y univ
  exact (Nat.coprime_primes (hp i (d i)) (hp j (d j))).mpr
    (fun he => hij (hsep _ _ _ _ he))

include hp hsep in
theorem incidence_factor (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d =
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
      ∏ i, (mark (r i (d i)) (z b + v) * extra (r i) (z b + v) (d i)) := by
  rw [incidence, mark_step r hp hsep, prod_mul_distrib, ← mul_assoc]

include hp in
theorem incidence_nonneg (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    0 ≤ incidence r z a b v d :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (ha b v))
    (mark_nonneg _ _)) (prod_nonneg fun i _ => extra_nonneg (hp i) _ _)

include hp hsep in
theorem incidence_post (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    post (incidence r z a b v) d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
  paired_posterior (K := fun i t => mark (r i t) (z b + v))
    (E := fun i t => exclusion (r i t) (z b + v))
    (mul_nonneg (by positivity) (ha b v)) (fun _ _ => mark_nonneg _ _)
    (fun i t => exclusion_nonneg (hp i t) _) (incidence_factor r z a hp hsep b v) d

include hp hsep in
theorem incidence_mass (b : B) (v : Fin N) :
    rowMass (incidence r z a b v) =
      (a b v * ∏ i, binWeight (r i) (z b + v)) / N := by
  simp only [rowMass, incidence_factor r z a hp hsep, ← mul_sum, Fintype.prod_sum,
    binWeight, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  ring

include hp in
theorem incidence_cap {B₀ : ℝ} {R : ι → ℝ}
    (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d ≤
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ * step r d / N * B₀ * ∏ i, R i := by
  have hB := (ha b v).trans (hA b v)
  have hE := prod_le_prod₀ (s := univ)
    (fun i _ => extra_nonneg (hp i) (z b + v) (d i))
    (fun i _ => hR i (d i) (z b + v))
  unfold incidence
  apply le_trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA b v) (by positivity))
      (mark_le (step r d) (z b + v)) (mark_nonneg _ _) (by positivity))
    hE (prod_nonneg fun i _ => extra_nonneg (hp i) _ _) (by positivity))
  exact le_of_eq (by ring)

include hp hsep in
theorem incidence_sparse {H : ℕ} (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsize : ∀ d, N ≤ step r d * H) : SingleIntersections (incidence r z a) := by
  let start (b : B) (d : ∀ i, T i) := step r d - z b % step r d
  refine singleIntersections_of_steps (step r) start hsize
    (prime_slot_separation r hp hH hinj hsep) (fun b v d hw => ?_)
  have hd : step r d ∣ z b + (v : ℕ) := by
    by_contra hn
    exact hw (by simp [incidence, mark, hn])
  have hstep : 0 < step r d := prod_pos fun i _ => (hp i _).pos
  have hs : step r d ∣ z b + start b d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod (z b) (step r d) (start b d)]
    simp only [start, Nat.add_sub_of_le (Nat.mod_lt (z b) hstep).le, Nat.mod_self]
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (z b))
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm)

end Rows
end Chowla.Entropy
