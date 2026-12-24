/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Rows
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choice -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D Q m j l : ℕ} {t U V Z : ℝ} {J : Finset ℚ}

/-- Total mean loss from failures of `P` along the dilated rows. -/
def losses (u : Cut) (b : ℕ) (A : Finset ℕ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => if P d ((d : ℤ) * n) then (0 : ℝ) else 1)

lemma losses_and (u : Cut) (b : ℕ) (A : Finset ℕ) (P R : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] [∀ d, DecidablePred (R d)] :
    losses u b A (fun d z => P d z ∧ R d z) ≤ losses u b A P + losses u b A R := by
  unfold losses
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [← I_add u b (bdd_fail _) (bdd_fail _)]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add (bdd_fail _))
  intro X n
  split_ifs <;> grind

lemma losses_all (u : Cut) (b : ℕ) (A : Finset ℕ) (J : Finset ℚ)
    (P : ℚ → ℕ → ℤ → Prop) [∀ s d, DecidablePred (P s d)] :
    losses u b A (fun d z => ∀ s ∈ J, P s d z) ≤ ∑ s ∈ J, losses u b A (P s) := by
  let E (d : ℕ) (s : ℚ) : Obs :=
    fun _ n => if P s d ((d : ℤ) * n) then (0 : ℝ) else 1
  have hE (d : ℕ) (s : ℚ) : Bdd (E d s) := bdd_fail _
  unfold losses
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro d hd
  rw [← I_sum u b J (E d) (fun s _ => hE d s)]
  apply I_mono u b (bdd_fail _) (bdd_sum _ _ (fun s _ => hE d s))
  intro X n
  have hn (s : ℚ) (_ : s ∈ J) : 0 ≤ E d s X n := by unfold E; split <;> simp
  split
  · exact sum_nonneg hn
  · rename_i hf
    push Not at hf
    obtain ⟨s, hs, hp⟩ := hf
    exact (show 1 ≤ E d s X n by simp [E, hp]).trans (single_le_sum hn hs)

lemma offset_dvd {d : ℕ} (hd : D ∣ d) {s : ℚ} (hs : (↑⌊(D : ℚ) * s⌋ : ℚ) = D * s) :
    (↑(d / D : ℕ) : ℤ) ∣ ⌊(d : ℚ) * s⌋ := by
  refine ⟨⌊(D : ℚ) * s⌋, ?_⟩
  have he : (d : ℚ) * s = (((↑(d / D : ℕ) : ℤ) * ⌊(D : ℚ) * s⌋:ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, hs, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel hd]
  rw [he, Int.floor_intCast]

lemma Bounds.center (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      2 * b * Q * (mass A * (mass S / t ^ 2) + U * elementary S m * (mass S / m) ^ j) +
      2 * b * Q * mass A * (mass S / t ^ 2 + (1 + mass T) / Z) := by
  apply (losses_and u b A (fun _ z => U ≤ w A z) (fun _ z => w A z ≤ V)).trans
  refine add_le_add ?_ (h.sum_high u b)
  simpa only [losses, wPlus, w, add_zero, Nat.div_one] using!
    h.sum_low u b (a := fun _ => 0) (E := 1)
      (fun _ _ => one_dvd _) (fun _ _ => dvd_zero _) (fun _ _ => dvd_zero _)

lemma Bounds.sides (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D : ℚ) * s⌋ : ℚ) = D * s) :
    losses u b A (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋)) ≤
      J.card * (2 * b * Q * (mass A * (mass S / t ^ 2) + U * elementary S m * (mass S / m) ^
        j)) := by
  apply (losses_all u b A J (fun s d z => U ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋))).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s hs
  have hd (d : ℕ) (hd : d ∈ A) := (h.tagged d hd).full
  have ha (d : ℕ) (hd' : d ∈ A) := offset_dvd (hd d hd') (hJ s hs)
  exact h.sum_low u b (a := fun d => ⌊(d : ℚ) * s⌋) hd ha ha

/-- Each of the three error contributions is small at scale δ. -/
structure Tiny (A S T : Finset ℕ) (m j : ℕ) (t Z U δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  freq : mass S / t ^ 2 ≤ δ
  extra : (1 + mass T) / Z ≤ δ
  rare : U * elementary S m * (mass S / m) ^ j ≤ mass A * δ

lemma Bounds.choices (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D : ℚ) * s⌋ : ℚ) = D * s)
    {δ ε : ℝ} (ht : Tiny A S T m j t Z U δ) (he : (8 + 4 * (J.card : ℝ)) * δ ≤ ε) :
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧
          (∀ s ∈ J, U ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋))) ≤ ε * b * Q * mass A := by
  have hμ := mass_nonneg A
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht.freq hμ) ht.rare)
    (show (0 : ℝ) ≤ 2 * b * Q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add ht.freq ht.extra)
    (show (0 : ℝ) ≤ 2 * b * Q * mass A by positivity)
  apply (losses_and u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V)
    (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z + ⌊(d : ℚ) * s⌋))).trans
  apply (add_le_add (h.center u b) (h.sides u b hJ)).trans
  apply (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J.card))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg b)) (Nat.cast_nonneg Q)) hμ)
  exact le_of_eq (by ring)

end Chowla.Divisors
