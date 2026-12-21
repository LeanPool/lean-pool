/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Rows
public import LeanPool.OrdinaryChowla.Gram.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A deterministic sliding envelope for two independent periods

For each fixed value of the second period, truncate its coefficients at
T. The lost mass is controlled by the second moment rather than the
largest occupancy of a cell.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum maximum_nonneg norm_le_maximum)
open Levels Levels.Harmonic

variable {H q : ℕ} {P : Finset ℕ} {T ρ : ℝ} {W : Waves} {D : Finset Word}

/-- Truncated real coefficient. -/
def trim (T x : ℝ) := if |x| ≤ T then x else 0

lemma abs_trim (h : 0 ≤ T) (x : ℝ) : |trim T x| ≤ T := by
  unfold trim
  split
  · assumption
  · rwa [abs_zero]

lemma trim_error (ht : 0 < T) (x : ℝ) : |x - trim T x| ≤ x ^ 2 / T := by
  unfold trim
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i h
    rw [sub_zero, le_div_iff₀ ht, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg _)

/-- Linear and quadratic tolerance for one entry of the word. -/
def defect (ρ T x : ℝ) : ℝ := ρ * |x| + x ^ 2 / T

lemma defect_nonneg (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (x : ℝ) : 0 ≤ defect ρ T x := by
  unfold defect
  positivity

lemma discrepancy_term {a d : ℂ} (hd : ‖d‖ ≤ 1) (had : ‖a - d‖ ≤ ρ)
    (ht : 0 < T) (g x : ℝ) :
    ‖((g * x : ℝ) : ℂ) * conj a - (g : ℂ) * ((trim T x : ℂ) * conj d)‖ ≤ |g| * defect ρ T x := by
  have he : ((g * x : ℝ) : ℂ) * conj a - (g : ℂ) * ((trim T x : ℂ) * conj d) =
      (g : ℂ) * (conj (a - d) * x + ((x - trim T x : ℝ) : ℂ) * conj d) := by
    rw [map_sub, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right had (abs_nonneg _)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (trim_error ht _)

lemma corr_range (f a : Word) {z l r H : ℕ} (hl : z ≤ l + 1) (hr : r < z + H) :
    corr f a (Ioc l r) = ∑ v ∈ range H, f (z + v) * conj (cut l r a (z + v)) := by
  have hh : Ioc l r ⊆ Ico z (z + H) := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega
  calc
    _ = ∑ n ∈ Ioc l r, f n * conj (cut l r a n) :=
      sum_congr rfl fun n hn => by rw [cut, ite_eq_left (mem_Ioc.mp hn)]
    _ = ∑ n ∈ Ico z (z + H), f n * conj (cut l r a n) := by
      exact sum_subset hh fun n _ hn => by simp [cut, show ¬(l < n ∧ n ≤ r) from
        fun hh => hn (mem_Ioc.mpr hh)]
    _ = _ := by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

variable [Nonempty D]

/-- The maximum is taken after both periods are revealed. -/
def main (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (x y : ℕ) : ℝ :=
  maximum (fun d : D => ∑ v ∈ range H, (gap P (x + v) : ℂ) *
    ((trim T (b (y + v)) : ℂ) * conj (d.val v)))

/-- Total tolerance weighted by the absolute gaps across the block. -/
def error (P : Finset ℕ) (H : ℕ) (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ v ∈ range H, |gap P (z + v)| * defect ρ T (b (z + v))

/-- Main term plus the accumulated tolerance on the block starting at `z`. -/
def envelope (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) (b : ℕ → ℝ) (z : ℕ) :=
  main P H D T b z z + error P H ρ T b z

lemma envelope_nonneg (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T) (b : ℕ → ℝ) (z : ℕ) :
    0 ≤ envelope P H D ρ T b z :=
  add_nonneg (maximum_nonneg _) <| sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (defect_nonneg hρ ht _)

/-- A pointwise inequality for every atom, including arbitrary cutoffs. -/
theorem envelope_bound (hn : Net W H D ρ) (ht : 0 < T)
    (P : Finset ℕ) (b : ℕ → ℝ) (z : ℕ) :
    Sliding.Envelope W (fun n => ((gap P n * b n : ℝ) : ℂ)) z H (envelope P H D ρ T b z) := by
  intro a ha l r hl hr
  obtain ⟨d, hd, hclose⟩ := hn.approx z _ (W.restrict l r ha)
  rw [corr_range _ _ hl hr]
  let A (v : ℕ) := ((gap P (z + v) * b (z + v) : ℝ) : ℂ) * conj (cut l r a (z + v))
  let B (v : ℕ) := (gap P (z + v) : ℂ) * ((trim T (b (z + v)) : ℂ) * conj (d v))
  have h₁ : ‖∑ v ∈ range H, B v‖ ≤ main P H D T b z z :=
    norm_le_maximum (fun w : D => ∑ v ∈ range H, (gap P (z + v) : ℂ) *
      ((trim T (b (z + v)) : ℂ) * conj (w.val v))) (⟨d, hd⟩ : D)
  have h₂ : ‖∑ v ∈ range H, (A v - B v)‖ ≤ error P H ρ T b z :=
    (norm_sum_le _ _).trans <| sum_le_sum fun v hv =>
      discrepancy_term (hn.bound d hd v hv) (hclose v hv) ht _ _
  change ‖∑ v ∈ range H, A v‖ ≤ _
  have he : (∑ v ∈ range H, A v) =
      (∑ v ∈ range H, B v) + ∑ v ∈ range H, (A v - B v) := by
    rw [sum_sub_distrib, add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

lemma main_periodic_left (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) (b : ℕ → ℝ) (y : ℕ) :
    Periodic (fun x => main P H D T b x y) (modulus P) := by
  intro n
  simp only [main, Nat.add_right_comm n (modulus P), gap_periodic P _]

lemma main_periodic_right (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) (x : ℕ) :
    Periodic (main P H D T b x) q := by
  intro n
  simp only [main, Nat.add_right_comm n q, hb _]

lemma envelope_periodic (P : Finset ℕ) (H : ℕ) (D : Finset Word) [Nonempty D]
    (ρ T : ℝ) {b : ℕ → ℝ} (hb : Periodic b q) :
    Periodic (envelope P H D ρ T b) (modulus P * q) := by
  have h₁ : Periodic (gap P) (modulus P * q) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using (gap_periodic P).nsmul q
  have h₂ : Periodic b (modulus P * q) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using hb.nsmul (modulus P)
  intro n
  simp only [envelope, main, error, Nat.add_right_comm n (modulus P * q), h₁ _, h₂ _]

end Chowla.Gram
