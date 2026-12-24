/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.Envelope
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Finite pulse localization at every sufficiently large base size
At level j the exponent at which we estimate the tail is 2^(k-j) 5^j m.
Thus adjoining levels are A² and A⁵ for a common integer power-of-two A. -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

/-- Explicit target logarithm of the inverse amplitude, with no random subsequence. -/
def exponent (k m i : ℕ) := 2 ^ (k - i) * 5 ^ i * m

/-- Initial number of sites used by the seed in the open-register convention. -/
def initialLength (k m : ℕ) := 2 * (2 ^ k * m) + 2

/-- Ratio budget after each exact improvement. -/
def ratioBudget (L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => 2 * ratioBudget L i + 1

private theorem ratio_succ (L i : ℕ) : ratioBudget L i + 1 = 2 ^ i * (L + 1) := by
  induction i with
  | zero => simp [ratioBudget]
  | succ i ih =>
    rw [ratioBudget, pow_succ]
    nlinarith only [ih]

private theorem exp_ge_base (k m i : ℕ) : m ≤ exponent k m i := by
  unfold exponent
  have h : 1 ≤ (2 : ℕ) ^ (k - i) * 5 ^ i := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simpa using Nat.mul_le_mul_right m h

/-- The native seed starts the explicit scale induction. -/
private noncomputable def seedEnvelope (t : ℕ) (room : 4 * (2 * t + 2) ≤ 2 ^ t) :
    Envelope (2 ^ t) (2 * t + 2) ((t : ℝ) + 4) := by
  refine ⟨seed t, 2 * t + 2, ?_, ?_, ?_, room, ?_, ?_⟩
  · simp [seed, coeff_zero_eq_eval_zero]
  · exact (seed_degree t).trans (by omega)
  · rw [seed_amplitude, div_pow]; norm_num
  · exact Nat.le_mul_of_pos_right _ (best_pos _)
  · have h := energy_cap (seed t) (2 * t + 2); push_cast at h; linarith

/-- Iterate the same native pulse k times for any base m past the explicit slack test.
The base can be arbitrarily large (see `eventual_slack` below). -/
@[no_expose] noncomputable def completeEnvelope (k m : ℕ)
    (room : 8 * (2 ^ k * (initialLength k m + 1)) ≤ 2 ^ m) :
    Envelope (2 ^ (5 ^ k * m)) (ratioBudget (initialLength k m) k)
      ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * m + 4)) := by
  let L := initialLength k m
  let e := exponent k m
  have inductionStep (i : ℕ) (hi : i ≤ k) :
      Envelope (2 ^ (e i)) (ratioBudget L i) ((2 : ℝ) ^ i * ((2 : ℝ) ^ k * m + 4)) := by
    induction i with
    | zero =>
      have e0 : e 0 = 2 ^ k * m := by simp [e, exponent]
      have h4 : 4 * L ≤ 8 * (2 ^ k * (L + 1)) := by nlinarith [Nat.one_le_pow k 2 (by decide)]
      have h2 : 2 ^ m ≤ 2 ^ (e 0) := Nat.pow_le_pow_right (by decide) (exp_ge_base ..)
      have b := seedEnvelope (2 ^ k * m) (show 4 * L ≤ 2 ^ (2 ^ k * m) by
        rw [← e0]; exact h4.trans (room.trans h2))
      simpa [ratioBudget, L, initialLength, e0] using b
    | succ i ih =>
      have hik : i < k := by omega
      let d := 2 ^ (k - (i + 1)) * 5 ^ i * m
      let A := 2 ^ d
      have hpA : 0 < A := by dsimp [A]; positivity
      have eold : e i = 2 * d := by
        have hsub : k - i = k - (i + 1) + 1 := by omega
        dsimp [e, d, exponent]; rw [hsub, pow_succ]; ring
      have enew : e (i + 1) = 5 * d := by dsimp [e, d, exponent]; rw [pow_succ]; ring
      have hN : 2 ^ (e i) = A ^ 2 := by rw [eold, Nat.mul_comm, pow_mul]
      have hN' : 2 ^ (e (i + 1)) = A ^ 5 := by rw [enew, Nat.mul_comm, pow_mul]
      have hd : m ≤ d := by
        have h : 1 ≤ (2 : ℕ) ^ (k - (i + 1)) * 5 ^ i := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact le_trans (by simp : m ≤ 1 * m) (Nat.mul_le_mul_right m h)
      have hDA : 8 * (ratioBudget L i + 1) ≤ A := by
        rw [ratio_succ]
        calc
          _ ≤ 8 * (2 ^ k * (L + 1)) := by gcongr
          _ ≤ 2 ^ m := room
          _ ≤ _ := Nat.pow_le_pow_right (by decide) hd
      have hDreal : ((ratioBudget L i : ℝ) + 1) * 8 ≤ A := by exact_mod_cast (by
        nlinarith only [hDA] : (ratioBudget L i + 1) * 8 ≤ A)
      have hπ : ((ratioBudget L i : ℝ) + 1) * (2 * Real.pi) ≤ A := by
        apply le_trans _ hDreal; apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.pi_lt_four]
      have old := ih (by omega)
      rw [hN] at old
      have new := old.advance hpA (by omega) hπ
      rw [hN']
      convert new using 1
      · rfl
      · rw [pow_succ]; ring
  have r := inductionStep k (le_refl k)
  simpa [e, exponent, L] using r

private theorem square_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ (2 : ℕ) m]; nlinarith [Nat.mul_le_mul_right (m - 2) hm,
    Nat.sub_add_cancel (by omega : 2 ≤ m), Nat.zero_le ((m - 2) ^ 2)]

/-- Every sufficiently large base satisfies the envelope's slack test, with an explicit
threshold; no irrationality measure or density assumption is used. -/
theorem eventual_slack (k m : ℕ) (large : 8 * 2 ^ k * (2 * 2 ^ k + 3) + 4 ≤ m) :
    8 * (2 ^ k * (initialLength k m + 1)) ≤ 2 ^ m := by
  have hm : 4 ≤ m := by omega
  have h : 8 * 2 ^ k * (2 * 2 ^ k + 3) ≤ m := by omega
  apply le_trans _ (square_le_two_pow hm)
  unfold initialLength
  have a : 3 ≤ 3 * m := by omega
  have b := Nat.mul_le_mul_left (8 * 2 ^ k) a
  nlinarith [Nat.mul_le_mul_right m h]

end C200.Entropy.Pulse
