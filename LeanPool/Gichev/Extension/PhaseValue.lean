/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PhaseMoves

/-!
# Phase formulas for the basic winding cases
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Quadrants
variable {k l m : ℕ} {u : ℝ} {D : ℤ}

theorem reflected_gcd (k l m : ℕ) (h : m + l = 2 * k ∨ l = m + 2 * k) :
    Nat.gcd k m = Nat.gcd k l := by
  have aux (d : ℕ) (hd : d ∣ k) : d ∣ m ↔ d ∣ l := by
    have hu : d ∣ 2 * k := dvd_mul_of_dvd_right hd _
    rcases h with h | h
    · rw [← h] at hu
      exact ⟨fun hm => (Nat.dvd_add_iff_right hm).mpr hu,
        fun hl => (Nat.dvd_add_iff_left hl).mpr hu⟩
    · rw [h]; exact Nat.dvd_add_iff_left hu
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left k m) ((aux _ (Nat.gcd_dvd_left k m)).mp (Nat.gcd_dvd_right k m)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left k l)
      ((aux _ (Nat.gcd_dvd_left k l)).mpr (Nat.gcd_dvd_right k l)))

/-- Predicted signed winding for the reduced frequency pair at phase `u`. -/
def answer (k l : ℕ) (u : ℝ) :=
  if k % 2 = 1 ∧ l % 2 = 1 then
    -(-1 : ℝ) ^ ((k - 1) / 2) * sgn (cos (k * u)) else 0

lemma swap_answer (hl : l > 0) : answer l k (shiftedPhase k l u) = -answer k l u := by
  by_cases e : k % 2 = 1 ∧ l % 2 = 1
  · have ec : l % 2 = 1 ∧ k % 2 = 1 := ⟨e.2, e.1⟩
    rw [answer, answer, ite_eq_left ec, ite_eq_left e]
    have w : (l : ℝ) * shiftedPhase k l u = ↑(((l - 1) / 2 + (k - 1) / 2 + 1) : ℕ) * π - k * u := by
      have hh : (2 : ℝ) * ↑(((l - 1) / 2 + (k - 1) / 2 + 1) : ℕ) = l + k := by
        exact_mod_cast (show 2 * ((l - 1) / 2 + (k - 1) / 2 + 1) = l + k by omega)
      have hh' : (l : ℝ) * shiftedPhase k l u = ((l : ℝ) + k) * π / 2 - k * u := by
        unfold shiftedPhase;field_simp; ring
      rw [hh']; linear_combination -(π / 2) * hh
    rw [w, cos_nat_mul_pi_sub, sgn_turn, pow_succ, pow_add]
    have sq : ((-1 : ℝ) ^ ((l - 1) / 2)) ^ 2 = 1 := by
      rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination ((-1 : ℝ) ^ ((k - 1) / 2) * sgn (cos (k * u))) * sq
  have ec : ¬(l % 2 = 1 ∧ k % 2 = 1) := by tauto
  simp [answer, e, ec]

lemma diagonal (hw : Winds (w (sn 1) (rot 1 u)) D) : (D : ℝ) = answer 1 1 u := by
  have h := crossing (by decide : 0 < 1) (rot_loop 1 u) hw
  norm_num [Finset.sum_range_succ, rot, ray, cos_pi_sub, sgn_neg] at h
  norm_num [answer]
  linarith

lemma constant_winding_answer (hw : Winds (w (sn 1) (rot 0 u)) D) : (D : ℝ) = answer 1 0 u := by
  have h := crossing (by decide : 0 < 1) (rot_loop 0 u) hw
  norm_num [Finset.sum_range_succ, rot, ray] at h
  norm_num [answer]
  linarith
end Quadrants
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
