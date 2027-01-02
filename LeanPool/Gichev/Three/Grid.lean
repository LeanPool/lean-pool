/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Reflect

/-!
# Common angles of trigonometric waves
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

variable {k d p : ℕ} {x : ℝ}

lemma multiple (hd : d ∣ p) (h : sn d x = 0) : sn p x = 0 := by
  obtain ⟨b, hb⟩ := hd
  rw [hb, sn, Nat.cast_mul, mul_comm (d : ℝ), mul_assoc, ←ratio_eq,
    show sin ((d : ℝ) * x) = 0 from h, mul_zero]

lemma grid_meet (h : sn k x = 0) (e : sn p x = 0) : sn (k.gcd p) x = 0 := by
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp h
  obtain ⟨i, hi⟩ := Real.sin_eq_zero_iff.mp e
  have he := Nat.gcd_eq_gcd_ab k p
  have hr : (↑(k.gcd p) : ℝ) = k * (k.gcdA p : ℝ) + p * (k.gcdB p : ℝ) := by
    exact_mod_cast he
  apply Real.sin_eq_zero_iff.mpr
  refine ⟨j * k.gcdA p + i * k.gcdB p, ?_⟩
  push_cast
  linear_combination -x * hr + (k.gcdA p : ℝ) * hj + (k.gcdB p : ℝ) * hi

lemma lattice (hk : k > 0) (c : ℕ → ℝ) (N : ℕ) :
    ∃ d : ℕ, d > 0 ∧ d ∣ k ∧ (∀ p < N, c p ≠ 0 → d ∣ p) ∧
      ∀ x, sn k x = 0 → (sn d x = 0 ↔ ∀ p < N, c p * sn p x = 0) := by
  induction N with
  | zero => exact ⟨k, hk, dvd_refl _, by simp, fun x h => by simp [h]⟩
  | succ N ih =>
    obtain ⟨d, hp, hk', hd, H⟩ := ih
    by_cases hc : c N = 0
    · exact ⟨d, hp, hk', by rw [Nat.forall_lt_succ_right];simpa [hc] using hd, fun x h => by
        rw [Nat.forall_lt_succ_right];simpa [hc] using H x h⟩
    refine ⟨d.gcd N, Nat.gcd_pos_of_pos_left _ hp, dvd_trans (Nat.gcd_dvd_left _ _) hk', ?_, ?_⟩
    · intro p h he
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hp|rfl
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (hd p hp he)
      exact Nat.gcd_dvd_right _ _
    intro x h
    rw [Nat.forall_lt_succ_right, ←H x h, mul_eq_zero, or_iff_right hc]
    exact ⟨fun z => ⟨multiple (Nat.gcd_dvd_left _ _) z, multiple (Nat.gcd_dvd_right _ _) z⟩,
      fun z => grid_meet z.1 z.2⟩

lemma cos_sq {t : ℝ} (h : sin t = 0) : cos t ^ 2 = 1 := by
  simpa [h] using sin_sq_add_cos_sq t

lemma phase_adjust (hd : d ∣ k) (p : ℕ) (u : ℝ) (h : sn d x = 0) :
    cos (k * x) * cos (d * x) * rot (p + k + d) u x = rot p u x := by
  have h1 : sin (k * x) = 0 := multiple hd h
  have h2 : sin (d * x) = 0 := h
  have E : ↑(p + k + d) * x - u = ((p : ℝ) * x - u) + (k * x + d * x) := by push_cast;ring
  rw [rot, rot, E, cos_add, cos_add, sin_add, h1, h2]
  linear_combination cos (p * x - u) * cos (d * x) ^ 2 * cos_sq h1 + cos (p * x - u) * cos_sq h2

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
