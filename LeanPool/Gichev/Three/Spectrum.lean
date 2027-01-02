/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Attain

/-!
# The index spectrum for prescribed orders
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

lemma negative (d : ℕ) : Winds (w (sn d) (rot d 0)) (-(d : ℤ)) := by
  let A (t : I) := π / 2 - d * (2 * π * t)
  have heq (t) : w (sn d) (rot d 0) t = Complex.exp ((A t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    apply Complex.ext <;> simp only [w, sn, rot, sub_zero, A,
      cos_pi_div_two_sub, sin_pi_div_two_sub,
      Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  refine ⟨fun t => (heq t).trans_ne (Complex.exp_ne_zero _), A, by unfold A; fun_prop,
    by simp [A], fun t => ?_⟩
  rw [heq, Complex.arg_exp_mul_I, Angle.coe_toIocMod]

lemma positive (d : ℕ) : Winds (w (sn d) (rot d π)) d := by
  have H := (negative d).conj
  have E : (fun t => starRingEnd ℂ (w (sn d) (rot d 0) t)) = w (sn d) (rot d π) := by
    funext t;apply Complex.ext <;> simp [w, rot, cos_sub]
  rwa [E, neg_neg] at H

lemma flat (d : ℕ) : Winds (w (sn d) (rot 0 0)) 0 := by
  rw [show rot 0 0 = fun _ => 1 by funext t;simp [rot]]
  have hp := replaceX (show Loop (fun _ => 1) from ⟨continuous_const, rfl⟩)
    (show Loop (fun _ => 0) from ⟨continuous_const, rfl⟩) (sn_loop d) (D:=0)
    (by intro t h;norm_num at h)
  exact hp.mp (Winds.const Complex.I_ne_zero)

variable {k l : ℕ} {B : ℝ} {D : ℤ}
theorem realization (hk : k > 0) (hb : B ≠ 0) (a : Allowed (k.gcd l) D) :
    ∃ p q u, l < p ∧ p < q ∧ Index k (tri l p q B u) D := by
  rcases a with rfl|a
  · exact build hk hb (one_dvd k) (one_dvd l) 0 0 (by simp [rot]) (flat 1)
  have h := dvd_trans a (Nat.gcd_dvd_left k l)
  have e := dvd_trans a (Nat.gcd_dvd_right k l)
  have N : ∀ t, sn D.natAbs t = 0 → cos (D.natAbs * t) ≠ 0 :=
    fun t ht hz => by have hc := cos_sq ht;rw [hz] at hc;norm_num at hc
  by_cases HD : 0 ≤ D
  · have H := positive D.natAbs
    rw [Int.natCast_natAbs, abs_of_nonneg HD] at H
    exact build hk hb h e D.natAbs π (by simpa [rot, cos_sub] using N) H
  have H := negative D.natAbs
  rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge HD), neg_neg] at H
  exact build hk hb h e D.natAbs 0 (by simpa [rot] using N) H

/-- Exact spectrum for shared-ray harmonic jets. The reverse implication
uses just three homogeneous modes in the second coordinate. -/
theorem spectrum (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) :
    (∃ V M, Jets k l B V M ∧ Index k V D) ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by
  constructor
  · rintro ⟨V, M, J, H⟩;exact divisor_law hk hl hb J H
  intro hd
  obtain ⟨p, q, u, hp, hq, h⟩ := realization hk hb hd
  exact ⟨_, _, triple_jets k B u hp hq, h⟩
example : ¬∃ V M, Jets 12 18 1 V M ∧ Index 12 V 4 := by
  rw [spectrum (by decide) (by decide) one_ne_zero]; decide
example : ∃ V M, Jets 12 18 1 V M ∧ Index 12 V (-3) := by
  rw [spectrum (by decide) (by decide) one_ne_zero]; decide
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
