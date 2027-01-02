/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Period

/-!
# Change of argument along a half wave
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- Real sign function with value zero at the origin. -/
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  split_ifs <;> first | norm_num; done | linarith

lemma sgn_turn (x : ℝ) (j : ℕ) : sgn ((-1) ^ j * x) = (-1) ^ j * sgn x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_neg_one, neg_mul, sgn_neg, ih, neg_mul]

lemma axis_at {z : ℂ} (hn : z ≠ 0) (h : z.re = 0) :
    z.arg = sgn z.im * (π / 2) := by
  rcases lt_trichotomy 0 z.im with he|he|he
  · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨h, he⟩, sgn, ite_eq_left he, one_mul]
  · exact (hn (Complex.ext h he.symm)).elim
  · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨h, he⟩, sgn,
      ite_eq_right (not_lt.mpr he.le), ite_eq_left he, neg_one_mul]

/-- On each closed half wave, the difference of the endpoint arguments
    in the right half-plane is the increment of any given lift. -/
lemma wave_delta {z : I → ℂ} {a : I → ℝ} (cz : Continuous z) (ca : Continuous a)
    (hn : ∀ t, z t ≠ 0) (ha : ∀ t, (a t : Angle) = ((z t).arg : Angle))
    (j : ℕ) (hz : ∀ t, 0 ≤ (-1 : ℝ) ^ j * (z t).re)
    (hl : (z 0).re = 0) (hr : (z 1).re = 0) :
    a 1 - a 0 = (-1 : ℝ) ^ j * (sgn (z 1).im - sgn (z 0).im) * (π / 2) := by
  let c : ℂ := ((-1 : ℝ) ^ j : ℝ)
  let f (t : I) := c * z t
  have hc : c ≠ 0 := by simp [c]
  have cf : Continuous f := continuous_const.mul cz
  have hf (t) : f t ≠ 0 := mul_ne_zero hc (hn t)
  have he (t) : (f t).re = (-1 : ℝ) ^ j * (z t).re := by
    simp only [f, c, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hi (t) : (f t).im = (-1 : ℝ) ^ j * (z t).im := by
    simp only [f, c, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have cu : Continuous (fun t => (f t).arg) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_arg ?_).comp (x := t) cf.continuousAt
    apply Complex.mem_slitPlane_iff.mpr
    rw [he]
    rcases (hz t).eq_or_lt with h|h
    · exact Or.inr fun e => hf t (Complex.ext ((he t).trans h.symm) e)
    · exact Or.inl h
  have hi' (t) : ((a t - (f t).arg : ℝ) : Angle) = -(c.arg : Angle) := by
    rw [Angle.coe_sub, ha, Complex.arg_mul_coe_angle hc (hn t)]
    abel
  have d := (AddCircle.isCoveringMap_coe (2 * π)).const_of_comp (ca.sub cu)
    (fun s t => (hi' s).trans (hi' t).symm) 1 0
  change a 1 - (f 1).arg = a 0 - (f 0).arg at d
  rw [axis_at (hf 1) (by rw [he, hr, mul_zero]), axis_at (hf 0) (by rw [he, hl, mul_zero]),
    hi, hi, sgn_turn, sgn_turn] at d
  linear_combination d
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
