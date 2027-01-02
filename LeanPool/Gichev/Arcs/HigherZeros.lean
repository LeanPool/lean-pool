/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.EuclidWinding

/-!
# Explicit common zero sets in higher dimensions
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Higher
open ComplexConjugate

/-- Two complex coordinates and any number of extra real coordinates.
Use e = 0 for even degree, e = 1 for odd degree. -/
def pair (d e : ℕ) (z w : ℂ) : ℂ :=
  z ^ (2 * d + e) + (conj z) ^ e * w ^ (2 * d)
/-- The mixed monomial `z^(d + e) * (conj w)^d` controlling the third equation. -/
def phase (d e : ℕ) (z w : ℂ) : ℂ :=
  z ^ (d + e) * (conj w) ^ d
/-- The real part of `(y + ix)^n + y(v + ix)^(n - 1)` in the auxiliary equations. -/
def aux (n : ℕ) (y v x : ℝ) :=
  ((⟨y, x⟩ : ℂ) ^ n).re + y * ((⟨v, x⟩ : ℂ) ^ (n - 1)).re
/-- The imaginary part of `phase` perturbed by a scaled value of `aux`. -/
def third (d e : ℕ) (z w : ℂ) :=
  (phase d e z w).im + aux (2 * d + e) w.re w.im z.re / (2 : ℝ) ^ (2 * d + e + 2)

variable {d e : ℕ} {z w : ℂ}

private theorem radius (hd : 0 < d) (hp : pair d e z w = 0) (hz : z ≠ 0) :
    ‖z‖ = ‖w‖ := by
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left hp)
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_conj, pow_add] at hh
  rw [mul_comm] at hh
  exact (pow_left_inj₀ (norm_nonneg z) (norm_nonneg w) (show 2 * d ≠ 0 by omega)).mp
    (mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)) hh)

private theorem full_imag (hp : pair d e z w = 0) (hr : ‖z‖ = ‖w‖) :
    |(phase d e z w).im| = ‖z‖^(2 * d + e) := by
  let A := phase d e z w
  have hnorm : ‖A‖ = ‖z‖^(2 * d + e) := by
    dsimp [A, phase]
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← hr, ← pow_add]
    congr 1; omega
  have hsq : A ^ 2 = -((Complex.normSq z : ℂ) ^ e * (Complex.normSq w : ℂ) ^ (2 * d)) := by
    have hu := eq_neg_of_add_eq_zero_left hp
    calc
      A ^ 2 = z ^ (2 * d + e) * z ^ e * (conj w) ^ (2 * d) := by dsimp [A, phase]; ring
      _ = _ := by
        rw [hu, ← Complex.mul_conj, ← Complex.mul_conj, mul_pow, mul_pow]
        ring
  have he : A ^ 2 = -((‖A‖^2 : ℝ) : ℂ) := by
    rw [hsq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm, ← hr]
    push_cast
    ring
  have hr' := congrArg Complex.re he
  rw [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re] at hr'
  have ht := Complex.sq_norm_sub_sq_re A
  change |A.im| = _
  rw [← hnorm, ← pow_left_inj₀ (abs_nonneg _) (norm_nonneg A) (show 2 ≠ (0 : ℕ) by decide), sq_abs]
  nlinarith [sq_nonneg A.re]

private theorem aux_bound (n : ℕ) (hn : 0 < n) (hr : ‖z‖ = ‖w‖) :
    |aux n w.re w.im z.re| ≤ 2 * (2*‖z‖) ^ n := by
  have hx := Complex.abs_re_le_norm z
  have hu := Complex.abs_re_le_norm w
  have hv := Complex.abs_im_le_norm w
  have hu' : ‖(⟨w.re, z.re⟩ : ℂ)‖ ≤ 2*‖z‖ := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    dsimp; linarith
  have hv' : ‖(⟨w.im, z.re⟩ : ℂ)‖ ≤ 2*‖z‖ := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    dsimp; linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, two_mul]
  apply add_le_add
  · apply (Complex.abs_re_le_norm _).trans
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hu' _
  · calc
      _ ≤ (2*‖z‖) * (2*‖z‖) ^ (n - 1) := by
        refine mul_le_mul (by linarith [norm_nonneg z]) ?_ (abs_nonneg _) (by positivity)
        apply (Complex.abs_re_le_norm _).trans
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hv' _
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hn]

theorem axis (hd : 0 < d) (hp : pair d e z w = 0) (ht : third d e z w = 0) :
    z = 0 := by
  by_contra hz
  have hr := radius hd hp hz
  have ha := aux_bound (2 * d + e) (by omega) hr
  have he := congrArg abs (eq_neg_of_add_eq_zero_left ht)
  rw [full_imag hp hr, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (2 * d + e + 2))] at he
  have h := (eq_div_iff (by positivity : (2 : ℝ) ^ (2 * d + e + 2) ≠ 0)).mp he
  rw [pow_add (2 : ℝ) (2 * d + e) 2] at h
  rw [mul_pow] at ha
  have hx : 0 < ‖z‖ := norm_pos_iff.mpr hz
  nlinarith [show 0 < 2 ^ (2 * d + e)*‖z‖^(2 * d + e) by positivity]

private theorem on_axis (n : ℕ) (hn : 0 < n) (y v : ℝ) :
    aux n y v 0 = y * (y ^ (n - 1) + v ^ (n - 1)) := by
  have he (r : ℝ) : (⟨r, 0⟩ : ℂ) = r := rfl
  rw [aux, he, he, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re, mul_add,
    ← pow_succ' y, Nat.sub_add_cancel hn]

private theorem vanish_odd (y v : ℝ) :
    aux (2 * d + 1) y v 0 = 0 ↔ y = 0 := by
  rw [on_axis _ (by omega), Nat.add_sub_cancel]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_mul]⟩
  by_contra hy
  have ha : 0 < y ^ (2 * d) + v ^ (2 * d) := by
    rw [pow_mul, pow_mul]
    exact add_pos_of_pos_of_nonneg (pow_pos (sq_pos_of_ne_zero hy) _) (by positivity)
  exact (mul_ne_zero hy ha.ne') h

variable {j : ℕ} {Y : Fin j → ℝ}

/-- The unit sphere equation in two complex coordinates and `j` real coordinates. -/
def unit (z w : ℂ) (Y : Fin j → ℝ) : Prop :=
  ‖z‖^2 + ‖w‖^2 + ∑ i, (Y i) ^ 2 = 1

/-- A point of the unit sphere where `pair`, `third` and all additional equations vanish. -/
def common (d e : ℕ) (z w : ℂ) (Y : Fin j → ℝ) : Prop :=
  unit z w Y ∧ pair d e z w = 0 ∧ third d e z w = 0 ∧
  ∀ i, aux (2 * d + e) (Y i) w.im z.re = 0

/-- No common unit zero in even degree. -/
theorem even_empty (hd : 0 < d) : ¬ common d 0 z w Y := by
  rintro ⟨hs, hp, ht, hy⟩
  have hz := axis hd hp ht
  subst z
  have hw : w = 0 := by
    have hu : w ^ (2 * d) = 0 := by
      simpa [pair, zero_pow (show 2 * d ≠ 0 by omega)] using hp
    exact eq_zero_of_pow_eq_zero hu
  subst w
  have he : Y = 0 := by
    funext i
    have h := hy i
    change aux (2 * d + 0) (Y i) 0 0 = 0 at h
    rw [on_axis _ (by omega), zero_pow (by omega), add_zero, ← pow_succ',
      Nat.sub_add_cancel (by omega)] at h
    exact eq_zero_of_pow_eq_zero h
  simp [unit, he] at hs

private theorem pole (_hd : 0 < d) (w : ℂ) (hw : w.re = 0) (hv : ‖w‖ = 1) :
    common d 1 0 w (0 : Fin j → ℝ) := by
  have ht : aux (2 * d + 1) w.re w.im 0 = 0 := (vanish_odd _ _).mpr hw
  refine ⟨by simp [unit, hv], by simp [pair], ?_, fun i => (vanish_odd _ _).mpr rfl⟩
  simp [third, phase, ht]

/-- Exactly the two poles in odd degree at least three. -/
theorem odd_two (hd : 0 < d) :
    common d 1 z w Y ↔ z = 0 ∧ (w = Complex.I ∨ w = -Complex.I) ∧ Y = 0 := by
  constructor
  · rintro ⟨hs, hp, ht, hy⟩
    have hz := axis hd hp ht
    subst z
    have he : Y = 0 := funext fun i => (vanish_odd _ _).mp (hy i)
    have hu : w.re = 0 := by
      apply (vanish_odd (d:=d) _ _).mp
      simpa [third, phase, div_eq_zero_iff] using ht
    refine ⟨rfl, ?_, he⟩
    have hv : w.im ^ 2 = 1 := by
      simp [unit, he, Complex.sq_norm, Complex.normSq_apply, hu] at hs
      nlinarith
    rcases (sq_eq_one_iff.mp hv) with h|h
    · left;exact Complex.ext hu h
    · right;apply Complex.ext <;> simp [hu, h]
  · rintro ⟨rfl, h, rfl⟩
    rcases h with rfl|rfl <;> apply pole hd <;> simp

end ForgetDB.Harmonics.Signed.Gichev.Higher
