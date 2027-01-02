/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Local

/-!
# Winding and root counts for polynomials on a circle
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

open unitInterval Real

theorem Winds.unique {F : I → ℂ} {a b : ℤ} (ha : Winds F a) (hb : Winds F b)
    (hc : Continuous F) (hl : F 1 = F 0) : a = b := by
  let γ : Boundary := ⟨⟨F, hc⟩, hl, ha.1⟩
  exact (Winds.eq_degree γ ha).symm.trans (Winds.eq_degree γ hb)

theorem Winds.pow {F : I → ℂ} {a : ℤ} (h : Winds F a) (k : ℕ) :
    Winds (fun t => F t ^ k) (k * a) := by
  induction k with
  | zero => simpa using Winds.const (one_ne_zero : (1 : ℂ) ≠ 0)
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul h

/-- Multiply a positive turn of the unit circle by the real scale `r`. -/
def roundPath (r : ℝ) (t : I) := (r : ℂ) * turn t
theorem round_cont (r : ℝ) : Continuous (roundPath r) := continuous_const.mul turn_cont
theorem round_end (r : ℝ) : roundPath r 1 = roundPath r 0 := by simp [roundPath, turn_closed]
theorem round_norm {r : ℝ} (hr : 0 < r) (t : I) : ‖roundPath r t‖ = r := by
  rw [roundPath, turn, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_one]
theorem round_winds {r : ℝ} (hr : 0 < r) : Winds (roundPath r) 1 := by
  unfold roundPath
  simpa only [zero_add] using
    (Winds.const (Complex.ofReal_ne_zero.mpr hr.ne')).mul turn_winds

/-- Integer indicator of the open disk of radius `r` about zero. -/
def weight (r : ℝ) (z : ℂ) : ℤ := if ‖z‖ < r then 1 else 0

theorem wind_factor {r : ℝ} (hr : 0 < r) {z : ℂ} (h : ∀ t, roundPath r t - z ≠ 0) :
    Winds (fun t => roundPath r t - z) (weight r z) := by
  by_cases hz : ‖z‖ < r
  · let F (s t : I) := roundPath r t - ((s : ℝ) : ℂ) * z
    have hc : Continuous (Function.uncurry F) := by
      have := round_cont r
      unfold Function.uncurry F; fun_prop
    have hn (s t : I) : F s t ≠ 0 := by
      intro he
      have hh := congrArg norm (sub_eq_zero.mp he)
      rw [round_norm hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg s.property.1] at hh
      nlinarith [s.property.2, norm_nonneg z]
    have he := (winds_homotopy (d := 1) F hc (by intro s; unfold F; rw [round_end]) hn).mp
      (by simpa [F] using round_winds hr)
    simpa [F, weight, hz] using he
  · let F (s t : I) := ((s : ℝ) : ℂ) * roundPath r t - z
    have hc : Continuous (Function.uncurry F) := by
      have := round_cont r
      unfold Function.uncurry F; fun_prop
    have hn (s t : I) : F s t ≠ 0 := by
      rcases lt_or_eq_of_le s.property.2 with hs | hs
      · intro he
        have hh := congrArg norm (sub_eq_zero.mp he)
        rw [norm_mul, round_norm hr, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg s.property.1] at hh
        nlinarith
      · simpa [F, hs] using h t
    have hnz : z ≠ 0 := by intro he; simp [he, hr] at hz
    have he := (winds_homotopy (d := 0) F hc (by intro s; unfold F; rw [round_end]) hn).mp
      (by simpa [F] using Winds.const (neg_ne_zero.mpr hnz))
    simpa [F, weight, hz] using he

/-- Number of roots strictly inside the disk, counting their multiset multiplicities. -/
def rootCount (s : Multiset ℂ) (r : ℝ) := (s.map (weight r)).sum

theorem count_range (s : Multiset ℂ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ rootCount s a ∧ rootCount s a ≤ rootCount s b ∧ rootCount s b ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [rootCount]
  | @cons z s ih =>
    simp only [rootCount, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one] at *
    unfold weight at *
    split_ifs <;> first | omega | linarith

theorem wind_roots (s : Multiset ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ t, (s.map (fun z => roundPath r t - z)).prod ≠ 0) :
    Winds (fun t => (s.map (fun z => roundPath r t - z)).prod) (rootCount s r) := by
  induction s using Multiset.induction_on with
  | empty => simpa [rootCount] using Winds.const (one_ne_zero : (1 : ℂ) ≠ 0)
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_ne_zero_iff] at h
    simpa only [rootCount, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] using
      (wind_factor hr (fun t => (h t).1)).mul (ih fun t => (h t).2)

end ForgetDB.Harmonics.Signed.Gichev
