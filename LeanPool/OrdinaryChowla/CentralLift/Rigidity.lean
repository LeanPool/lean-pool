/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Charts
public import LeanPool.OrdinaryChowla.Lift.Series

/-! # Interpolation on physical windows and division of branch coefficients -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {A B : Coeff} {a b d : ℕ}

/-- Add `k` to the constant coefficient without changing any higher coefficient. -/
def plusConst (A : Coeff) (k : ℤ) : Coeff := A + (fun i => if i = 0 then k else 0)

lemma plusConst_eval (d : ℕ) (A : Coeff) (k : ℤ) (t : ℝ) :
    rightEval d (plusConst A k) t = rightEval d A t + k := by
  rw [plusConst, eval_add]
  simp [rightEval, coeffEval]

lemma compare_scaled {k l : ℤ} {C R H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : ℝ, |t - C| ≤ R →
      |(rightEval d A (t / a) + k) - (rightEval d B (t / b) + l)| ≤ H)
    (hw : ((a : ℝ) * b) * max 1 (Poly.interpolation d * H) < R) :
    ∀ i : ℕ, 0 < i → i ≤ d → A i * (b : ℤ) ^ i = B i * (a : ℤ) ^ i := by
  intro i hi hd
  have hh := Poly.compare_integer (i := i) (c := C) ha hb
    (plusConst A k) (plusConst B l) d
    (by simpa only [rightEval] using
      (show ∀ t : ℝ, |t - C| ≤ R →
        |rightEval d (plusConst A k) (t / a) - rightEval d (plusConst B l) (t / b)| ≤ H by
        simpa only [plusConst_eval] using h)) hw hi hd
  simp only [plusConst, Pi.add_apply, ite_eq_right hi.ne', add_zero] at hh
  exact_mod_cast hh

lemma descend_pair (hcop : Nat.Coprime a b) (hA : Degree d A) (hB : Degree d B)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b : ℤ) ^ i = B i * (a : ℤ) ^ i) :
    ∃ D : Coeff, Degree d D ∧ A = shift a D ∧
      ∀ i : ℕ, 0 < i → i ≤ d → A i = (a : ℤ) ^ i * D i ∧ B i = (b : ℤ) ^ i * D i := by
  let U (i : ℕ) := (a ^ i).gcdA (b ^ i)
  let V (i : ℕ) := (a ^ i).gcdB (b ^ i)
  let D : Coeff := fun i => if i = 0 then A i else U i * A i + V i * B i
  have hD : Degree d D := by
    intro i hi
    simp [D, hA i hi, hB i hi]
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      A i = (a : ℤ) ^ i * D i ∧ B i = (b : ℤ) ^ i * D i := by
    have hbez : (a : ℤ) ^ i * U i + (b : ℤ) ^ i * V i = 1 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
        (hcop.pow i i).gcd_eq_one, Int.natCast_one]
    simp only [D, ite_eq_right hi.ne']
    constructor
    · linear_combination V i * h i hi hd - A i * hbez
    linear_combination -U i * h i hi hd - B i * hbez
  refine ⟨D, hD, ?_, he⟩
  funext i
  by_cases hi : i = 0
  · simp [shift, D, hi]
  by_cases hd : i ≤ d
  · exact (he i (Nat.pos_of_ne_zero hi) hd).1
  rw [hA i (lt_of_not_ge hd), hD.shifted a i (lt_of_not_ge hd)]

lemma eval_unshift (ha : 0 < a) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) (t / a) = rightEval d A t := by
  rw [eval_shift, mul_div_cancel₀ _ (show (a : ℝ) ≠ 0 by positivity)]

/-- Truncation above d does not change the evaluation used on an edge. -/
def truncate (d : ℕ) (A : Coeff) : Coeff := fun i => if i ≤ d then A i else 0

lemma degree_truncate (d : ℕ) (A : Coeff) : Degree d (truncate d A) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

lemma eval_truncate (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (truncate d A) t = rightEval d A t := by
  unfold rightEval coeffEval
  refine sum_congr rfl fun i hi => ?_
  simp only [truncate, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma descend_pair_all (ha : 0 < a) (hcop : Nat.Coprime a b)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b : ℤ) ^ i = B i * (a : ℤ) ^ i) :
    ∃ D : Coeff, ∀ t : ℝ, rightEval d A (t / a) = rightEval d D t := by
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      truncate d A i * (b : ℤ) ^ i = truncate d B i * (a : ℤ) ^ i := by
    simpa only [truncate, ite_eq_left hd] using h i hi hd
  obtain ⟨D, _, hD, _⟩ := descend_pair hcop (degree_truncate d A) (degree_truncate d B) he
  exact ⟨D, fun t => by rw [← eval_truncate, hD, eval_unshift ha]⟩

namespace Charts
variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {x y : α} {c : Hor ι} {C : ℝ}

lemma weight_small (G : Charts α ι) {q : ℕ} {t : ℝ} (hq : 0 < q)
    (h : |t - G.h * G.X x / q| ≤ G.h / q) : G.weight x (q * t) ≤ 2 ^ G.n := by
  have hq' : 0 < (q : ℝ) := by positivity
  have hh := G.hpos
  have he : q * t / G.h - G.X x = (q / G.h) * (t - G.h * G.X x / q) := by field_simp
  unfold weight
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ) / G.h)]
  apply pow_le_pow_left₀ (by positivity)
  have hl := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q : ℝ) / G.h)
  rw [show (q : ℝ) / G.h * (G.h / q) = 1 by field_simp] at hl
  linarith

lemma Compare.location (h : G.Compare C x y a b c A) (ha : a ∈ G.P) :
    |G.pos.loc (x, b) - G.pos.loc (y, a)| ≤ (2 * C) * G.Q := by
  obtain ⟨k, hk⟩ := h
  have hp : 0 < (a : ℝ) := by exact_mod_cast (G.pos.prime _ ha).pos
  have hh := G.hpos
  have hw := hk (G.h * G.X x / a)
  rw [mul_div_cancel₀ _ hp.ne', G.weight_center] at hw
  have hc := zero_le_one.trans hw.base
  have hr := hw.lr
  rw [mul_one] at hr
  let z := b * (G.h * G.X x / a) / G.h - G.X y
  have hz : |z| ≤ C := by
    apply le_trans _ hr
    change _ ≤ (1+|z|) ^ G.n
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+|z| by simp) (show 1 ≤ G.n by unfold n; omega))
  change |(b : ℝ) * G.X x - a * G.X y| ≤ _
  rw [show (b : ℝ) * G.X x - a * G.X y = z * a by unfold z; field_simp,
    abs_mul, abs_of_pos hp]
  exact (mul_le_mul hz (G.pos.band _ ha).2 hp.le hc).trans (le_of_eq (by ring))

end Charts
end Chowla.CentralLift
