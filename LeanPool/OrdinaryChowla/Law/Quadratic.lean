/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Integral
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squared errors of finite predictions -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable (u : Cut) (b : ℕ) {f g h : Obs}

theorem abs_L_eq {n : ℕ} (hn : 0 < n) : |L n| = 1 := by
  simp [L, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

theorem abs_L (n : ℕ) : |L n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, L]
  exact (abs_L_eq (Nat.pos_of_ne_zero hn)).le

theorem L_mul (d n : ℕ) : L (d * n) = L d * L n := by
  simp [L, ArithmeticFunction.liouville_apply_mul]

theorem L_sq {d : ℕ} (hd : 0 < d) : L d ^ 2 = 1 := by
  rw [← sq_abs, abs_L_eq hd, one_pow]

theorem unit_L : UnitBound fun _ n => L n := fun _ n => abs_L n

theorem bdd_L : Bdd fun _ n => L n := unit_L.bdd

/-- Limiting mean square discrepancy between two observations. -/
def sqerr (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (f X n - g X n) ^ 2)

/-- Mean square error in predicting the Liouville sign. -/
def loss (u : Cut) (b : ℕ) (f : Obs) : ℝ := sqerr u b (fun _ n => L n) f

theorem sqerr_nonneg (hf : Bdd f) (hg : Bdd g) : 0 ≤ sqerr u b f g :=
  I_nonneg u b (hf.sub hg).sq fun _ _ => sq_nonneg _

theorem loss_nonneg (hf : Bdd f) : 0 ≤ loss u b f := sqerr_nonneg u b bdd_L hf

theorem sqerr_comm (f g : Obs) : sqerr u b f g = sqerr u b g f := by
  exact I_congr u b fun _ _ _ _ => sub_sq_comm _ _

/-- Projection of a real number onto the interval `[-1,1]`. -/
def clip (x : ℝ) := max (-1 : ℝ) (min 1 x)

theorem abs_clip (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_dist {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) : |x - clip y| ≤ |x - y| := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  rcases le_total y (-1) with h|h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_of_nonneg (by linarith : 0 ≤ x - -1),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith
  rcases le_total y 1 with k|k
  · rw [clip, min_eq_right k, max_eq_right h]
  rw [clip, min_eq_left k, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
    abs_of_nonpos (by linarith : x - 1 ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
  linarith

theorem unit_clip (f : Obs) : UnitBound fun X n => clip (f X n) := fun _ _ => abs_clip _

theorem loss_clip (hf : Bdd f) : loss u b (fun X n => clip (f X n)) ≤ loss u b f := by
  apply I_mono u b (bdd_L.sub (unit_clip f).bdd).sq (bdd_L.sub hf).sq
  intro X n
  rw [← sq_abs, ← sq_abs (L n - f X n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (abs_L n) _) _

theorem loss_midpoint (hf : Bdd f) (hg : Bdd g) :
    4 * loss u b (fun X n => (f X n + g X n) / 2) =
    2 * loss u b f + 2 * loss u b g - sqerr u b f g := by
  have hh : Bdd (fun X n => (f X n + g X n) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hf.add hg).mul (bdd_const _)
  unfold loss sqerr
  rw [← I_const_mul _ _ 4 (bdd_L.sub hh).sq, ← I_const_mul _ _ 2 (bdd_L.sub hf).sq,
    ← I_const_mul _ _ 2 (bdd_L.sub hg).sq]
  have ha := (bdd_const 2).mul (bdd_L.sub hf).sq
  have hb := (bdd_const 2).mul (bdd_L.sub hg).sq
  rw [← I_add _ _ ha hb, ← I_sub _ _ (ha.add hb) (hf.sub hg).sq]
  exact I_congr _ _ fun _ _ _ _ => by ring

/-- Pairing of the prediction residual with a test observation. -/
def resid (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (L n - f X n) * g X n)

theorem loss_variation (hf : Bdd f) (hg : Bdd g) (t : ℝ) :
    loss u b (fun X n => f X n + t * g X n) =
    loss u b f - (2 * t) * resid u b f g + t ^ 2 * I u b (fun X n => (g X n) ^ 2) := by
  unfold loss sqerr resid
  have ha := (bdd_L.sub hf).sq
  have hb := (bdd_L.sub hf).mul hg
  rw [← I_const_mul _ _ _ hb, ← I_const_mul _ _ _ hg.sq,
    ← I_sub _ _ ha ((bdd_const _).mul hb),
    ← I_add _ _ (ha.sub ((bdd_const _).mul hb)) ((bdd_const _).mul hg.sq)]
  exact I_congr _ _ fun _ _ _ _ => by ring

/-- Cauchy–Schwarz against the constant function, without normalizing by b. -/
theorem I_sq_le (hf : Bdd f) :
    I u b f ^ 2 ≤ b * I u b (fun X n => (f X n) ^ 2) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_I u b hf).pow 2) ((tendsto_I u b hf.sq).const_mul (b : ℝ))
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  have e := Finset.sum_mul_sq_le_sq_mul_sq (range (b * X)) (fun _ => (1 : ℝ))
    (fun i => f X (i + 1))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_one] at e
  simp only [raw]
  field_simp
  linarith only [e]

theorem I_dist_sq_le (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => |f X n - g X n|) ^ 2 ≤ b * sqerr u b f g := by
  simpa only [sq_abs, sqerr] using I_sq_le u b (hf.sub hg).abs

end Chowla.Law
