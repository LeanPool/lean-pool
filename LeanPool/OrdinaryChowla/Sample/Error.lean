/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Word
public import LeanPool.OrdinaryChowla.Law.Swap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Approximation error in the ordinary cutoff law

The loss from missing a required site is charged to the discarded term
itself. For all other terms we compare the fixed predictor on the shorter
prefix to the signed dilation of a high-accuracy predictor.
-/

@[expose] public section
open Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

/-- Indicator that a divisor count falls outside its window or a shifted count is too small. -/
def miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) (z : ℤ) : ℝ :=
  if (U ≤ w A z ∧ w A z ≤ V) ∧ (∀ s ∈ J, U ≤ wPlus A D (z + offset d s))
    then 0 else 1

/-- Total mean of the failed count tests along the divisor rows. -/
def discarded (u : Cut) (b : ℕ) (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => miss A D J U V d ((d : ℤ) * n))

private def charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (f g : Obs)
    (d : ℕ) : Obs :=
  fun X n => if d ∣ n then
    (f X n - value g X n d) ^ 2 + miss A D J U V d n else 0

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H B b : ℕ}
  {U V δ ε : ℝ} {f g : Obs} {u : Cut}

theorem bdd_W (A : Finset ℕ) (U V : ℝ) : Bdd fun _ n => W A U V n := by
  refine ⟨A.card / mass A, fun X n => ?_⟩
  rw [abs_of_nonneg (W_nonneg ..)]
  exact (W_le ..).trans (div_le_div_of_nonneg_right (w_le_card ..) (mass_nonneg _))

private theorem bdd_miss (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ) (d : ℕ) :
    Bdd fun _ n => miss A D J U V d n := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only [miss]
  split <;> simp

private theorem bdd_charge (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (hf : UnitBound f) (hg : UnitBound g) (d : ℕ) :
    Bdd (charge A D J U V f g d) := by
  have hv : UnitBound (fun X n => value g X n d) := fun X n => abs_value hg X n d
  obtain ⟨C, hc⟩ := (hf.bdd.sub hv.bdd).sq.add (bdd_miss A D J U V d)
  refine ⟨max C 0, fun X n => ?_⟩
  unfold charge
  split
  · exact (hc X n).trans (le_max_left ..)
  · rw [abs_zero]; exact le_max_right ..

private theorem charge_nonneg (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V : ℝ)
    (f g : Obs) (d X n : ℕ) : 0 ≤ charge A D J U V f g d X n := by
  unfold charge miss
  split
  · exact add_nonneg (sq_nonneg _) (by split <;> simp)
  · exact le_rfl

private theorem mean_error (T : Finset ℕ) (x : ℝ) (v : ℕ → ℝ)
    (w : ℝ) (hc : (T.card : ℝ) = w) (hw : 0 < w) :
    w * (x - (∑ d ∈ T, v d) / w) ^ 2 ≤ ∑ d ∈ T, (x - v d) ^ 2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun d => x - v d)
  simp only [one_mul, one_pow, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, mul_one] at e
  rw [show x - (∑ d ∈ T, v d) / w = (w * x - ∑ d ∈ T, v d) / w by field_simp,
    div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left e hw.le]

private theorem error_point (h : Setup A D J Q H) (hf : UnitBound f)
    (hU : 0 < U) (V : ℝ) (g : Obs) (X n : ℕ) :
    W A U V n * (f X n - clean A D J U g X n) ^ 2 ≤
      (mass A)⁻¹ * ∑ d ∈ A, charge A D J U V f g d X n := by
  unfold W
  split
  next hn =>
    let T := divisors A n
    let v := fun d => if ∀ s ∈ J, U ≤ wPlus A D ((n : ℤ) + offset d s)
      then value g X n d else 0
    have he : clean A D J U g X n = (∑ d ∈ T, v d) / w A n := by
      simp only [clean, kept, sum_filter, v, T]
    rw [he, div_eq_mul_inv, mul_comm (w A n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h.hm.le)
    apply (mean_error T (f X n) v _ (divisors_card A n) (hU.trans_le hn.1)).trans
    dsimp only [T, divisors, charge]
    rw [← sum_filter]
    apply sum_le_sum
    intro d _
    simp only [v, miss, hn, true_and]
    split
    · simp
    next =>
      have hsq : (f X n) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hf X n) 2
      rw [sub_zero]
      exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
  next =>
    rw [zero_mul]
    exact mul_nonneg (inv_nonneg.mpr h.hm.le)
      (sum_nonneg fun d _ => charge_nonneg ..)

private theorem I_charge (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2 * Q * b ≤ B)
    (U V : ℝ) (d : ℕ) (hd : d ∈ A) :
    I u (Q * b) (charge A D J U V f g d) ≤
      2 * (δ + ε) + I u b (fun _ n => miss A D J U V d ((d : ℤ) * n)) := by
  have hp := h.divpos hd
  have hdb := (Nat.mul_le_mul_right b (h.hA d hd).2.le).trans hB
  let M : Obs := fun _ n => miss A D J U V d ((d : ℤ) * n)
  let F : Obs := fun X n => L d * f X (d * n)
  have hF : Fit u b F δ := (hf.restrict hdb).dilate hp
  have hm : Bdd M := by
    simpa only [Int.natCast_mul] using
      (bdd_miss A D J U V d).comp (fun n => d * n)
  refine (I_prefix u (Nat.mul_le_mul_right b (h.hA d hd).1)
    (bdd_charge A D J U V hf.bound hg.bound d) (charge_nonneg A D J U V f g d)).trans ?_
  change I u (d * b) (fun X n => if d ∣ n then
    (f X n - value g X n d) ^ 2 + miss A D J U V d n else 0) ≤ _
  rw [I_dilate u b (fun X n => (f X n - value g X n d) ^ 2 + miss A D J U V d n) hp]
  have e (X n : ℕ) : (f X (d * n) - value g X (d * n) d) ^ 2 = (F X n - g X n) ^ 2 := by
    rw [value, Nat.mul_div_cancel_left _ hp]
    have eq : L d * (f X (d * n) - L d * g X n) = F X n - g X n := by
      rw [mul_sub, ← mul_assoc, ← sq, L_sq hp, one_mul]
    rw [← eq, mul_pow, L_sq hp, one_mul]
  simp only [e, Int.natCast_mul]
  rw [I_add u b (hF.bound.bdd.sub hg.bound.bdd).sq hm]
  exact add_le_add_left (hF.sqerr_le hg) _

theorem card_le_mass (h : Setup A D J Q H) :
    (A.card : ℝ) ≤ 2 * Q * mass A := by
  rw [mass, mul_sum]
  calc
    _ = ∑ _d ∈ A, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast h.divpos hd
      rw [← div_eq_mul_inv, one_le_div hp]
      exact_mod_cast (h.hA _ hd).2.le

theorem clean_error (h : Setup A D J Q H) (hf : Fit u B f δ)
    (hg : Fit u b g ε) (hB : 2 * Q * b ≤ B) (hU : 0 < U) (V : ℝ) :
    I u (Q * b) (fun X n => W A U V n * (f X n - clean A D J U g X n) ^ 2) ≤
      4 * Q * (δ + ε) + discarded u b A D J U V / mass A := by
  have hc (d : ℕ) (_ : d ∈ A) := bdd_charge A D J U V hf.bound hg.bound d
  have he := (bdd_W A U V).mul
    (hf.bound.bdd.sub (unit_clean A D J U hg.bound).bdd).sq
  apply (I_mono u (Q * b) he ((bdd_const _).mul (bdd_sum A _ hc))
    (error_point h hf.bound hU V g)).trans
  rw [I_const_mul _ _ _ (bdd_sum A _ hc), I_sum _ _ _ _ hc]
  calc
    _ ≤ (mass A)⁻¹ * ∑ d ∈ A, (2 * (δ + ε) +
        I u b (fun _ n => miss A D J U V d ((d : ℤ) * n))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (I_charge h hf hg hB U V))
        (inv_nonneg.mpr h.hm.le)
    _ = (mass A)⁻¹ * (A.card * (2 * (δ + ε)) + discarded u b A D J U V) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, discarded]
    _ ≤ (mass A)⁻¹ * ((2 * Q * mass A) * (2 * (δ + ε)) + discarded u b A D J U V) := by
      have hr : 0 ≤ 2 * (δ + ε) := mul_nonneg (by norm_num) (add_nonneg hf.nonneg hg.nonneg)
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (card_le_mass h) hr) _) (inv_nonneg.mpr h.hm.le)
    _ = _ := by
      have hm := h.hm
      field_simp
      ring

end Chowla.Sample
