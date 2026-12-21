/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Swap.Division
public import LeanPool.OrdinaryChowla.Law.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prime divisor counts in the ordinary law

The finite count of multiples gives the pair covariance. Centering
the divisor count leaves only the diagonal in its second moment.
-/

@[expose] public section

noncomputable section
open Filter Finset Chowla.Law
open scoped Topology

namespace Chowla.Swap

/-- Rounding error in the count of multiples. -/
lemma abs_sum_dvd_sub (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) - (N : ℝ) / d| ≤ 1 := by
  rw [sum_dvd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hlo : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by
    rw [add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ hd').mpr hlo],
    by linarith [(le_div_iff₀ hd').mpr hup]⟩

/-- The asymptotic density of multiples on a prefix of length bX. -/
lemma tendsto_dvd (b : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (raw b (fun _ n => if d ∣ n then (1 : ℝ) else 0))
      atTop (𝓝 ((b : ℝ) * (d : ℝ)⁻¹)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _)) ?_
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hx : (b : ℝ) * (d : ℝ)⁻¹ = (((b * X : ℕ) : ℝ) / d) / X := by
    rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ hX'.ne', div_eq_mul_inv]
  rw [Real.norm_eq_abs, raw, hx, ← sub_div, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sum_dvd_sub (b * X) hd) hX'.le

variable (u : Cut) (b : ℕ)

lemma bdd_dvd (d : ℕ) : Bdd fun _ n => if d ∣ n then (1 : ℝ) else 0 := by
  refine ⟨1, fun _ n => ?_⟩
  by_cases h : d ∣ n <;> simp [h]

lemma I_dvd {d : ℕ} (hd : 0 < d) :
    I u b (fun _ n => if d ∣ n then (1 : ℝ) else 0) = b * (d : ℝ)⁻¹ :=
  tendsto_nhds_unique (tendsto_I u b (bdd_dvd d)) ((tendsto_dvd b hd).mono_left u.large)

lemma I_dvd_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) =
    (b : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) else 0 := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then 1 else 0) =
        if p ∣ n then (1 : ℝ) else 0 := by split <;> simp
    simp only [he, I_dvd u b hp.pos, ↓reduceIte]
    ring
  · have he : raw b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) *
        (if q ∣ n then 1 else 0)) = raw b (fun _ n => if p * q ∣ n then (1 : ℝ) else 0) := by
      funext X
      simp only [raw, sum_dvd_pair (b * X) hp hq h, sum_dvd]
    rw [ite_eq_right h, add_zero, I, he, ← I, I_dvd u b (Nat.mul_pos hp.pos hq.pos),
      Nat.cast_mul, mul_inv, mul_assoc]

/-- Covariance vanishes for distinct prime labels. -/
lemma I_dvd_cov {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
      ((if q ∣ n then 1 else 0) - (q : ℝ)⁻¹)) =
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) else 0 := by
  have he (x y a c : ℝ) : (x - a) * (y - c) = x * y - x * c - a * y + a * c := by ring
  have xp := bdd_dvd p
  have xq := bdd_dvd q
  have ap := bdd_const ((p : ℝ)⁻¹)
  have aq := bdd_const ((q : ℝ)⁻¹)
  simp only [he]
  rw [I_add u b (((xp.mul xq).sub (xp.mul aq)).sub (ap.mul xq)) (ap.mul aq),
    I_sub u b ((xp.mul xq).sub (xp.mul aq)) (ap.mul xq),
    I_sub u b (xp.mul xq) (xp.mul aq), I_dvd_pair u b hp hq,
    I_mul_const u b xp, I_const_mul u b _ xq, I_dvd u b hp.pos, I_dvd u b hq.pos,
    I_const]
  ring

lemma bdd_dvd_count (a : Finset ℕ) :
    Bdd fun _ n => ∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0 :=
  bdd_sum a (fun p _ n => if p ∣ n then (1 : ℝ) else 0) (fun p _ => bdd_dvd p)

/-- Exact variance of a finite count of distinct prime divisors. -/
theorem I_prime_variance (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)) ^ 2) =
      ∑ p ∈ a, (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) := by
  let F : ℕ → Obs := fun p _ n => (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹
  have hf (p : ℕ) : Bdd (F p) := (bdd_dvd p).sub (bdd_const _)
  have hfg (p q : ℕ) : Bdd (fun X n => F p X n * F q X n) := (hf p).mul (hf q)
  simp only [← sum_sub_distrib, sq, sum_mul_sum]
  rw [I_sum u b a (fun p X n => ∑ q ∈ a, F p X n * F q X n)
    (fun p _ => bdd_sum a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q))]
  refine sum_congr rfl fun p hp => ?_
  rw [I_sum u b a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q)]
  calc
    _ = ∑ q ∈ a, if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) else 0 :=
      sum_congr rfl fun q hq => I_dvd_cov u b (ha p hp) (ha q hq)
    _ = _ := by simp [hp, sq]

theorem I_prime_variance_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)) ^ 2) ≤ (b : ℝ) * (∑ p ∈ a, (p : ℝ)⁻¹) := by
  rw [I_prime_variance u b a ha, mul_sum]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg b)

end Chowla.Swap
