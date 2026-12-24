/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Erase.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximate dictionaries

The test need only lie within a specified sup norm distance of an entry.
Only the primes of the given band and the positions of the word are used.
-/

@[expose] public section
noncomputable section

/-! ## Limits for prime deletion

The period estimate becomes small when the log of the number of arrays
is little-o of the number of primes. No growth assumption on the product
of the primes relative to the band index is needed in the iterated limit.
-/

section

open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {ι : Type*} {l : Filter ι}
variable {P : ι → ℕ} {S : ι → Finset ℕ}
variable {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- A fixed parameter can be used at every sufficiently late band. -/
lemma price_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 3 ∧
      ∀ᶠ i in l, price (S i).card (Fintype.card (D i)) t < ε := by
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hm
  have hR : Tendsto
      (fun i => Real.log (4 * Fintype.card (D i)) / (S i).card) l (𝓝 0) := by
    refine (show Tendsto (fun i => Real.log 4 / (S i).card +
      Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0) from
        by simpa using h4.add hd).congr' ?_
    filter_upwards with i
    have hD : 0 < (Fintype.card (D i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul (by norm_num) hD.ne', add_div]
  let t := min (ε / 40) (1 / 3)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, min_le_right _ _, ?_⟩
  have hT : Tendsto (fun i => price (S i).card (Fintype.card (D i)) t) l
      (𝓝 (18 * t)) := by
    simpa only [price, mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds (x := 18 * t)).add ((hR.const_mul 2).div_const t)
  exact hT.eventually (gt_mem_nhds (by linarith [show t ≤ ε / 40 from min_le_left _ _]))

/-- Main complete-period limit for a growing dictionary, uniform in its entries. -/
theorem cost_tendsto (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {A : ∀ i, D i → ℕ → ℕ → ℂ} (hA : ∀ᶠ i in l, Bounded (P i) (S i) (A i)) :
    Tendsto (fun i => cost (P i) (S i) (A i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t, ht, ht', hu⟩ := price_small hm hd he
  filter_upwards [hP, hp, hb, hA, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hAi hui hmi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  exact (period_bound hPi hpi (card_pos.mp hmi) hbi hAi ht ht').trans_lt hui

/-- First let the ordinary cutoff tend to infinity, then let the band grow.
The dictionary itself can be chosen after both parameters have been fixed. -/
theorem ordinary_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop,
      ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
        mean X (worst (P i) (S i) A) < ε := by
  obtain ⟨t, ht, ht', hu⟩ := price_small hm hd hε
  filter_upwards [hP, hp, hb, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hui hmi
  let c := price (S i).card (Fintype.card (D i)) t
  have hT : Tendsto (fun X : ℕ => (1 + (modulus (S i) : ℝ) / X) * c) atTop (𝓝 c) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (modulus (S i) : ℝ))).mul_const c
  filter_upwards [eventually_gt_atTop 0, hT.eventually (gt_mem_nhds hui)] with X hX hU
  exact fun _ hA => (ordinary_bound hPi hpi (card_pos.mp hmi) hbi hA ht ht' hX).trans_lt hU

end Chowla.Erase

end

open Finset Filter
namespace Chowla.Erase

variable {P : ℕ} {S : Finset ℕ}

/-- Worst-case deterministic bound for one array. -/
lemma norm_discrepancy_three (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : ℕ → ℕ → ℂ} (hA : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v‖ ≤ 1) (z : ℕ) :
    ‖discrepancy P S A z‖ ≤ 3 := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [discrepancy, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun p hp => norm_row_le hP
    (hb p hp).1 (hb p hp).2 (hA p hp) z) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma discrepancy_diff_div (A B : ℕ → ℕ → ℂ) (c : ℂ) (z : ℕ) :
    discrepancy P S (fun p v => (A p v - B p v) / c) z =
      (discrepancy P S A z - discrepancy P S B z) / c := by
  have hr (p : ℕ) :
      row P p (fun v => (A p v - B p v) / c) z = (row P p (A p) z - row P p (B p) z) / c := by
    simp only [row, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
    rw [div_right_comm, sub_div]
  simp only [discrepancy, hr, ← sum_div, sum_sub_distrib]
  rw [div_right_comm, sub_div]

lemma norm_discrepancy_sub_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v - B p v‖ ≤ δ) (z : ℕ) :
    ‖discrepancy P S A z - discrepancy P S B z‖ ≤ 3 * δ := by
  have h' : ∀ p ∈ S, ∀ v ∈ range P, ‖(A p v - B p v) / (δ : ℂ)‖ ≤ 1 := by
    intro p hp v hv
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
    exact h p hp v hv
  have hh := norm_discrepancy_three hP hs hb
    (A := fun p v => (A p v - B p v) / (δ : ℂ)) h' z
  rwa [discrepancy_diff_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ, div_le_iff₀ hδ] at hh

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Supremum norm approximation on the relevant entries. -/
def Approximates (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ)
    (B : ℕ → ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ d, ∀ p ∈ S, ∀ v ∈ range P, ‖B p v - A d p v‖ ≤ δ

/-- Pointwise estimate independent of how the test and its approximant were chosen. -/
theorem norm_le_worst_add (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : Approximates P S A B δ) (z : ℕ) :
    ‖discrepancy P S B z‖ ≤ worst P S A z + 3 * δ := by
  obtain ⟨d, hd⟩ := h
  have hh := norm_discrepancy_sub_le hP hs hb hδ (A := B) (B := A d) hd z
  have hw := norm_discrepancy_le (P := P) (S := S) A d z
  exact le_trans (norm_le_norm_sub_add _ (discrepancy P S (A d) z)) (by linarith only [hh, hw])

theorem approx_mean_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤ mean X (worst P S A) + 3 * δ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ (∑ i ∈ range X, (worst P S A (i + 1) + 3 * δ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => norm_le_worst_add hP hs hb hδ (h (i + 1)) (i + 1)) hx.le
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div, mul_div_cancel_left₀
        _ hx.ne']
      rfl

/-- Ordinary estimate with both the finite-cutoff and approximation costs. -/
theorem approx_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3)
    {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t + 3 * δ :=
  (approx_mean_le hP hs hb hδ h hX).trans
    (add_le_add_left (ordinary_bound hP hp hs hb hA ht ht' hX) _)

/-- This form allows the family of dictionaries to be chosen at the fixed
precision ε/6 before sending the band and cutoff parameters to infinity. -/
theorem approx_ordinary_small {ι : Type*} {l : Filter ι} {P : ι → ℕ} {S : ι → Finset ℕ}
    {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (nhds 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop, ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
      ∀ B : ℕ → ℕ → ℕ → ℂ, (∀ n, Approximates (P i) (S i) A (B n) (ε / 6)) →
        mean X (fun n => ‖discrepancy (P i) (S i) (B n) n‖) < ε := by
  have he := ordinary_small hm hd hP hp hb (half_pos hε)
  filter_upwards [he, hP, hb, hm.eventually (eventually_gt_atTop 0)] with i hi hPi hbi hmi
  filter_upwards [hi, eventually_gt_atTop 0] with X hU hX
  intro A hA B hB
  have hh := approx_mean_le hPi (card_pos.mp hmi) hbi
    (show 0 < ε / 6 by positivity) hB hX
  linarith only [hh, hU A hA]

end Chowla.Erase
