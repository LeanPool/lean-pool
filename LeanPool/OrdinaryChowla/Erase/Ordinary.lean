/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import LeanPool.OrdinaryChowla.Erase.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordinary means of maximal prime discrepancies

Use exact periodicity of the maximum, even when the chosen dictionary entry
is allowed to change with the starting position. The complete period is held
fixed as the ordinary cutoff goes to infinity.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {Q : ℕ} {f : ℕ → ℝ}

/-- One complete period, beginning at zero. -/
def periodMean (Q : ℕ) (f : ℕ → ℝ) : ℝ := (∑ z ∈ range Q, f z) / (Q : ℝ)

lemma period_sum_shift (h : Function.Periodic f Q) :
    ∑ z ∈ range Q, f (z + 1) = ∑ z ∈ range Q, f z := by
  have he := sum_range_succ' f Q
  rw [sum_range_succ, show f Q = f 0 by simpa using h 0] at he
  exact (add_right_cancel he).symm

/-- The discrepancy of a prefix from its expected sum is itself periodic. -/
lemma centered_periodic (hQ : 0 < Q) (h : Function.Periodic f Q) :
    Function.Periodic
      (fun N : ℕ => (∑ z ∈ range N, f (z + 1)) - N * periodMean Q f) Q := by
  intro N
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hf : ∀ i, f (Q + i + 1) = f (i + 1) := fun i =>
    (congrArg f (show Q + i + 1 = i + 1 + Q by omega)).trans (h (i + 1))
  dsimp only
  rw [Nat.add_comm N Q, sum_range_add, period_sum_shift h, Nat.cast_add, periodMean]
  simp_rw [hf]
  field_simp
  ring

lemma prefix_error (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 0 < N) :
    |mean N f - periodMean Q f| ≤ (∑ z ∈ range Q, f z) / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := N % Q
  have hr : r ≤ Q := (Nat.mod_lt N hQ).le
  have he :
      mean N f - periodMean Q f =
        ((∑ z ∈ range r, f (z + 1)) - r * periodMean Q f) / (N : ℝ) := by
    have he' := (centered_periodic hQ h).map_mod_nat N
    unfold mean
    rw [he']
    field_simp
  rw [he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have hmean : 0 ≤ periodMean Q f :=
    div_nonneg (sum_nonneg fun _ _ => hf _) hq.le
  have hsum : (∑ z ∈ range r, f (z + 1)) ≤ ∑ z ∈ range Q, f z := by
    rw [← period_sum_shift h]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => hf _
  have hrm : (r : ℝ) * periodMean Q f ≤ ∑ z ∈ range Q, f z := by
    refine (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ Q by exact_mod_cast hr) hmean).trans ?_
    rw [periodMean, mul_div_cancel₀ _ hq.ne']
  have h₁ := sum_nonneg (s := range r) (fun i _ => hf (i + 1))
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hmean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_periodic_mean (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun N => mean N f) atTop (𝓝 (periodMean Q f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (∑ z ∈ range Q, f z)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with N hN hE
  rw [Real.dist_eq]
  exact (prefix_error hQ h hf hN).trans_lt hE

variable {D : Type*} [Fintype D] [Nonempty D] {P : ℕ} {S : Finset ℕ}

/-- Limiting error over a full period. -/
def cost (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : ℝ :=
  periodMean (modulus S) (worst P S A)

lemma cost_nonneg (A : D → ℕ → ℕ → ℂ) : 0 ≤ cost P S A :=
  div_nonneg (sum_nonneg fun z _ => worst_nonneg A z) (Nat.cast_nonneg _)

/-- Holding the prime set and dictionary fixed, the maximum averaged over
`n = 1, …, X` converges to its complete-period value. -/
theorem tendsto_worst (hp : ∀ p ∈ S, Nat.Prime p) (A : D → ℕ → ℕ → ℂ) :
    Tendsto (fun X => mean X (worst P S A)) atTop (𝓝 (cost P S A)) :=
  tendsto_periodic_mean (modulus_pos hp) (worst_periodic A) (worst_nonneg A)

/-- A finite cutoff bound for the maximum over all tests. -/
theorem ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (worst P S A) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  have hh := (le_abs_self _).trans
    (prefix_error (modulus_pos hp) (worst_periodic (P := P) A) (worst_nonneg A) hX)
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  calc
    _ ≤ (1 + (modulus S : ℝ) / X) * periodMean (modulus S) (worst P S A) := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, show (modulus S : ℝ) *
        periodMean (modulus S) (worst P S A) = ∑ z ∈ range (modulus S), worst P S A z by
          rw [periodMean, mul_div_cancel₀ _ hq.ne']]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (period_bound hP hp hs hb hA ht ht') (by positivity)

/-- A finite cutoff bound for arbitrary, possibly nonperiodic choices. -/
theorem adaptive_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (A (which n)) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  apply le_trans _ (ordinary_bound hP hp hs hb hA ht ht' hX)
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => norm_discrepancy_le A (which (i + 1)) (i + 1)) (Nat.cast_nonneg _)

end Chowla.Erase
