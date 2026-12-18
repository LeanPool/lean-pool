/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Polynomial
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Detecting a cluster of polynomial values by one positive frequency

The square of the finite character sum pays only a single diagonal.
All constants are explicit and no trigonometric approximation is
needed. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

variable {j P D K : ℕ} {α η : ℝ}

/-- Real number within η of an integer. -/
def Near (η x : ℝ) : Prop := ∃ a : ℤ, |x - a| ≤ η

lemma near_iff (η x : ℝ) : Near η x ↔ ‖(x : UnitAddCircle)‖ ≤ η := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨a, ha⟩ => (round_le x a).trans ha, fun h => ⟨round x, h⟩⟩

private lemma large_real {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1)
    {k : ℕ} (hk : k < K) : 1 / 2 ≤ (ePhase (k * x)).re := by
  have hx' := (near_iff _ _).mp hx
  have hη : 0 ≤ η := (norm_nonneg _).trans hx'
  have hchar : ‖ePhase (k * x) - 1‖ ≤ 1 / 2 := by
    have he : (((k : ℝ) * x : ℝ) : UnitAddCircle) = k • (x : UnitAddCircle) := by
      simpa only [nsmul_eq_mul] using
        (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := k) (x := x))
    apply (CircleFourier.norm_character_sub_one_le _).trans
    rw [he]
    have hpi : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
    have hu : ‖k • (x : UnitAddCircle)‖ ≤ K * η :=
      norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr hk.le) hx' (norm_nonneg _)
        (Nat.cast_nonneg _))
    exact (mul_le_mul hpi hu (norm_nonneg _) (by norm_num)).trans (by linarith only [h])
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hchar)).1
  simp only [Complex.sub_re, Complex.one_re] at hl
  linarith

/-- Weighted exponential sum against a monomial of degree `j`. -/
def harmonicSum (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) : ℂ :=
  ∑ n ∈ range N, (W n : ℂ) * ePhase (a * (n : ℝ) ^ j)

private lemma harmonicSum_neg (W : ℕ → ℝ) (N j : ℕ) (a : ℝ) :
    harmonicSum W N j (-a) = star (harmonicSum W N j a) := by
  unfold harmonicSum
  rw [star_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [neg_mul, ← zero_sub, ePhase_sub, ePhase_zero, one_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Sum of the first `K` additive characters at frequency `x`. -/
def shortKernel (K : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range K, ePhase (k * x)

lemma shortKernel_large {x : ℝ} (hx : Near η x) (h : 16 * K * η ≤ 1) :
    (K : ℝ) ^ 2 / 4 ≤ ‖shortKernel K x‖^2 := by
  have hr : (K : ℝ) / 2 ≤ ‖shortKernel K x‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [shortKernel, Complex.re_sum]
    calc
      _ = ∑ _k ∈ range K, (1 : ℝ) / 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun k hk => large_real hx h (mem_range.mp hk)
  nlinarith only [pow_le_pow_left₀ (by positivity) hr 2]

/-- Expansion of the nonnegative weighted kernel into pair correlations. -/
theorem shortKernel_energy (W : ℕ → ℝ) (N j K : ℕ) (α : ℝ) :
    ∑ n ∈ range N, W n * ‖shortKernel K (α * (n : ℝ) ^ j)‖^2 =
      ∑ k ∈ range K, ∑ l ∈ range K, (harmonicSum W N j (((k : ℝ) - l) * α)).re := by
  have h (n : ℕ) :
      W n * ‖shortKernel K (α * (n : ℝ) ^ j)‖^2 =
        ∑ k ∈ range K, ∑ l ∈ range K, ((W n : ℂ) *
          ePhase ((((k : ℝ) - l) * α) * (n : ℝ) ^ j)).re := by
    have hsq (z : ℂ) : (‖z‖^2 : ℝ) = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, ← Complex.re_ofReal_mul, shortKernel, star_sum, sum_mul]
    simp only [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [show (((k : ℝ) - l) * α) * (n : ℝ) ^ j =
      (k : ℝ) * (α * (n : ℝ) ^ j) - (l : ℝ) * (α * (n : ℝ) ^ j) by ring, ePhase_sub]
  simp only [h, harmonicSum, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma pair_bound {N : ℕ} {W : ℕ → ℝ}
    (hW : ∑ n ∈ range N, W n ≤ 3 * P)
    (hpair : ∀ m : ℕ, 0 < m → m < K →
      8 * D * ‖harmonicSum W N j (m * α)‖ ≤ (P : ℝ))
    (k : ℕ) (hk : k < K) (l : ℕ) (hl : l < K) :
    8 * D * (harmonicSum W N j (((k : ℝ) - l) * α)).re ≤
      (if k=l then 24 * D * (P : ℝ) else 0) + P := by
  by_cases he : k = l
  · subst l
    simp only [sub_self, zero_mul, harmonicSum, ePhase_zero, mul_one, Complex.re_sum,
      Complex.ofReal_re, ite_true]
    linarith only [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg D : (0 : ℝ) ≤ D),
      Nat.cast_nonneg (α := ℝ) P]
  rw [ite_eq_right he, zero_add]
  apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : (0 : ℝ) ≤ 8 * D)).trans
  rcases lt_or_gt_of_ne he with h | h
  · rw [show ((k : ℝ) - l) * α = -(((l - k : ℕ) : ℝ) * α) by rw [Nat.cast_sub h.le]; ring,
      harmonicSum_neg, norm_star]
    exact hpair (l - k) (by omega) (by omega)
  · rw [← Nat.cast_sub h.le]
    exact hpair (k - l) (by omega) (by omega)

/-- A positive frequency with large weighted sum. -/
theorem harmonic_witness {N : ℕ} (hP : 0 < P) (hD : 0 < D)
    {W : ℕ → ℝ} (hw : ∀ n, 0 ≤ W n) (hW : ∑ n ∈ range N, W n ≤ 3 * P)
    (S : Finset ℕ) (hS : S ⊆ range N) (hm : (P : ℝ) ≤ D * ∑ n ∈ S, W n)
    (hj : ∀ n ∈ S, Near η (α * (n : ℝ) ^ j)) (hη : 512 * D * η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32 * D ∧ (P : ℝ) ≤ 8 * D * ‖harmonicSum W N j (k * α)‖ := by
  let K := 32 * D
  have hk : 16 * (K : ℝ) * η ≤ 1 := by unfold K; push_cast; linarith only [hη]
  have hlarge : 2 * (K : ℝ) ^ 2 * P ≤ 8 * D *
      ∑ n ∈ range N, W n * ‖shortKernel K (α * (n : ℝ) ^ j)‖^2 := by
    calc
      _ ≤ 2 * (K : ℝ) ^ 2 * (D * ∑ n ∈ S, W n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 8 * D * ∑ n ∈ S, W n * ((K : ℝ) ^ 2 / 4) := by rw [← sum_mul]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (shortKernel_large (hj n hn) hk) (hw n)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  by_contra! h
  rw [shortKernel_energy] at hlarge
  simp only [mul_sum] at hlarge
  have hsmall (k : ℕ) (hk : k ∈ range K) :
      (∑ l ∈ range K, 8 * D * (harmonicSum W N j (((k : ℝ) - l) * α)).re) ≤
      24 * D * (P : ℝ) + K * P := by
    refine (sum_le_sum fun l hl => pair_bound hW (fun m hm hm' => (h m hm hm').le)
      k (mem_range.mp hk) l (mem_range.mp hl)).trans ?_
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hk, sum_const, card_range, nsmul_eq_mul]
  have hh := hlarge.trans (sum_le_sum hsmall)
  rw [sum_const, card_range, nsmul_eq_mul] at hh
  unfold K at hh
  push_cast at hh
  linarith only [hh, show 0 < (D : ℝ) ^ 2 * P by positivity]

end Chowla.Sieve
