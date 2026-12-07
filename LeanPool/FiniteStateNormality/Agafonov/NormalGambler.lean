/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler
public import LeanPool.FiniteStateNormality.Agafonov.Stream
public import LeanPool.FiniteStateNormality.Agafonov.WindowAverages
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Normal Gambler
-/

@[expose] public section

namespace Agafonov
open scoped BigOperators
open Filter Topology

/-- The sum of all sliding increments can equally be read at the two boundaries. -/
theorem sum_sliding_difference (A : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range n, (A (i + k) - A i)) =
      ∑ j ∈ Finset.range k, (A (n + j) - A j) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_add A k n
  have h₂ := Finset.sum_range_add A n k
  have h₃ : (∑ i ∈ Finset.range n, A (k + i)) =
      ∑ i ∈ Finset.range n, A (i + k) := by simp [Nat.add_comm]
  rw [h₃, Nat.add_comm k n] at h₁
  linarith

/-- A uniform local oscillation bound controls both boundaries of a sliding sum. -/
theorem mul_value_le_sum_sliding_add_boundary (A : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hzero : A 0 = 0) (hosc : ∀ n j, |A (n + j) - A n| ≤ (j : ℝ) * L)
    (n k : ℕ) :
    (k : ℝ) * A n ≤
      (∑ i ∈ Finset.range n, (A (i + k) - A i)) + 2 * (k : ℝ)^2 * L := by
  rw [sum_sliding_difference]
  have hj (j : ℕ) (hj : j ∈ Finset.range k) :
      A n - 2 * (k : ℝ) * L ≤ A (n + j) - A j := by
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
    have hn := (abs_le.mp (hosc n j)).1
    have h0 := (abs_le.mp (hosc 0 j)).2
    simp only [Nat.zero_add, hzero, sub_zero] at h0
    nlinarith [mul_le_mul_of_nonneg_right hjk hL]
  have hsum := Finset.sum_le_sum (fun j h => hj j h)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  nlinarith

namespace PositiveGambler
variable {α : Type u} {Q : Type v} [Fintype α]

/-- A per-symbol logarithmic bound yields a bound for every finite capital multiplier. -/
theorem abs_log_capital_le (G : PositiveGambler α Q) (L : ℝ)
    (hL : ∀ q a, |Real.log (G.factor q a)| ≤ L) (q : Q) (u : List α) :
    |Real.log (G.capital q u)| ≤ (u.length : ℝ) * L := by
  induction u generalizing q with
  | nil => simp [capital]
  | cons a u ih =>
    rw [capital, Real.log_mul (ne_of_gt (G.factor_pos q a))
      (ne_of_gt (G.capital_pos (G.step q a) u))]
    have h := le_trans (abs_add_le _ _) (add_le_add (hL q a) (ih (G.step q a)))
    simpa [List.length_cons, Nat.cast_add, add_mul, add_comm] using h

/-- Prefix log capital has bounded oscillation over each finite time interval. -/
theorem log_capital_prefix_oscillation (G : PositiveGambler α Q) (L : ℝ)
    (hL : ∀ q a, |Real.log (G.factor q a)| ≤ L) (q : Q) (x : ℕ → α) (n k : ℕ) :
    |Real.log (G.capital q (prefixList x (n + k))) -
      Real.log (G.capital q (prefixList x n))| ≤ (k : ℝ) * L := by
  rw [prefix_add, capital_append, Real.log_mul (ne_of_gt (G.capital_pos q _))
    (ne_of_gt (G.capital_pos _ _)), add_sub_cancel_left]
  simpa using G.abs_log_capital_le L hL (G.run q (prefixList x n))
    (prefixList (fun i => x (n + i)) k)

/-- An explicit finite bound on the absolute logarithms of all transition multipliers. -/
noncomputable def logFactorBound [Fintype Q] (G : PositiveGambler α Q) : ℝ :=
  ∑ q, ∑ a, |Real.log (G.factor q a)|

theorem logFactorBound_nonneg [Fintype Q] (G : PositiveGambler α Q) :
    0 ≤ G.logFactorBound :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem abs_log_factor_le [Fintype Q] (G : PositiveGambler α Q) (q : Q) (a : α) :
    |Real.log (G.factor q a)| ≤ G.logFactorBound := by
  calc
    |Real.log (G.factor q a)| ≤ ∑ a, |Real.log (G.factor q a)| :=
      Finset.single_le_sum (f := fun a : α => |Real.log (G.factor q a)|)
        (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    _ ≤ G.logFactorBound := by
      unfold logFactorBound
      exact Finset.single_le_sum
        (fun r _ => Finset.sum_nonneg (fun a _ => abs_nonneg (Real.log (G.factor r a))))
        (Finset.mem_univ q)

/-- Overlapping log envelopes bound prefix log capital, up to a fixed boundary term. -/
theorem log_capital_prefix_le_window_envelopes [Fintype Q] (G : PositiveGambler α Q)
    (q : Q) (x : ℕ → α) (n k : ℕ) :
    (k : ℝ) * Real.log (G.capital q (prefixList x n)) ≤
      (∑ i ∈ Finset.range n, Real.log (G.envelope (prefixList (fun j => x (i + j)) k))) +
        2 * (k : ℝ)^2 * G.logFactorBound := by
  have h := mul_value_le_sum_sliding_add_boundary
    (fun n => Real.log (G.capital q (prefixList x n)))
    G.logFactorBound G.logFactorBound_nonneg (by simp [capital])
    (fun n j => G.log_capital_prefix_oscillation _ G.abs_log_factor_le q x n j) n k
  apply le_trans h
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [prefix_add, capital_append,
    Real.log_mul (ne_of_gt (G.capital_pos q _)) (ne_of_gt (G.capital_pos _ _))]
  simp only [add_sub_cancel_left]
  exact Real.log_le_log (G.capital_pos _ _) (G.capital_le_envelope _ _)

/-- Every normal input prevents positive asymptotic exponential capital growth.
This is pointwise for each normal stream, not an almost-everywhere statement. -/
theorem normal_no_exponential_growth {b : ℕ} [Finite Q]
    (G : PositiveGambler (Fin b) Q) (hb : 0 < b) (q : Q)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital q (prefixList x n)) / (n : ℝ) < ε := by
  let := Fintype.ofFinite Q
  intro ε hε
  have hQ : (1 : ℝ) ≤ Fintype.card Q := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨G.start⟩
  have hlog : 0 ≤ Real.log (Fintype.card Q) := Real.log_nonneg hQ
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log (Fintype.card Q) + 1) / ε)
  have hkR : 0 < (k : ℝ) :=
    lt_trans (div_pos (by linarith) hε) hk
  have hloglt : Real.log (Fintype.card Q) < (k : ℝ) * ε := by
    have h := (div_lt_iff₀ hε).mp hk
    linarith
  let S : ℝ := ((b : ℝ)^k)⁻¹ *
    ∑ w : Fin k → Fin b, Real.log (G.envelope (List.ofFn w))
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hpow : 0 < (b : ℝ)^k := pow_pos hbR _
  have hS : S ≤ Real.log (Fintype.card Q) := by
    have h := mul_le_mul_of_nonneg_left (G.sum_log_envelope_le k)
      (le_of_lt (inv_pos.mpr hpow))
    simpa [S, ← mul_assoc, hpow.ne'] using h
  let C : ℝ := 2 * (k : ℝ)^2 * G.logFactorBound
  have hmean := hx.windowAverage_tendsto hb k (fun u => Real.log (G.envelope u))
  have hlim := hmean.add (tendsto_const_div_atTop_nhds_zero_nat C)
  simp only [add_zero] at hlim
  have hev := hlim.eventually (gt_mem_nhds (lt_of_le_of_lt hS hloglt))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hupper := hN n hnN
  have hbound := div_le_div_of_nonneg_right
    (G.log_capital_prefix_le_window_envelopes q x n k) (le_of_lt hnR)
  have hscaled : (k : ℝ) * (Real.log (G.capital q (prefixList x n)) / (n : ℝ)) <
      (k : ℝ) * ε := by
    apply lt_of_le_of_lt _ hupper
    simpa [C, add_div, mul_div_assoc] using hbound
  nlinarith

end PositiveGambler
end Agafonov
