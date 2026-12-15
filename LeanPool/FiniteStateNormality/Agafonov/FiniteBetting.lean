/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NormalGambler

/-!
# Finite Betting
-/

@[expose] public section

namespace Agafonov.PositiveGambler
open scoped BigOperators
open Filter Topology
noncomputable section
variable {α : Type u} {Q : Type v} [Fintype α]

/-- A suffix envelope includes every possible first visit to the finite betting set.
The state space itself need not be finite. -/
def suffixEnvelope (G : PositiveGambler α Q) (s : Finset Q) : List α → ℝ
  | [] => 1
  | a :: u => G.suffixEnvelope s u + ∑ q ∈ s, G.capital q (a :: u)

theorem suffixEnvelope_pos (G : PositiveGambler α Q) (s : Finset Q) (u : List α) :
    0 < G.suffixEnvelope s u := by
  induction u with
  | nil => exact zero_lt_one
  | cons a u ih =>
    exact add_pos_of_pos_of_nonneg ih (Finset.sum_nonneg (fun q _ => le_of_lt (G.capital_pos q _)))

/-- Until a betting state is reached, every multiplier is one. At its first visit,
the remaining capital is one of the terms in the suffix envelope. -/
theorem capital_le_suffixEnvelope (G : PositiveGambler α Q) (s : Finset Q)
    (hneutral : ∀ q, q ∉ s → ∀ a, G.factor q a = 1) (q : Q) (u : List α) :
    G.capital q u ≤ G.suffixEnvelope s u := by
  classical
  induction u generalizing q with
  | nil => exact le_rfl
  | cons a u ih =>
    by_cases hq : q ∈ s
    · exact le_trans
        (Finset.single_le_sum (fun r _ => le_of_lt (G.capital_pos r (a :: u))) hq)
        (le_add_of_nonneg_left (le_of_lt (G.suffixEnvelope_pos s u)))
    · rw [capital, hneutral q hq a, one_mul]
      exact le_trans (ih (G.step q a))
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => le_of_lt (G.capital_pos r _))))

/-- Each suffix-start/state pair has mean capital one, so the envelope has only
linear average cost despite arbitrarily long excursions through neutral states. -/
theorem sum_suffixEnvelope (G : PositiveGambler α Q) (s : Finset Q) (n : ℕ) :
    (∑ w : Fin n → α, G.suffixEnvelope s (List.ofFn w)) =
      (Fintype.card α : ℝ)^n * (1 + (n : ℝ) * s.card) := by
  induction n with
  | zero => simp [suffixEnvelope]
  | succ n ih =>
    have hsplit : (∑ w : Fin (n + 1) → α, G.suffixEnvelope s (List.ofFn w)) =
        (Fintype.card α : ℝ) * (∑ w : Fin n → α, G.suffixEnvelope s (List.ofFn w)) +
        ∑ w : Fin (n + 1) → α, ∑ q ∈ s, G.capital q (List.ofFn w) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons,
        suffixEnvelope, Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]
    rw [hsplit, ih, Finset.sum_comm]
    simp only [sum_capital, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem sum_log_suffixEnvelope_le (G : PositiveGambler α Q) (s : Finset Q) (n : ℕ) :
    (∑ w : Fin n → α, Real.log (G.suffixEnvelope s (List.ofFn w))) ≤
      (Fintype.card α : ℝ)^n * Real.log (1 + (n : ℝ) * s.card) := by
  have ha : 0 < 1 + (n : ℝ) * s.card := by positivity
  have hsum : (∑ w : Fin n → α, G.suffixEnvelope s (List.ofFn w)) =
      (Fintype.card (Fin n → α) : ℝ) * (1 + (n : ℝ) * s.card) := by
    simpa using G.sum_suffixEnvelope s n
  simpa using sum_log_le_of_sum_eq
    (fun w : Fin n → α => G.suffixEnvelope s (List.ofFn w))
    (1 + (n : ℝ) * s.card) (fun _ => G.suffixEnvelope_pos s _) ha hsum

/-- A uniform logarithmic bound needs only the finitely many nonneutral states. -/
def finiteLogFactorBound (G : PositiveGambler α Q) (s : Finset Q) : ℝ :=
  ∑ q ∈ s, ∑ a, |Real.log (G.factor q a)|

theorem finiteLogFactorBound_nonneg (G : PositiveGambler α Q) (s : Finset Q) :
    0 ≤ G.finiteLogFactorBound s :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem abs_log_factor_le_finite (G : PositiveGambler α Q) (s : Finset Q)
    (hneutral : ∀ q, q ∉ s → ∀ a, G.factor q a = 1) (q : Q) (a : α) :
    |Real.log (G.factor q a)| ≤ G.finiteLogFactorBound s := by
  classical
  by_cases hq : q ∈ s
  · exact le_trans
      (Finset.single_le_sum (fun a _ => abs_nonneg (Real.log (G.factor q a))) (Finset.mem_univ a))
      (Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun a _ =>
        abs_nonneg (Real.log (G.factor r a)))) hq)
  · rw [hneutral q hq a, Real.log_one, abs_zero]
    exact G.finiteLogFactorBound_nonneg s

theorem log_capital_prefix_le_suffix_envelopes (G : PositiveGambler α Q) (s : Finset Q)
    (hneutral : ∀ q, q ∉ s → ∀ a, G.factor q a = 1)
    (q : Q) (x : ℕ → α) (n k : ℕ) :
    (k : ℝ) * Real.log (G.capital q (prefixList x n)) ≤
      (∑ i ∈ Finset.range n, Real.log (G.suffixEnvelope s (prefixList (fun j => x (i + j)) k))) +
        2 * (k : ℝ)^2 * G.finiteLogFactorBound s := by
  have h := mul_value_le_sum_sliding_add_boundary
    (fun n => Real.log (G.capital q (prefixList x n)))
    (G.finiteLogFactorBound s) (G.finiteLogFactorBound_nonneg s) (by simp [capital])
    (fun n j => G.log_capital_prefix_oscillation _ (G.abs_log_factor_le_finite s hneutral) q x n
      j) n k
  apply le_trans h
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [prefix_add, capital_append,
    Real.log_mul (ne_of_gt (G.capital_pos q _)) (ne_of_gt (G.capital_pos _ _))]
  simp only [add_sub_cancel_left]
  exact Real.log_le_log (G.capital_pos _ _) (G.capital_le_suffixEnvelope s hneutral _ _)


/-- The logarithmic cost of the linear-size envelope vanishes per input symbol. -/
theorem exists_log_linear_lt (c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ Real.log (1 + (k : ℝ) * c) < (k : ℝ) * ε := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim := hlog.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (1 + c)))
  simp only [add_zero] at hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  let k := max N 1
  have hk : 0 < k := by dsimp [k]; omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc1 : 0 < 1 + c := by linarith
  have hsmall := hN k (le_max_left _ _)
  have hupper : Real.log (1 + (k : ℝ) * c) ≤ Real.log (k : ℝ) + Real.log (1 + c) := by
    rw [← Real.log_mul hkR.ne' hc1.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  refine ⟨k, hk, ?_⟩
  have hsum : (Real.log (k : ℝ) + Real.log (1 + c)) / (k : ℝ) < ε := by
    simpa only [add_div] using hsmall
  have h := (div_lt_iff₀ hkR).mp hsum
  linarith

/-- Normal inputs prevent positive exponential growth even for an arbitrary state
space, provided all nonneutral betting states lie in a finite set. -/
theorem normal_no_exponential_growth_of_finite_betting {b : ℕ}
    (G : PositiveGambler (Fin b) Q) (s : Finset Q)
    (hneutral : ∀ q, q ∉ s → ∀ a, G.factor q a = 1) (hb : 0 < b) (q : Q)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital q (prefixList x n)) / (n : ℝ) < ε := by
  intro ε hε
  obtain ⟨k, hk, hloglt⟩ := exists_log_linear_lt (s.card : ℝ) (by positivity) ε hε
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let S : ℝ := ((b : ℝ)^k)⁻¹ *
    ∑ w : Fin k → Fin b, Real.log (G.suffixEnvelope s (List.ofFn w))
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hpow : 0 < (b : ℝ)^k := pow_pos hbR _
  have hS : S ≤ Real.log (1 + (k : ℝ) * s.card) := by
    have h := mul_le_mul_of_nonneg_left (G.sum_log_suffixEnvelope_le s k)
      (le_of_lt (inv_pos.mpr hpow))
    simpa [S, ← mul_assoc, hpow.ne'] using h
  let C : ℝ := 2 * (k : ℝ)^2 * G.finiteLogFactorBound s
  have hmean := hx.windowAverage_tendsto hb k (fun u => Real.log (G.suffixEnvelope s u))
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
    (G.log_capital_prefix_le_suffix_envelopes s hneutral q x n k) (le_of_lt hnR)
  have hscaled : (k : ℝ) * (Real.log (G.capital q (prefixList x n)) / (n : ℝ)) <
      (k : ℝ) * ε := by
    apply lt_of_le_of_lt _ hupper
    simpa [C, add_div, mul_div_assoc] using hbound
  nlinarith

end
end Agafonov.PositiveGambler
