/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.StateDecay
public import LeanPool.FiniteStateNormality.Agafonov.FiniteOutput

/-!
# Strong Positive
-/

@[expose] public section

namespace Agafonov.PositiveGambler
open scoped BigOperators
noncomputable section
variable {b : ℕ} {Q : Type u} [Finite Q]

open Classical in
/-- A recurrent nonneutral state forces negative total log growth on a normal input. -/
theorem negative_log_rate_of_infinite_nonneutral (G : PositiveGambler (Fin b) Q)
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x) (q₀ : Q)
    (hbad : ∃ a : Fin b, G.factor q₀ a ≠ 1)
    (hI : (G.visitSelector q₀).InfiniteOutput x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) < -ρ := by
  let := Fintype.ofFinite Q
  obtain ⟨δ, hδ, N₀, hN₀⟩ := G.stateContribution_negative_rate hb q₀ x hx hI hbad
  let C : ℝ := Fintype.card Q
  let ε : ℝ := δ / (2 * (C + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 2 * (C + 1) := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεeq : ε * (2 * (C + 1)) = δ := div_mul_cancel₀ _ (ne_of_gt hden)
  have hCε : C * ε < δ / 2 := by nlinarith
  choose N hN using fun q : Q => G.stateContribution_no_exponential_growth (by omega) q x hx ε hε
  refine ⟨δ / 2, by positivity, N₀ + ∑ q, N q, fun n hn => ?_⟩
  have hq (q : Q) : G.stateContribution q x n / (n : ℝ) < ε := by
    apply hN q n
    have hle : N q ≤ ∑ q, N q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  have hq₀ := hN₀ n (by omega)
  have hcompare (q : Q) : G.stateContribution q x n / (n : ℝ) ≤
      ε + (if q = q₀ then -δ - ε else 0) := by
    by_cases he : q = q₀
    · subst q
      simpa using le_of_lt hq₀
    · simpa only [he, ↓reduceIte, add_zero] using le_of_lt (hq q)
  have hs := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset Q)) => hcompare q)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  rw [G.log_rate_eq_sum_state_rates]
  change (∑ q, G.stateContribution q x n / (n : ℝ)) ≤ C * ε + (-δ - ε) at hs
  nlinarith

omit [Finite Q] in
open Classical in
/-- Turn a negative normalized log-rate bound into the paper's eventual r^n bound. -/
theorem eventual_exp_bound_of_negative_log_rate (G : PositiveGambler (Fin b) Q)
    (x : ℕ → Fin b)
    (h : ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) < -ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) ≤ r ^ n := by
  obtain ⟨ρ, hρ, N, hN⟩ := h
  refine ⟨Real.exp (-ρ), Real.exp_pos _, ?_, max N 1, fun n hn => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (show -ρ < 0 by linarith)
  · have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hl := (div_lt_iff₀ hnR).mp (hN n hnN)
    have he := Real.exp_lt_exp.mpr hl
    have hpow : Real.exp (-ρ * (n : ℝ)) = (Real.exp (-ρ)) ^ n := by
      rw [mul_comm, Real.exp_natCast_mul]
    rw [Real.exp_log (G.capital_pos G.start _), hpow] at he
    exact le_of_lt he

open Classical in
/-- If all nonneutral states are visited only finitely often, capital eventually stops changing. -/
theorem eventual_constant_of_no_infinite_nonneutral (G : PositiveGambler (Fin b) Q)
    (x : ℕ → Fin b)
    (hno : ∀ q : Q, (∃ a : Fin b, G.factor q a ≠ 1) →
      ¬ (G.visitSelector q).InfiniteOutput x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) = G.capital G.start (prefixList x (n + 1)) := by
  let := Fintype.ofFinite Q
  have hstate (q : Q) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.run G.start (prefixList x n) = q → ∀ a : Fin b, G.factor q a = 1 := by
    by_cases hbad : ∃ a : Fin b, G.factor q a ≠ 1
    · obtain ⟨N, hN⟩ := (G.visitSelector q).eventually_not_keep_of_not_infiniteOutput x (hno q hbad)
      refine ⟨N, fun n hn he a => ?_⟩
      have hfalse := hN n hn
      have htrue : (G.visitSelector q).keep
          ((G.visitSelector q).run (G.visitSelector q).start (prefixList x n)) = true := by
        change decide ((G.visitSelector q).run G.start (prefixList x n) = q) = true
        rw [G.visitSelector_run, he]
        simp
      have hcontra : false = true := hfalse.symm.trans htrue
      cases hcontra
    · refine ⟨0, fun n _ _ a => ?_⟩
      by_contra ha
      exact hbad ⟨a, ha⟩
  choose N hN using hstate
  refine ⟨∑ q, N q, fun n hn => ?_⟩
  let q := G.run G.start (prefixList x n)
  have hqn : N q ≤ n := le_trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)) hn
  have hf := hN q n hqn rfl (x n)
  rw [prefix_add, capital_append]
  have ht : prefixList (fun i => x (n + i)) 1 = [x n] := by simp [prefixList]
  rw [ht, capital, capital]
  change G.capital G.start (prefixList x n) =
    G.capital G.start (prefixList x n) * (G.factor q (x n) * 1)
  rw [hf]
  simp

open Classical in
/-- Schnorr–Stimm's strong dichotomy for strictly positive fair multipliers.
The nonnegative/zero-capital extension is proved separately in SchnorrStimm. -/
theorem positive_schnorr_stimm_dichotomy (G : PositiveGambler (Fin b) Q)
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) = G.capital G.start (prefixList x (n + 1))) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) ≤ r ^ n) := by
  by_cases hex : ∃ q : Q, (∃ a : Fin b, G.factor q a ≠ 1) ∧
      (G.visitSelector q).InfiniteOutput x
  · obtain ⟨q, hbad, hI⟩ := hex
    exact Or.inr (G.eventual_exp_bound_of_negative_log_rate x
      (G.negative_log_rate_of_infinite_nonneutral hb x hx q hbad hI))
  · exact Or.inl (G.eventual_constant_of_no_infinite_nonneutral x
      (fun q hbad hI => hex ⟨q, hbad, hI⟩))

end
end Agafonov.PositiveGambler
