/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockCapitalScore
public import LeanPool.FiniteStateNormality.Agafonov.DivergenceRationalScore

/-!
# Block Gambler Realization
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- For each rate strictly below upper divergence, a single positive rational
finite-state gambler attains that rate at infinitely many aligned input prefixes. The same
finite state space and wagers work for all the witnesses. -/
theorem exists_finiteState_block_log_rate_of_lt_upperDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 ≤ r) (h : ENNReal.ofReal r < upperDivergence x α) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ ∃ k : ℕ, 0 < k ∧
        ∃ᶠ n in atTop, r <
          Real.log (G.capital G.start (prefixList x ((n+1)*k))) /
            ((((n+1)*k : ℕ) : ℝ) * Real.log 2) := by
  obtain ⟨k, hk, β, hβ, hrat, hf⟩ :=
    exists_rational_block_score_of_lt_upperDivergence α hα x r hr h
  let G := blockLawGambler α hα hk β hβ
  refine ⟨BlockPrefixState b k, inferInstance, G,
    blockLawGambler_positive α hα hk β hβ,
    blockLawGambler_rational α hα hk β hβ hrat, k, hk, ?_⟩
  exact hf.mono (fun n hn => by
    change r < Real.log ((blockLawGambler α hα hk β hβ).capital
      (blockPrefixStart hk) (prefixList x ((n+1)*k))) / _
    rw [blockLawGambler_log_capital_rate]
    exact hn)


/-- A positive aligned logarithmic rate gives the existing exponential-gain
predicate on actual letter prefixes, not just a winning block distribution. -/
theorem WeightedGambler.frequentExponentialGain_of_aligned_log_rate
    {b : ℕ} {α : LetterDistribution b} {Q : Type*} (G : WeightedGambler α Q)
    (hG : G.Positive) (x : ℕ → Fin b) {k : ℕ} (hk : 0 < k)
    {r : ℝ} (hr : 0 < r)
    (hf : ∃ᶠ n in atTop, r <
      Real.log (G.capital G.start (prefixList x ((n + 1) * k))) /
        ((((n + 1) * k : ℕ) : ℝ) * Real.log 2)) : G.FrequentExponentialGain x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (r * Real.log 2), ?_, fun N => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (mul_pos hr hlog2)
  · obtain ⟨n, hn, hv⟩ := frequently_atTop.mp hf N
    refine ⟨(n+1)*k, ?_, ?_⟩
    · exact hn.trans ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n+1) hk))
    · have hden : (0 : ℝ) < (((n+1)*k : ℕ) : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) hk) hlog2
      have he := Real.exp_lt_exp.mpr ((lt_div_iff₀ hden).mp hv)
      have hp : r * ((((n+1)*k : ℕ) : ℝ) * Real.log 2) =
          ((((n+1)*k : ℕ) : ℝ) * (r * Real.log 2)) := by ring
      rw [hp, Real.exp_natCast_mul, Real.exp_log (G.capital_pos hG _ _)] at he
      exact he.le

/-- Quantitative divergence yields an actual positive rational finite-state
exponential winner, with no theorem-equivalent realization hypothesis. -/
theorem exists_finiteState_exponential_gain_of_lt_upperDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 < r) (h : ENNReal.ofReal r < upperDivergence x α) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ G.FrequentExponentialGain x := by
  obtain ⟨Q, inst, G, hG, hrat, k, hk, hf⟩ :=
    exists_finiteState_block_log_rate_of_lt_upperDivergence α hα x r hr.le h
  exact ⟨Q, inst, G, hG, hrat,
    G.frequentExponentialGain_of_aligned_log_rate hG x hk hr hf⟩

end
end Agafonov
