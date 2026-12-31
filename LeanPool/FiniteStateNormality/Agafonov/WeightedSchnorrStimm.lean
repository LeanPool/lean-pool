/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGamblerRate
public import LeanPool.FiniteStateNormality.Agafonov.WeightedGamblingConverse
public import LeanPool.FiniteStateNormality.Agafonov.RationalWeightedGambler

/-! Full-support weighted Schnorr--Stimm: arbitrary nonnegative real multipliers on
normal inputs, and strictly positive rational wagers witnessing nonnormality. -/

@[expose] public section


namespace Agafonov
open Filter Topology
noncomputable section

/-- The nonnormal witness has rational wagers, even when the reference law is irrational.
Rational approximation keeps a fixed positive exponential margin.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Theorem III.1(1) (part). -/
theorem exists_rational_weighted_exponential_gain {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (hx : ¬ IsWeightedNormal α x) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ G.FrequentExponentialGain x := by
  obtain ⟨Q, hQ, G, hG, η, hη, hgain⟩ := exists_weighted_positive_log_gain α hα x hx
  obtain ⟨H, hH, hr, hstart, _, happrox⟩ :=
    G.exists_rational_log_approximation hα hG (η / 2) (by positivity)
  refine ⟨Q, hQ, H, hH, hr, Real.exp (η / 2), ?_, fun N => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (show 0 < η / 2 by positivity)
  · obtain ⟨n, hn, hlog⟩ := hgain N
    refine ⟨n, hn, ?_⟩
    have ha := happrox G.start (prefixList x n)
    simp only [prefix_length] at ha
    have hh : η / 2 * n ≤ Real.log (H.capital H.start (prefixList x n)) := by
      rw [hstart]
      linarith
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (H.capital_pos hH _ _), mul_comm, Real.exp_natCast_mul] at he
    exact he

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Both sides of the normal-input dichotomy give eventual boundedness. -/
theorem eventually_bounded_of_dichotomy (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (h : G.EventuallyConstant x ∨ G.ExponentialLoss x) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → G.capital G.start (prefixList x n) ≤ C := by
  rcases h with ⟨N, hN⟩ | ⟨r, hr, hr1, N, hN⟩
  · exact ⟨G.capital G.start (prefixList x N), N, fun n hn => (hN n hn).le⟩
  · exact ⟨1, N, fun n hn => (hN n hn).trans (pow_le_one₀ hr.le hr1.le)⟩

/-- Infinitely-often exponential gain is incompatible with either normal-input alternative. -/
theorem not_frequentExponentialGain_of_dichotomy (G : WeightedGambler α Q)
    (x : ℕ → Fin b) (h : G.EventuallyConstant x ∨ G.ExponentialLoss x) :
    ¬ G.FrequentExponentialGain x := by
  obtain ⟨C, N, hN⟩ := G.eventually_bounded_of_dichotomy x h
  rintro ⟨r, hr, hg⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop C))
  obtain ⟨n, hn, hgain⟩ := hg (max N M)
  exact (not_lt_of_ge ((hN n (by omega)).trans' hgain)) (hM n (by omega))

end WeightedGambler

/-- Full-support normality is characterized by absence of infinitely-often exponential
success among the source's rational, nonnegative finite-state wagers. -/
theorem weighted_schnorr_stimm_iff {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔
      ∀ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
        G.RationalWagers → ¬ G.FrequentExponentialGain x := by
  constructor
  · intro hx Q hQ G _
    exact G.not_frequentExponentialGain_of_dichotomy x (G.schnorr_stimm_dichotomy hα hx)
  · intro h
    by_contra hx
    obtain ⟨Q, hQ, G, _, hr, hg⟩ := exists_rational_weighted_exponential_gain α hα x hx
    exact h Q hQ G hr hg

end
end Agafonov
