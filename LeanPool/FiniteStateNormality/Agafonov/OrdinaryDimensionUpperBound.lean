/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockGamblerRealization

/-!
# Ordinary Dimension Upper Bound
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- Least reference-letter probability on a nonempty alphabet. -/
def LetterDistribution.minimumProbability {b : ℕ} (α : LetterDistribution b)
    (hb : 0 < b) : ℝ :=
  α.prob (Classical.choose (Finset.exists_min_image Finset.univ α.prob
    ⟨⟨0, hb⟩, Finset.mem_univ _⟩))

theorem LetterDistribution.minimumProbability_le {b : ℕ} (α : LetterDistribution b)
    (hb : 0 < b) (a : Fin b) : α.minimumProbability hb ≤ α.prob a := by
  exact (Classical.choose_spec (Finset.exists_min_image Finset.univ α.prob
    ⟨⟨0, hb⟩, Finset.mem_univ _⟩)).2 a (Finset.mem_univ a)

theorem LetterDistribution.minimumProbability_pos {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (hb : 0 < b) : 0 < α.minimumProbability hb :=
  hα _

theorem LetterDistribution.minimumProbability_lt_one {b : ℕ} (α : LetterDistribution b)
    (hb : 2 ≤ b) : α.minimumProbability (by omega) < 1 := by
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    α.minimumProbability_le (by omega) a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    α.sum_eq_one] at hsum
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  by_contra h
  have hp : 1 ≤ α.minimumProbability (by omega) := le_of_not_gt h
  nlinarith

/-- Maximum per-letter base-two source information, log₂(1/min α). -/
def LetterDistribution.maxLetterInformation {b : ℕ} (α : LetterDistribution b)
    (hb : 0 < b) : ℝ := Real.log (1 / α.minimumProbability hb) / Real.log 2

theorem LetterDistribution.maxLetterInformation_pos {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (hb : 2 ≤ b) :
    0 < α.maxLetterInformation (by omega) := by
  apply div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
  exact (lt_div_iff₀ (α.minimumProbability_pos hα (by omega))).mpr
    (by simpa using α.minimumProbability_lt_one hb)

theorem LetterDistribution.maxLetterInformation_bound {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (hb : 0 < b) (a : Fin b) :
    -(α.maxLetterInformation hb * Real.log 2) ≤ Real.log (α.prob a) := by
  rw [LetterDistribution.maxLetterInformation, div_mul_cancel₀ _
    (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))), one_div, Real.log_inv, neg_neg]
  exact Real.log_le_log (α.minimumProbability_pos hα hb) (α.minimumProbability_le hb a)

/-- A letterwise logarithmic lower bound accumulates along every word. -/
theorem LetterDistribution.log_wordMass_lower_bound {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (c : ℝ)
    (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (w : List (Fin b)) :
    -(c * (w.length : ℝ) * Real.log 2) ≤ Real.log (α.wordMass w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [LetterDistribution.wordMass_cons,
      Real.log_mul (ne_of_gt (hα a)) (ne_of_gt (α.wordMass_pos hα w))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hc a]

/-- The same aligned witnesses give ordinary gale success when their capital
rate strictly exceeds the largest possible source-mass penalty. -/
theorem WeightedGambler.galeSucceeds_of_aligned_log_rate
    {b : ℕ} {α : LetterDistribution b} {Q : Type*} (G : WeightedGambler α Q)
    (hα : α.FullSupport) (hG : G.Positive) (x : ℕ → Fin b)
    {c s r : ℝ} (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs : s ≤ 1) (hmargin : (1 - s) * c < r)
    {k : ℕ} (hk : 0 < k)
    (hf : ∃ᶠ n in atTop, r <
      Real.log (G.capital G.start (prefixList x ((n + 1) * k))) /
        ((((n + 1) * k : ℕ) : ℝ) * Real.log 2)) : G.GaleSucceeds s x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < (r - (1-s)*c) * Real.log 2 := mul_pos (sub_pos.mpr hmargin) hlog2
  intro M N
  obtain ⟨L, hL⟩ := exists_nat_gt (M / ((r - (1-s)*c) * Real.log 2))
  obtain ⟨n, hn, hv⟩ := frequently_atTop.mp hf (max N L)
  have hlen : n ≤ (n+1)*k :=
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n+1) hk)
  have hN : N ≤ (n+1)*k := (le_max_left N L).trans (hn.trans hlen)
  have hLN : (L : ℝ) ≤ (((n+1)*k : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right N L).trans (hn.trans hlen)
  have hM : M < (((n+1)*k : ℕ) : ℝ) * ((r - (1-s)*c) * Real.log 2) :=
    (div_lt_iff₀ hδ).mp (hL.trans_le hLN)
  have hden : (0 : ℝ) < (((n+1)*k : ℕ) : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) hk) hlog2
  have hcap := (lt_div_iff₀ hden).mp hv
  have hmass := α.log_wordMass_lower_bound hα c hc (prefixList x ((n+1)*k))
  have hmass' := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hs)
  have hgpos : 0 < G.galeValue s G.start (prefixList x ((n+1)*k)) :=
    mul_pos (Real.rpow_pos_of_pos (α.wordMass_pos hα _) _) (G.capital_pos hG _ _)
  have hglog : Real.log (G.galeValue s G.start (prefixList x ((n+1)*k))) =
      (1-s) * Real.log (α.wordMass (prefixList x ((n+1)*k))) +
        Real.log (G.capital G.start (prefixList x ((n+1)*k))) := by
    rw [WeightedGambler.galeValue,
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (α.wordMass_pos hα _) _))
        (ne_of_gt (G.capital_pos hG _ _)), Real.log_rpow (α.wordMass_pos hα _)]
  refine ⟨(n+1)*k, hN, ?_⟩
  have hlarge : M < Real.log (G.galeValue s G.start (prefixList x ((n+1)*k))) := by
    have hlength : (prefixList x ((n+1)*k)).length = (n+1)*k := by simp [prefixList]
    rw [hlength] at hmass'
    rw [hglog]
    nlinarith [hmass']
  have he := Real.add_one_le_exp (Real.log (G.galeValue s G.start (prefixList x ((n+1)*k))))
  rw [Real.exp_log hgpos] at he
  linarith

/-- A fixed positive rational gambler succeeds at every specified exponent
whose source-mass penalty is strictly below the chosen divergence rate. -/
theorem exists_finiteState_gale_success_of_lt_upperDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (c s r : ℝ) (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs : s ≤ 1) (hr : 0 < r) (h : ENNReal.ofReal r < upperDivergence x α)
    (hmargin : (1 - s) * c < r) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ G.GaleSucceeds s x := by
  obtain ⟨Q, inst, G, hG, hrat, k, hk, hf⟩ :=
    exists_finiteState_block_log_rate_of_lt_upperDivergence α hα x r hr.le h
  exact ⟨Q, inst, G, hG, hrat,
    G.galeSucceeds_of_aligned_log_rate hα hG x hc hs hmargin hk hf⟩

theorem finiteStateDimension_le_of_lt_upperDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (c s r : ℝ) (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : 0 < r)
    (h : ENNReal.ofReal r < upperDivergence x α) (hmargin : (1 - s) * c < r) :
    finiteStateDimension α x ≤ s := by
  obtain ⟨Q, inst, G, _, hrat, hsucc⟩ :=
    exists_finiteState_gale_success_of_lt_upperDivergence α hα x c s r hc hs1 hr h hmargin
  exact finiteStateDimension_le_of_mem ⟨hs0, Q, inst, G, hrat, hsucc⟩

/-- The minimum-probability bound gives a single positive rational witness. -/
theorem exists_finiteState_gale_success_of_minimumProbability {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (s r : ℝ) (hs1 : s ≤ 1) (hr : 0 < r)
    (h : ENNReal.ofReal r < upperDivergence x α)
    (hmargin : (1 - s) * α.maxLetterInformation (by omega) < r) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ G.GaleSucceeds s x :=
  exists_finiteState_gale_success_of_lt_upperDivergence α hα x _ s r
    (α.maxLetterInformation_bound hα (by omega)) hs1 hr h hmargin

/-- Minimum-probability specialization of the ordinary dimension bridge. -/
theorem finiteStateDimension_le_of_minimumProbability {b : ℕ}
    (hb : 2 ≤ b) (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : 0 < r)
    (h : ENNReal.ofReal r < upperDivergence x α)
    (hmargin : (1 - s) * α.maxLetterInformation (by omega) < r) :
    finiteStateDimension α x ≤ s :=
  finiteStateDimension_le_of_lt_upperDivergence α hα x _ s r
    (α.maxLetterInformation_bound hα (by omega)) hs0 hs1 hr h hmargin

end
end Agafonov
