/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGamblerRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform exponential loss from every initial state

For a full-support weighted-normal input, a finite-state fair gambler whose
factor table is nonneutral at every state has a uniform exponential-loss
estimate over all initial states.  The proof combines the weighted
Schnorr--Stimm dichotomy with the strongly-connected stationary log-rate
theorem.  This is the analytic uniformity lemma used in the boundary
counterexample construction (ADSD P06, Module II).
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators

namespace WeightedGambler

variable {b : ℕ} {Q : Type*} {α : LetterDistribution b}

open Classical in
/-- The same fair gambler with a specified initial state. -/
private def fromState (G : WeightedGambler α Q) (q : Q) :
    WeightedGambler α Q :=
  { G with start := q }

open Classical in
/-- Changing the designated initial state does not change the capital
function when it is evaluated at that designated state. -/
private theorem fromState_capital (G : WeightedGambler α Q) (q : Q)
    (w : List (Fin b)) :
    (fromState G q).capital (fromState G q).start w =
      G.capital q w := by
  change (fromState G q).capital q w = G.capital q w
  have hall : ∀ (x : Q) (v : List (Fin b)),
      (fromState G q).capital x v = G.capital x v := by
    intro x v
    induction v generalizing x with
    | nil => rfl
    | cons a v ih =>
        simp only [WeightedGambler.capital]
        exact congrArg (G.factor x a * ·) (ih (G.step x a))
  exact hall q w

open Classical in
/-- A zero capital prefix forces every longer capital prefix to remain zero. -/
private theorem capital_zero_monotone
    (G : WeightedGambler α Q) (U : ℕ → Fin b)
    {N L : ℕ} (hNL : N ≤ L)
    (hzero : G.capital G.start (prefixList U N) = 0) :
    G.capital G.start (prefixList U L) = 0 :=
  G.eventual_zero_of_zero_prefix U N hzero L hNL

open Classical in
/-- A positive eventually constant capital process is impossible when every
state has a nonneutral factor.  The recurrent closed component has positive
capital, so its restriction is positive; its stationary logarithmic rate is
strictly negative, contradicting eventual constancy. -/
private theorem not_eventuallyConstant_positive
    [Finite Q]
    (G : WeightedGambler α Q)
    (hα : α.FullSupport)
    (hnn : ∀ q, ∃ a, G.factor q a ≠ 1)
    (U : ℕ → Fin b) (hU : IsWeightedNormal α U)
    (hconst : G.EventuallyConstant U)
    (hpositive : ∀ n, 0 < G.capital G.start (prefixList U n)) :
    False := by
  let := Fintype.ofFinite Q
  obtain ⟨N, hN⟩ := hconst
  obtain ⟨s, hs⟩ :=
    G.machine.weightedNormal_reaches_closedState α hα hU
  let root := G.run G.start (prefixList U s)
  let H := G.restrict root
  let y : ℕ → Fin b := fun i => U (s + i)
  have hy : IsWeightedNormal α y :=
    (isWeightedNormal_shift_iff α U s).mpr hU
  have hM : ∀ q r, H.machine.Reaches q r :=
    G.restrict_stronglyConnected hs
  have hcap (n : ℕ) :
      0 < H.capital H.start (prefixList y n) := by
    have h := hpositive (s + n)
    rw [prefix_add, G.capital_append] at h
    simpa only [H, restrict_start_capital, root, y] using
      (mul_pos_iff_of_pos_left (hpositive s)).mp h
  have hHG : H.Positive := H.positive_of_survival hα hM hy hcap
  have hbad : ∃ q a, H.factor q a ≠ 1 := by
    obtain ⟨a, ha⟩ := hnn root
    exact ⟨H.start, a, ha⟩
  obtain ⟨L, hL, hrate⟩ :=
    H.negative_log_rate hα hM hHG hy hbad
  have hrateOriginal :
      Tendsto
        (fun n : ℕ =>
          Real.log (G.capital G.start (prefixList U n)) / n)
        atTop (𝓝 L) :=
    G.log_rate_of_tail U hpositive s (by
      simpa only [H, restrict_start_capital, root, y] using hrate)
  let C := G.capital G.start (prefixList U N)
  have hconstantRate :
      Tendsto
        (fun n : ℕ =>
          Real.log (G.capital G.start (prefixList U (n + N))) /
            (n + N : ℕ))
        atTop (𝓝 0) := by
    have hdenom :
        Tendsto (fun n : ℕ => (n + N : ℕ)) atTop atTop :=
      tendsto_add_atTop_nat N
    have hlog :
        Tendsto (fun n : ℕ => Real.log C / (n + N : ℕ))
          atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).comp hdenom
    apply hlog.congr'
    filter_upwards
      [Filter.Eventually.of_forall (fun n => hN (n + N) (by omega))]
      with n hn
    simp only [C, hn]
  have hshiftRate :
      Tendsto
        (fun n : ℕ =>
          Real.log (G.capital G.start (prefixList U (n + N))) /
            (n + N : ℕ))
        atTop (𝓝 L) :=
    hrateOriginal.comp (tendsto_add_atTop_nat N)
  exact (ne_of_lt hL) (tendsto_nhds_unique hshiftRate hconstantRate)

open Classical in
/-- A real exponential rate below one is exactly a power of two with
a negative linear exponent. -/
private theorem pow_eq_two_rpow
    (r c : ℝ) (hr : 0 < r)
    (hscale : c * Real.log 2 = -Real.log r)
    (L : ℕ) :
    r ^ L = Real.rpow 2 (-c * (L : ℝ)) := by
  have hlogr : Real.log r = -c * Real.log 2 := by
    linarith [hscale]
  calc
    r ^ L = (Real.exp (Real.log r)) ^ L := by
      rw [Real.exp_log hr]
    _ = Real.exp ((L : ℝ) * Real.log r) := by
      rw [Real.exp_natCast_mul]
    _ = Real.rpow 2 (-c * (L : ℝ)) := by
      change _ = (2 : ℝ) ^ (-c * (L : ℝ))
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [hlogr]
      ring

open Classical in
/-- For one initial state, the dichotomy gives either eventual ruin or
exponential loss.  The positive eventually-constant alternative is ruled
out by the preceding stationary-rate argument. -/
private theorem prefix_loss_from_state
    [Finite Q]
    (G : WeightedGambler α Q)
    (hα : α.FullSupport)
    (hnn : ∀ q, ∃ a, G.factor q a ≠ 1)
    (U : ℕ → Fin b) (hU : IsWeightedNormal α U)
    (q : Q) :
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ,
      ∀ L : ℕ, L0 ≤ L →
        G.capital q (prefixList U L) = 0 ∨
          G.capital q (prefixList U L) ≤
            Real.rpow 2 (-c * (L : ℝ)) := by
  let := Fintype.ofFinite Q
  let Gq := fromState G q
  rcases Gq.schnorr_stimm_dichotomy hα hU with hconstant | hexponential
  · obtain ⟨N, hN⟩ := hconstant
    by_cases hzero : Gq.capital Gq.start (prefixList U N) = 0
    · refine ⟨1, by norm_num, N, ?_⟩
      intro L hL
      have hz := capital_zero_monotone Gq U hL hzero
      have hz' : G.capital q (prefixList U L) = 0 := by
        simpa only [Gq, fromState_capital] using hz
      exact Or.inl hz'
    · have hpositiveN :
          0 < Gq.capital Gq.start (prefixList U N) :=
        lt_of_le_of_ne (Gq.capital_nonneg Gq.start _) (Ne.symm hzero)
      have hpositive (L : ℕ) :
          0 < Gq.capital Gq.start (prefixList U L) := by
        by_cases hLN : L ≤ N
        · by_contra hnot
          have hz : Gq.capital Gq.start (prefixList U L) = 0 :=
            le_antisymm (le_of_not_gt hnot)
              (Gq.capital_nonneg Gq.start _)
          have hzN :=
            Gq.eventual_zero_of_zero_prefix U L hz N hLN
          exact (ne_of_gt hpositiveN) hzN
        · have hNL : N ≤ L := by omega
          rw [hN L hNL]
          exact hpositiveN
      have hconstant' : Gq.EventuallyConstant U := ⟨N, hN⟩
      exact False.elim
        (not_eventuallyConstant_positive Gq hα hnn U hU hconstant' hpositive)
  · obtain ⟨r, hrpos, hrlt, N, hN⟩ := hexponential
    let c : ℝ := -Real.log r / Real.log 2
    have hlogr : Real.log r < 0 := Real.log_neg hrpos hrlt
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : 0 < c := by
      dsimp [c]
      exact div_pos (neg_pos.mpr hlogr) hlogtwo
    have hscale : c * Real.log 2 = -Real.log r := by
      dsimp [c]
      field_simp [ne_of_gt hlogtwo]
    have hpower (L : ℕ) :
        r ^ L = Real.rpow 2 (-c * (L : ℝ)) :=
      pow_eq_two_rpow r c hrpos hscale L
    refine ⟨c, hc, N, ?_⟩
    intro L hL
    have hbound : G.capital q (prefixList U L) ≤ r ^ L := by
      have h := hN L hL
      simpa only [Gq, fromState_capital] using h
    exact Or.inr (hbound.trans_eq (hpower L))

end WeightedGambler

open Classical in
/-- A single exponential rate and threshold work for every initial state
of a finite gambler.  For each state the weighted Schnorr--Stimm
dichotomy gives exponential loss or eventual constancy; the latter is
either eventual ruin or contradicts the negative stationary log rate.
Taking a finite minimum of the positive rates and a finite maximum of
the thresholds makes the estimate uniform. -/
theorem uniform_prefix_loss_of_nonneutral
    {b : ℕ} {Q : Type*} [Finite Q]
    (α : LetterDistribution b) (hα : α.FullSupport)
    (G : WeightedGambler α Q)
    (hnn : ∀ q, ∃ a, G.factor q a ≠ 1)
    (U : ℕ → Fin b) (hU : IsWeightedNormal α U) :
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ,
      ∀ q : Q, ∀ L : ℕ, L0 ≤ L →
        G.capital q (prefixList U L) = 0 ∨
          G.capital q (prefixList U L) ≤
            Real.rpow 2 (-c * (L : ℝ)) := by
  classical
  let := Fintype.ofFinite Q
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro q
    exact (hQ.false q).elim
  · let : Nonempty Q := hQ
    choose cq hcq Nq hNq using
      fun q : Q => WeightedGambler.prefix_loss_from_state G hα hnn U hU q
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty cq
    let L0 : ℕ := Finset.univ.sup' Finset.univ_nonempty Nq
    have hc : 0 < c := by
      dsimp [c]
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).2
        (fun q _ => hcq q)
    refine ⟨c, hc, L0, ?_⟩
    intro q L hL
    have hcle : c ≤ cq q := by
      dsimp [c]
      exact Finset.inf'_le cq (Finset.mem_univ q)
    have hNle : Nq q ≤ L0 := by
      dsimp [L0]
      exact Finset.le_sup' Nq (Finset.mem_univ q)
    rcases hNq q L (le_trans hNle hL) with hzero | hbound
    · exact Or.inl hzero
    · have hLreal : 0 ≤ (L : ℝ) := by positivity
      have hprod : 0 ≤ (cq q - c) * (L : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hcle) hLreal
      have hexp : -cq q * (L : ℝ) ≤ -c * (L : ℝ) := by
        nlinarith
      exact Or.inr (le_trans hbound
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp))

end Agafonov
