/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundarySchedule
public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryGamblerCode
public import LeanPool.FiniteStateNormality.Agafonov.ADSDNonneutralUniformLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Stage bounds for the boundary counterexample

Two estimates on the capital of a bounded boundary code, used to choose the
stage lengths of the diagonal schedule (ADSD P06 boundary counterexample,
design r11 Module III). On a supported-normal block the capital of every
code decays exponentially, uniformly over the starting state (restriction to
the supported alphabet identifies the three-letter and two-letter capitals,
then `uniform_prefix_loss_of_nonneutral` applies). On any word the capital is
at most `factorBound ^ length`.

Reference: Huang, Lutz, Mayordomo and Stull, *Asymptotic divergences and
strong dichotomy*, IEEE Transactions on Information Theory (2021).
-/

@[expose] public section



namespace Agafonov

open Filter Topology
open scoped BigOperators


/-- The supported-prefix loss estimate for one code, uniformly over
all starting states. Restriction to the supported alphabet identifies
the two capital processes, after which the full-support loss theorem
applies to the two-letter gambler. -/
theorem adsdBoundaryCode_uniform_support_loss
    (C : ADSDBoundaryGamblerCode)
    (U : ℕ → Fin 2)
    (hU : IsWeightedNormal adsdBoundaryAlpha2 U) :
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ,
      ∀ s : Fin C.states, ∀ L : ℕ, L0 ≤ L →
        C.toThreeGambler.capital s
          ((prefixList U L).map adsdBoundaryEmbed) = 0 ∨
        C.toThreeGambler.capital s
          ((prefixList U L).map adsdBoundaryEmbed) ≤
            Real.rpow 2 (-c * (L : ℝ)) := by
  have hmap (s : Fin C.states) (w : List (Fin 2)) :
      C.toThreeGambler.capital s (w.map adsdBoundaryEmbed) =
        C.toGambler.capital s w := by
    induction w generalizing s with
    | nil =>
        rfl
    | cons a w ih =>
        have hfactor :
            C.toThreeGambler.factor s (adsdBoundaryEmbed a) =
              C.toGambler.factor s a := by
          fin_cases a <;> rfl
        have hstep :
            C.toThreeGambler.step s (adsdBoundaryEmbed a) =
              C.toGambler.step s a := by
          fin_cases a <;> rfl
        change
          C.toThreeGambler.factor s (adsdBoundaryEmbed a) *
              C.toThreeGambler.capital
                (C.toThreeGambler.step s (adsdBoundaryEmbed a))
                (w.map adsdBoundaryEmbed) =
            C.toGambler.factor s a *
              C.toGambler.capital (C.toGambler.step s a) w
        rw [hfactor, hstep, ih]
  obtain ⟨c, hc, L0, hL⟩ :=
    uniform_prefix_loss_of_nonneutral
      adsdBoundaryAlpha2 adsdBoundaryAlpha2_fullSupport C.toGambler
      (fun s => C.state_nonneutral s) U hU
  refine ⟨c, hc, L0, ?_⟩
  intro s L hL0
  rw [hmap]
  exact hL s L hL0

/-- Every factor of a three-letter code is bounded by its stored
natural factor bound. The supported factors are bounded by the code
invariant, and the unsupported factor is exactly that bound. -/
private theorem adsdBoundaryCode_factor_le
    (C : ADSDBoundaryGamblerCode) (s : Fin C.states) (a : Fin 3) :
    C.toThreeGambler.factor s a ≤ (C.factorBound : ℝ) := by
  fin_cases a
  · change (C.wager s 0 : ℝ) / adsdBoundaryAlpha2.prob 0 ≤ _
    exact C.support_factor_le s 0
  · change (C.wager s 1 : ℝ) / adsdBoundaryAlpha2.prob 1 ≤ _
    exact C.support_factor_le s 1
  · exact le_of_eq (C.toThreeGambler_factor_two s)

/-- The capital of a code on an arbitrary word is bounded by its
factor bound raised to the word length. -/
theorem adsdBoundaryCode_capital_le_pow
    (C : ADSDBoundaryGamblerCode) (s : Fin C.states)
    (w : List (Fin 3)) :
    C.toThreeGambler.capital s w ≤
      (C.factorBound : ℝ) ^ w.length := by
  induction w generalizing s with
  | nil =>
      simp [WeightedGambler.capital]
  | cons a w ih =>
      have hfactor := adsdBoundaryCode_factor_le C s a
      have htail := ih (C.toThreeGambler.step s a)
      have htail_nonneg :=
        C.toThreeGambler.capital_nonneg
          (C.toThreeGambler.step s a) w
      have hbound_nonneg : 0 ≤ (C.factorBound : ℝ) :=
        Nat.cast_nonneg _
      change
        C.toThreeGambler.factor s a *
            C.toThreeGambler.capital (C.toThreeGambler.step s a) w ≤
          (C.factorBound : ℝ) ^ (w.length + 1)
      calc
        _ ≤ (C.factorBound : ℝ) *
              C.toThreeGambler.capital (C.toThreeGambler.step s a) w :=
          mul_le_mul_of_nonneg_right hfactor htail_nonneg
        _ ≤ (C.factorBound : ℝ) * (C.factorBound : ℝ) ^ w.length :=
          mul_le_mul_of_nonneg_left htail hbound_nonneg
        _ = (C.factorBound : ℝ) ^ (w.length + 1) := by
          rw [pow_succ]
          ring

end Agafonov
