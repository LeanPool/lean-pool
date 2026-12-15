/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundarySupportRestriction
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import Mathlib.Tactic.FieldSimp

/-!
# The boundary witness gambler

This module formalizes the one-state fair gambler used in the first part
of Module III of the P06 boundary counterexample. Its supported wagers
are rational although the supported reference probabilities are
irrational; the unsupported symbol has zero probability and doubles
capital. The supported binary comparison stream exists by weighted
almost-sure normality.

Reference: Huang, Lutz, Mayordomo, and Stull, *Asymptotic divergences
and strong dichotomy*, IEEE Transactions on Information Theory (2021);
P06 boundary counterexample, Module III (first part).
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

/-- The null letter of the boundary law. -/
def adsdBoundaryTwo : Fin 3 := ⟨2, by decide⟩

/-- The three payoff multipliers: half-stake normalization on the
supported letters and a factor of two on the null letter. -/
noncomputable def adsdBoundaryWitnessFactor (a : Fin 3) : ℝ :=
  if a.val = 0 then 1 / (2 * adsdBoundaryP)
  else if a.val = 1 then 1 / (2 * (1 - adsdBoundaryP))
  else 2

theorem adsdBoundaryWitnessFactor_pos (a : Fin 3) :
    0 < adsdBoundaryWitnessFactor a := by
  fin_cases a
  · change 0 < 1 / (2 * adsdBoundaryP)
    exact div_pos zero_lt_one
      (mul_pos (by norm_num) adsdBoundaryP_pos)
  · change 0 < 1 / (2 * (1 - adsdBoundaryP))
    exact div_pos zero_lt_one
      (mul_pos (by norm_num) (sub_pos.mpr adsdBoundaryP_lt_one))
  · change 0 < (2 : ℝ)
    norm_num

/-- The one-state fair gambler for the three-letter boundary law.
Its supported wagers are both one half, and its unsupported-letter
multiplier is two. ADSD (IEEE TIT 2021), P06 boundary counterexample,
Module III (first part). -/
noncomputable def adsdBoundaryWitnessGambler :
    WeightedGambler adsdBoundaryAlpha3 Unit where
  step := fun _ _ => ()
  start := ()
  factor := fun _ a => adsdBoundaryWitnessFactor a
  factor_nonneg := by
    intro _q a
    exact (adsdBoundaryWitnessFactor_pos a).le
  fair := by
    intro _q
    simp [adsdBoundaryAlpha3, Fin.sum_univ_succ,
      adsdBoundaryWitnessFactor]
    field_simp [ne_of_gt adsdBoundaryP_pos,
      ne_of_gt (sub_pos.mpr adsdBoundaryP_lt_one)]
    ring

/-- Every wager of the boundary witness is rational: the supported
wagers are one half each, and the unsupported wager is zero.
ADSD (IEEE TIT 2021), P06 boundary counterexample, Module III. -/
theorem adsdBoundaryWitnessGambler_rationalWagers :
    adsdBoundaryWitnessGambler.RationalWagers := by
  intro _q a
  fin_cases a
  · refine ⟨(1 / 2 : ℚ), ?_⟩
    norm_num [WeightedGambler.wager, adsdBoundaryWitnessGambler,
      adsdBoundaryAlpha3, adsdBoundaryWitnessFactor]
    field_simp [ne_of_gt adsdBoundaryP_pos]
  · refine ⟨(1 / 2 : ℚ), ?_⟩
    norm_num [WeightedGambler.wager, adsdBoundaryWitnessGambler,
      adsdBoundaryAlpha3, adsdBoundaryWitnessFactor]
    field_simp [ne_of_gt (sub_pos.mpr adsdBoundaryP_lt_one)]
  · refine ⟨0, ?_⟩
    norm_num [WeightedGambler.wager, adsdBoundaryWitnessGambler,
      adsdBoundaryAlpha3, adsdBoundaryWitnessFactor]

private theorem adsdBoundaryWitnessGambler_replicate_capital
    (m : ℕ) :
    adsdBoundaryWitnessGambler.capital
      adsdBoundaryWitnessGambler.start
      (List.replicate m adsdBoundaryTwo) = (2 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp [WeightedGambler.capital]
  | succ m ih =>
      rw [List.replicate_succ]
      change
        adsdBoundaryWitnessGambler.factor () adsdBoundaryTwo *
          adsdBoundaryWitnessGambler.capital
            (adsdBoundaryWitnessGambler.step () adsdBoundaryTwo)
            (List.replicate m adsdBoundaryTwo) =
          (2 : ℝ) ^ (m + 1)
      have hfactor :
          adsdBoundaryWitnessGambler.factor () adsdBoundaryTwo = 2 := by
        simp [adsdBoundaryWitnessGambler, adsdBoundaryWitnessFactor,
          adsdBoundaryTwo]
      have hstep :
          adsdBoundaryWitnessGambler.step () adsdBoundaryTwo = () := rfl
      rw [hfactor, hstep, ih, pow_succ]
      ring

/-- Appending a burst of m unsupported symbols multiplies capital
after any preceding word by exactly 2^m. ADSD (IEEE TIT 2021),
P06 boundary counterexample, Module III. -/
theorem adsdBoundaryWitnessGambler_burst_capital
    (w : List (Fin 3)) (m : ℕ) :
    adsdBoundaryWitnessGambler.capital
        adsdBoundaryWitnessGambler.start
        (w ++ List.replicate m adsdBoundaryTwo) =
      adsdBoundaryWitnessGambler.capital
        adsdBoundaryWitnessGambler.start w * (2 : ℝ) ^ m := by
  rw [WeightedGambler.capital_append]
  have hrun :
      adsdBoundaryWitnessGambler.run
          adsdBoundaryWitnessGambler.start w =
        adsdBoundaryWitnessGambler.start :=
    Subsingleton.elim _ _
  rw [hrun, adsdBoundaryWitnessGambler_replicate_capital]

/-- A burst starting at the initial state has capital exactly 2^m.
ADSD (IEEE TIT 2021), P06 boundary counterexample, Module III. -/
theorem adsdBoundaryWitnessGambler_burst_capital_empty
    (m : ℕ) :
    adsdBoundaryWitnessGambler.capital
        adsdBoundaryWitnessGambler.start
        (List.replicate m adsdBoundaryTwo) = (2 : ℝ) ^ m := by
  simpa [WeightedGambler.capital] using
    adsdBoundaryWitnessGambler_burst_capital [] m

/-- Every finite word has strictly positive capital under the
boundary witness, since all three payoff multipliers are positive.
ADSD (IEEE TIT 2021), P06 boundary counterexample, Module III. -/
theorem adsdBoundaryWitnessGambler_capital_pos
    (w : List (Fin 3)) :
    0 < adsdBoundaryWitnessGambler.capital
      adsdBoundaryWitnessGambler.start w := by
  exact WeightedGambler.capital_pos
    adsdBoundaryWitnessGambler
    (by
      intro _q a
      exact adsdBoundaryWitnessFactor_pos a)
    () w

/-- The full-support binary face of the boundary law has a
weighted-normal infinite stream. This is the fresh supported stream
used in the P06 boundary construction. ADSD (IEEE TIT 2021),
weighted almost-sure normality theorem. -/
theorem adsdBoundary_exists_supported_normal :
    ∃ U : ℕ → Fin 2, IsWeightedNormal adsdBoundaryAlpha2 U :=
  LetterDistribution.exists_isWeightedNormal adsdBoundaryAlpha2

end Agafonov
