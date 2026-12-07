/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryWitness
public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundaryCodeEnumeration

/-!
# The diagonal schedule of the boundary counterexample

Huang, Lutz, Mayordomo and Stull, *Asymptotic divergences and strong
dichotomy* (IEEE TIT 2021), Section IV: finite-state dimension and strong
dimension. Errata P06 records that the printed baseline
`0 ≤ dim ≤ Dim ≤ 1` fails for the raw dimensions when the law has a null
letter. The counterexample stream alternates bursts of the null letter with
blocks of a normal sequence for the supported law.

A schedule for a supported-normal sequence `U` fixes stage starts, burst
lengths and support lengths, the stream they determine, and the two
endpoint invariants the exponent-set computations use: the witness gambler
has capital above `j` after the `j`-th burst, and every enumerated code
`i ≤ j` has capital at most one, from every starting state, at the end of
stage `j`. The prefix before the stage-`j` support block has length
`stageStart j + burstLength j`, burst included.
-/

@[expose] public section



namespace Agafonov

/-- A diagonal schedule for the boundary counterexample over the
supported-normal sequence `U`. -/
structure ADSDBoundaryDiagonalSchedule (U : ℕ → Fin 2) where
  /-- The constructed three-letter stream. -/
  stream : ℕ → Fin 3
  /-- Start of stage `j`. -/
  stageStart : ℕ → ℕ
  /-- Length of the null-letter burst of stage `j`. -/
  burstLength : ℕ → ℕ
  /-- Length of the supported block of stage `j`. -/
  supportLength : ℕ → ℕ
  start_zero : stageStart 0 = 0
  start_succ : ∀ j,
    stageStart (j + 1) = stageStart j + burstLength j + supportLength j
  burst_positive : ∀ j, 0 < burstLength j
  burst_block : ∀ j t, t < burstLength j →
    stream (stageStart j + t) = adsdBoundaryTwo
  support_block : ∀ j t, t < supportLength j →
    stream (stageStart j + burstLength j + t) = adsdBoundaryEmbed (U t)
  /-- After the `j`-th burst the witness has capital above `j`. -/
  witness_burst_gain : ∀ j : ℕ,
    (j : ℝ) < adsdBoundaryWitnessGambler.capital
      adsdBoundaryWitnessGambler.start
      (prefixList stream (stageStart j + burstLength j))
  /-- At the end of stage `j`, every code `i ≤ j` has capital at most one
  from every starting state. -/
  code_support_loss : ∀ i j, i ≤ j →
    ∀ s : Fin (adsdBoundaryCodeEnumeration i).states,
      (adsdBoundaryCodeEnumeration i).toThreeGambler.capital s
        (prefixList stream (stageStart (j + 1))) ≤ 1

end Agafonov
