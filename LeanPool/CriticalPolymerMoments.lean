/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Moment-limit declarations extracted and adapted for the Lean Pool entry point. -/

module

public import LeanPool.CriticalPolymerMoments.SHF.Moments.LongWordLimitTransfer
public import LeanPool.CriticalPolymerMoments.SHF.Moments.SinglePairWordLimit
public import LeanPool.CriticalPolymerMoments.SHF.Moments.TerminalWordLimit
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordDominationNonpairSmall
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordDominationTestedGeometric
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordExpansionLimitBridges
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordLimitDomination
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordLimitsFromPairAndLongWordLimits

/-!
# Moment limits for the critical two-dimensional Gaussian polymer

Source: arxiv:2610.31614v1, url:https://github.com/scottnarmstrong/Critical2DKPZ/tree/f1c98dacb2a83737096bd976019dfa2c5986ee5a
Authors: Scott Armstrong, Ahmed Bou-Rabee, Tuomo Kuusi
Status: verified
Main declarations: `Critical2DKPZ.SHF.Moments.criticalPolymerMomentLimit`,
  `Critical2DKPZ.SHF.Moments.criticalPolymerMovingMomentLimit`,
  `Critical2DKPZ.SHF.Moments.criticalPolymerWordLimits`
Tags: directed-polymers, stochastic-heat-flow, moment-convergence, random-walks
MSC: 60H17, 60F17, 82D60
-/

namespace Critical2DKPZ.SHF.Moments

/-- For up to four replicas, each long collision word has the continuum limit specified
by the delta-Bose kernels. -/
public theorem longWordLimits (ϑ : ℝ) {n : ℕ} (hn : n ≤ 4) : LongWordLimits ϑ n :=
  longWordLimits_of_moving_terminal_limits ϑ (wordPotentialDomination ϑ hn)
    (fun w hw _ hτ nN hN xN x hx hphase hsep ψ =>
      tendsto_wordTerminalTest_of_potentialDomination ϑ
        (wordPotentialDomination ϑ hn) w hw hτ nN hN xN x hx hphase hsep ψ)

/-- The limits of the empty, single-pair, and longer diagrams for up to four replicas. -/
public theorem criticalPolymerWordLimits (ϑ : ℝ) {n : ℕ} (hn : n ≤ 4) : WordLimits ϑ n :=
  wordLimits_of ϑ (pairTwoWordLimit ϑ) (longWordLimits ϑ hn)

/-- For one to four compactly supported continuous endpoint tests, the Gaussian polymer
moment converges to the delta-Bose moment integral along moving time intervals.
The expansion adapts the fourth-moment analysis of Drillick, Hou and Parekh
(arXiv:2609.15832v1, source label 4thmom) to the period-two Gaussian model. -/
public theorem criticalPolymerMovingMomentLimit (ϑ : ℝ) :
    TimeContinuity.PolymerMovingMomentLimit ϑ :=
  polymerMovingMomentLimit_of_wordStages ϑ
    (fun n _ hn {τ T} hτ φ =>
      testedBlockWord_geometric_le ϑ (h := n) hn (τ := τ) (T := T) hτ φ)
    (fun n _ hn {τ T} hτ φ =>
      testedNonpairRemainder_small ϑ (h := n) hn (τ := τ) (T := T) hτ φ)
    (fun _ _ hn => criticalPolymerWordLimits ϑ hn)

/-- The product moments of one to four compact pairings against the Gaussian polymer
measure converge to the delta-Bose moment integrals at fixed times. -/
public theorem criticalPolymerMomentLimit (ϑ : ℝ) : Flow.PolymerMomentLimit ϑ :=
  polymerMomentLimit_of_polymerMovingMomentLimit ϑ (criticalPolymerMovingMomentLimit ϑ)

end Critical2DKPZ.SHF.Moments
