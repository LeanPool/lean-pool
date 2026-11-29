/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/
/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.ChowlaCosine.Parts.Fejer
public import LeanPool.ChowlaCosine.Parts.Bump
public import LeanPool.ChowlaCosine.Parts.J0
public import LeanPool.ChowlaCosine.Parts.Mellin
public import LeanPool.ChowlaCosine.Parts.Annulus
public import LeanPool.ChowlaCosine.Parts.Coeff
public import LeanPool.ChowlaCosine.Parts.W
public import LeanPool.ChowlaCosine.Parts.Q
public import LeanPool.ChowlaCosine.Parts.Var
public import LeanPool.ChowlaCosine.Parts.AsmA
public import LeanPool.ChowlaCosine.Parts.Saw
public import LeanPool.ChowlaCosine.Parts.Aux3
public import LeanPool.ChowlaCosine.Parts.Poisson
public import LeanPool.ChowlaCosine.Parts.Gauss
public import LeanPool.ChowlaCosine.Parts.KChar
public import LeanPool.ChowlaCosine.Parts.Phase
public import LeanPool.ChowlaCosine.Parts.CRT
public import LeanPool.ChowlaCosine.Parts.W9
public import LeanPool.ChowlaCosine.Parts.W10
public import LeanPool.ChowlaCosine.Parts.AsmB
public import LeanPool.ChowlaCosine.Parts.Partial
public import LeanPool.ChowlaCosine.Parts.Spencer
public import LeanPool.ChowlaCosine.Parts.Mesh
public import LeanPool.ChowlaCosine.Parts.Rounding
public import LeanPool.ChowlaCosine.Parts.MainOf

/-!
# Theorem 1: a counterexample to Chowla's cosine conjecture
-/

@[expose] public section

namespace ChowlaOpus

theorem lemma3_final : Lemma3Statement :=
  lemma3Statement_holds bumpStatement_holds
    (coeffStatement_holds annulusStatement_holds)
    (coeffMassStatement_holds annulusStatement_holds)
    (wboundStatement_holds annulusStatement_holds fejerStatement_holds)
    (qposStatement_holds j0Statement_holds besselPlaneStatement_holds multStatement_holds
      (mellinStatement_holds j0Statement_holds besselPlaneStatement_holds)
      annulusStatement_holds fejerStatement_holds)
    (varStatement_holds annulusStatement_holds fejerStatement_holds
      (wrepStatement_holds annulusStatement_holds fejerStatement_holds)
      (wboundStatement_holds annulusStatement_holds fejerStatement_holds))

theorem profile_final : ProfileStatement :=
  profileStatement_holds lemma3_final sawStatement_holds fejerStatement_holds
    fourierDecayStatement_holds

theorem weights_final : WeightsStatement :=
  weightsStatement_holds profile_final crtStatement_holds
    (phaseStatement_holds kernelCharStatement_holds) rowSumStatement_holds multStatement_holds
    (w9Statement_holds rowSumStatement_holds poissonStatement_holds
      plainPoissonStatement_holds multStatement_holds)
    (w10Statement_holds rowSumStatement_holds poissonStatement_holds
      fourierDecayStatement_holds)

theorem rounding_final : RoundingStatement :=
  roundingStatement_holds (spencerStatement_holds partialColoringStatement_holds)
    meshStatement_holds

/-- **Theorem 1.** For every `ε > 0` there are arbitrarily large finite sets `A` of positive
integers with `f_A(t) > -ε √|A|` for every real `t`. -/
theorem main_theorem (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ A : Finset ℕ+, N ≤ A.card ∧ ∀ t : ℝ, -ε * Real.sqrt (A.card : ℝ) < cosineSum A t :=
  cosine_counterexample_of weights_final rounding_final ε hε N

end ChowlaOpus
