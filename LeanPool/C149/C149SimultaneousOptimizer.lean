/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149OneFreeRateNative
public import LeanPool.C149.C149ComparisonEigenvalueCount

/-! Appendix D's simultaneous optimizer for the literal arbitrary finite complex
helper problem. First choose the accepted one-free-rate profile maximizer; then
optimize only the comparison at exactly its same frames and rates. The global
profile upper bound forces equality after this second optimization. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.SimultaneousOptimizer
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.ComparisonEffects C149.AlmostProjectiveEffect C149.ActualComparisonRank
open C149.ComparisonEigenvalueCount
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The same actual global optimizer has at most one additional rate value and
an almost-projective comparison effect, with the ordinary comparison rank sum
at most n+1. The helper is an arbitrary faithful complex matrix; no common
basis, strict rate ordering, positive rates or positive budget is assumed. -/
theorem exists_simultaneous_profile_maximizer
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (g0 g1 : H → ℝ) (tstar : ℝ),
      Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
      profile tau c alpha beta xi=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1 ∧
      (∀i, g0 i=0 ∨ g0 i=alpha ∨ g0 i=beta ∨ g0 i=tstar) ∧
      (∀i, g1 i=0 ∨ g1 i=alpha ∨ g1 i=beta ∨ g1 i=tstar) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      ∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E := by
  obtain ⟨D,F0,F1,g0,g1,tstar,hD,heq,h0,h1⟩ :=
    C149.OneFreeRateNative.exists_one_free_profile_maximizer
      tau c alpha beta xi htau.posSemidef hc hc1 ha hab hxi
  obtain ⟨C,hC0,hC1,hb,hm,hr,hE⟩ := exists_native_comparison_optimizer
    tau c alpha beta xi htau hc hc1 hxi F0 F1 g0 g1
      hD.gamma0_nonneg hD.gamma1_nonneg hD.gamma0_cap hD.gamma1_cap hD.compatible
  have hC : Feasible tau alpha beta xi C F0 F1 g0 g1 :=
    ⟨hC0,hC1,hD.gamma0_nonneg,hD.gamma1_nonneg,hD.gamma0_cap,hD.gamma1_cap,
      hD.compatible,hb⟩
  refine ⟨C,F0,F1,g0,g1,tstar,hC,?_,h0,h1,hr,hE⟩
  apply le_antisymm
  · rw [heq]
    exact hm D hD.c0_pos hD.c1_pos hD.budget
  · exact output_le_profile tau C c alpha beta xi hc hc1 (ha.trans hab) F0 F1 g0 g1 hC

/-- The same global optimizer has at most one fractional canonical Hermitian
eigenvalue, counted with multiplicity, as well as the one-free-rate property.
The canonical eigenvalue statement is derived from the actual rank identity. -/
theorem exists_simultaneous_canonical_eigenvalue_optimizer
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (g0 g1 : H → ℝ) (tstar : ℝ) (E : Matrix H H ℂ) (hE : Effect E),
      Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
      profile tau c alpha beta xi=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1 ∧
      (∀i, g0 i=0 ∨ g0 i=alpha ∨ g0 i=beta ∨ g0 i=tstar) ∧
      (∀i, g1 i=0 ∨ g1 i=alpha ∨ g1 i=beta ∨ g1 i=tstar) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧ AlmostProjective E ∧ C=sandwich tau E ∧
      (∀i j, 0<effectEigenvalues E hE i → effectEigenvalues E hE i<1 →
        0<effectEigenvalues E hE j → effectEigenvalues E hE j<1 → i=j) := by
  obtain ⟨C,F0,F1,g0,g1,tstar,hC,heq,h0,h1,hr,E,hE,hap,hCE⟩ :=
    exists_simultaneous_profile_maximizer tau c alpha beta xi htau hc hc1 ha hab hxi
  refine ⟨C,F0,F1,g0,g1,tstar,E,hE,hC,heq,h0,h1,hr,hap,hCE,?_⟩
  apply fractional_eigenvalue_unique E hE
  rw [hCE,←sandwich_complement tau E htau.posSemidef.nonneg,
    rank_sandwich tau E htau,rank_sandwich tau (1-E) htau] at hr
  exact hr

end C149.SimultaneousOptimizer
