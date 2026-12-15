/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149SimultaneousOptimizer
public import LeanPool.C149.C149AttainedEffectDual

/-! The full Appendix D order, for the actual finite-helper profile:
max over compatible crossed-cap generators, then min over lambda in [0,1].
The outer generator domain has no comparison or input-budget constraint.
Every inner optimum is identified with the literal native comparison problem.
No exchange of maximum and minimum is used or asserted. -/

@[expose] public section


noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.ActualMaxMinOrder
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.ComparisonEffects C149.GeneralRateOperators
open C149.SimultaneousOptimizer C149.AlmostProjectiveEffect
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Exactly the outer compatible-generator domain. In particular xi, a
comparison matrix and a comparison budget do not occur in this definition. -/
structure AdmissibleGenerators (tau : Matrix H H ℂ) (alpha beta : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ) : Prop where
  nonneg0 : ∀i, 0≤g0 i
  nonneg1 : ∀i, 0≤g1 i
  cap0 : ∀i, g0 i≤beta
  cap1 : ∀i, g1 i≤alpha
  compatible : rateMatrix F0 g0*tau*rateMatrix F1 g1=0

/-- The set of `nativeFixedValue` results over all admissible unitary frames and generator rates. -/
def nativeGeneratorValues (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {v | ∃ (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ),
    AdmissibleGenerators tau alpha beta F0 F1 g0 g1 ∧
      v=nativeFixedValue tau c beta xi F0 F1 g0 g1}

/-- Values of the attained inner positive-part minima, parameterized by all
actual admissible generators. This is a nested max/min, not a swapped order. -/
def nestedDualValues (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) : Set ℝ :=
  {v | ∃ (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ),
    AdmissibleGenerators tau alpha beta F0 F1 g0 g1 ∧
      IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1) v}

omit [Nonempty H] in
theorem admissible_of_feasible
    (tau C : Matrix H H ℂ) (alpha beta xi : ℝ)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C F0 F1 g0 g1) :
    AdmissibleGenerators tau alpha beta F0 F1 g0 g1 :=
  ⟨hF.gamma0_nonneg,hF.gamma1_nonneg,hF.gamma0_cap,hF.gamma1_cap,hF.compatible⟩

omit [Nonempty H] in
theorem native_member_le_profile
    (tau : Matrix H H ℂ) (c alpha beta xi v : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hG : AdmissibleGenerators tau alpha beta F0 F1 g0 g1)
    (hv : v ∈ nativeFixedValues tau c beta xi F0 F1 g0 g1) :
    v≤profile tau c alpha beta xi := by
  obtain ⟨C,hC,hCt,hbudget,rfl⟩ := hv
  exact output_le_profile tau C c alpha beta xi hc hc1 hb F0 F1 g0 g1
    ⟨hC.posSemidef,(sub_nonneg.mpr hCt).posSemidef,hG.nonneg0,hG.nonneg1,
      hG.cap0,hG.cap1,hG.compatible,hbudget⟩

omit [Nonempty H] in
theorem nativeFixedValue_le_profile
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hG : AdmissibleGenerators tau alpha beta F0 F1 g0 g1) :
    nativeFixedValue tau c beta xi F0 F1 g0 g1≤profile tau c alpha beta xi := by
  exact native_member_le_profile tau c alpha beta xi _ hc hc1 hb F0 F1 g0 g1 hG
    (nativeFixedValue_mem tau c beta xi htau hc hc1 hxi F0 F1 g0 g1
      hG.nonneg0 hG.nonneg1 hG.compatible)

omit [Nonempty H] in
/-- At any actual global maximizer the same generators' native fixed value
is the full profile. Both inequalities use the literal comparison problem. -/
theorem nativeFixedValue_eq_profile_of_global
    (tau C : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hF : Feasible tau alpha beta xi C F0 F1 g0 g1)
    (heq : profile tau c alpha beta xi = physicalRateOutput C (tau - C) c beta F0 F1 g0 g1) :
    nativeFixedValue tau c beta xi F0 F1 g0 g1=profile tau c alpha beta xi := by
  have hG := admissible_of_feasible tau C alpha beta xi F0 F1 g0 g1 hF
  apply le_antisymm
  · exact nativeFixedValue_le_profile tau c alpha beta xi htau hc hc1 hb hxi F0 F1 g0 g1 hG
  · apply le_csSup
    · exact ⟨profile tau c alpha beta xi,fun v hv =>
        native_member_le_profile tau c alpha beta xi v hc hc1 hb F0 F1 g0 g1 hG hv⟩
    · exact ⟨C,hF.c0_pos.nonneg,sub_nonneg.mp hF.c1_pos.nonneg,hF.budget,heq⟩

/-- The outer native fixed-generator optimization is an actual attained
maximum equal to the source profile, on its full generator domain. -/
theorem profile_isGreatest_nativeGeneratorValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    IsGreatest (nativeGeneratorValues tau c alpha beta xi) (profile tau c alpha beta xi) := by
  constructor
  · obtain ⟨C,F0,F1,g0,g1,hF,heq⟩ := C149.GeneralProfileAttainment.exists_profile_maximizer
      tau c alpha beta xi htau.posSemidef hc hc1 ha hab hxi
    refine ⟨F0,F1,g0,g1,admissible_of_feasible tau C alpha beta xi F0 F1 g0 g1 hF,?_⟩
    exact (nativeFixedValue_eq_profile_of_global tau C c alpha beta xi htau hc hc1
      (ha.trans hab) hxi F0 F1 g0 g1 hF heq).symm
  · rintro v ⟨F0,F1,g0,g1,hG,rfl⟩
    exact nativeFixedValue_le_profile tau c alpha beta xi htau hc hc1 (ha.trans hab) hxi
      F0 F1 g0 g1 hG

omit [Nonempty H] in
/-- For every admissible generator, the actual native fixed optimum is the
attained positive-part minimum on the source's closed scalar interval. -/
theorem nativeFixedValue_isLeast_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (hb : 0 ≤ beta) (hab : alpha ≤ beta) (hxi : 0 ≤ xi)
    (F0 F1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hG : AdmissibleGenerators tau alpha beta F0 F1 g0 g1) :
    IsLeast ((dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
      (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi) '' Icc 0 1)
      (nativeFixedValue tau c beta xi F0 F1 g0 g1) :=
  (native_fixedRate_attained_dual tau c alpha beta xi htau hc hc1 hb hab hxi F0 F1 g0 g1
    hG.nonneg0 hG.nonneg1 hG.cap0 hG.cap1 hG.compatible).1

omit [Nonempty H] in
theorem nestedDualValues_eq_nativeGeneratorValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    nestedDualValues tau c alpha beta xi=nativeGeneratorValues tau c alpha beta xi := by
  ext v
  constructor
  · rintro ⟨F0,F1,g0,g1,hG,hv⟩
    refine ⟨F0,F1,g0,g1,hG,?_⟩
    exact hv.unique (nativeFixedValue_isLeast_dual tau c alpha beta xi htau hc hc1
      (ha.trans hab) hab hxi F0 F1 g0 g1 hG)
  · rintro ⟨F0,F1,g0,g1,hG,rfl⟩
    exact ⟨F0,F1,g0,g1,hG,nativeFixedValue_isLeast_dual tau c alpha beta xi htau hc hc1
      (ha.trans hab) hab hxi F0 F1 g0 g1 hG⟩

/-- Appendix D's full actual order: the source profile is the maximum of the
attained inner positive-part minima over all compatible crossed-cap generators.
This statement includes xi=0 and uses no assumed duality or optimizer witness. -/
theorem profile_isGreatest_nestedDualValues
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    IsGreatest (nestedDualValues tau c alpha beta xi) (profile tau c alpha beta xi) := by
  rw [nestedDualValues_eq_nativeGeneratorValues tau c alpha beta xi htau hc hc1 ha hab hxi]
  exact profile_isGreatest_nativeGeneratorValues tau c alpha beta xi htau hc hc1 ha hab hxi

/-- One concrete maximizing tuple simultaneously has the rate reduction, the
almost-projective comparison/rank reduction, and an attained inner scalar
minimum whose explicit positive-part expression equals the full source profile. -/
theorem exists_simultaneous_optimizer_and_dual
    (tau : Matrix H H ℂ) (c alpha beta xi : ℝ) (htau : tau.PosDef)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ alpha) (hab : alpha ≤ beta) (hxi : 0 ≤ xi) :
    ∃ (C : Matrix H H ℂ) (F0 F1 : Matrix.unitaryGroup H ℂ)
      (g0 g1 : H → ℝ) (tstar : ℝ) (lambda : ℝ),
      Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
      profile tau c alpha beta xi=physicalRateOutput C (tau-C) c beta F0 F1 g0 g1 ∧
      (∀i, g0 i=0 ∨ g0 i=alpha ∨ g0 i=beta ∨ g0 i=tstar) ∧
      (∀i, g1 i=0 ∨ g1 i=alpha ∨ g1 i=beta ∨ g1 i=tstar) ∧
      C.rank+(tau-C).rank≤Fintype.card H+1 ∧
      (∃ E : Matrix H H ℂ, Effect E ∧ AlmostProjective E ∧ C=sandwich tau E) ∧
      nativeFixedValue tau c beta xi F0 F1 g0 g1=profile tau c alpha beta xi ∧
      lambda∈Icc 0 1 ∧
      dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
        (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi lambda=
          profile tau c alpha beta xi ∧
      (∀mu∈Icc 0 1, profile tau c alpha beta xi≤
        dualObjective tau (rateMatrix F0 g0) (rateMatrix F1 g1)
          (B0 c beta F0 F1 g0 g1) (B1 c beta F0 F1 g0 g1) xi mu) := by
  obtain ⟨C,F0,F1,g0,g1,tstar,hF,heq,h0,h1,hr,hE⟩ :=
    exists_simultaneous_profile_maximizer tau c alpha beta xi htau hc hc1 ha hab hxi
  have hG := admissible_of_feasible tau C alpha beta xi F0 F1 g0 g1 hF
  have hn := nativeFixedValue_eq_profile_of_global tau C c alpha beta xi htau hc hc1
    (ha.trans hab) hxi F0 F1 g0 g1 hF heq
  have hd := nativeFixedValue_isLeast_dual tau c alpha beta xi htau hc hc1
    (ha.trans hab) hab hxi F0 F1 g0 g1 hG
  obtain ⟨lambda,hlambda,hl⟩ := hd.1
  refine ⟨C,F0,F1,g0,g1,tstar,lambda,hF,heq,h0,h1,hr,hE,hn,hlambda,hl.trans hn,?_⟩
  intro mu hmu
  rw [←hn]
  exact hd.2 ⟨mu,hmu,rfl⟩

end C149.ActualMaxMinOrder
