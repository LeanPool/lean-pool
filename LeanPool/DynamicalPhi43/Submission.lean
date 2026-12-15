/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DynamicalPhi43.Phi43.TheoremA
public import LeanPool.DynamicalPhi43.Phi43Statements.ClassicalWellPosed
public import LeanPool.DynamicalPhi43.Phi43Statements.ConstantsFinite
public import LeanPool.DynamicalPhi43.Phi43Statements.Proposition31
public import LeanPool.DynamicalPhi43.Phi43Statements.RegularisedNoiseExistsUnique
public import LeanPool.DynamicalPhi43.Phi43Statements.Steps.ClosureNormEquiv
public import LeanPool.DynamicalPhi43.Phi43Statements.Steps.ConstantsComparison
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theoremA.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P] (W : (RegularityStructures.SpaceTime → ℝ) → Ω → ℝ),
      RegularityStructures.IsWhiteNoise P W →
        ∀ (a : ℝ) (u₀ : C(RegularityStructures.Torus3, ℝ)),
          RegularityStructures.IsSmoothOnTorus (⇑u₀ : RegularityStructures.Torus3 → ℝ) →
            ∀ (η : RegularityStructures.NegExponent),
              (↑η : ℝ) ∈ Set.Ioo (-(2 / 3)) (-(1 / 2)) →
                ∀ (ρ : ℝ × (Fin 3 → ℝ) → ℝ),
                  RegularityStructures.Phi43.IsMollifier ρ →
                    ∀ (ξ : ℝ → Ω → RegularityStructures.SpaceTime → ℝ),
                      (∀ ε ∈ Set.Ioc 0 1,
                          RegularityStructures.Phi43.IsRegularisedNoise P W ρ ε (ξ ε)) →
                        ∀ (u : ℝ → Ω → ℝ → C(RegularityStructures.Torus3, ℝ)),
                          (∀ ε ∈ Set.Ioc 0 1,
                              ∀ (ω : Ω),
                                RegularityStructures.Phi43.IsClassicalSolution
                                  (a + 3 * RegularityStructures.Phi43.wickConstant ρ ε -
                                    9 * RegularityStructures.Phi43.sunsetConstant ρ ε)
                                  (ξ ε ω) u₀ (u ε ω)) →
                            ∃ τ v,
                              RegularityStructures.Phi43.IsPhi43Limit P η u₀ u τ v ∧
                                ∀ (ρ' : ℝ × (Fin 3 → ℝ) → ℝ)
                                  (ξ' : ℝ → Ω → RegularityStructures.SpaceTime → ℝ)
                                  (u' : ℝ → Ω → ℝ → C(RegularityStructures.Torus3, ℝ))
                                  (τ' : Ω → ENNReal)
                                  (v' : Ω → ℝ → RegularityStructures.HolderBesov η),
                                  RegularityStructures.Phi43.IsMollifier ρ' →
                                    (∀ ε ∈ Set.Ioc 0 1,
                                        RegularityStructures.Phi43.IsRegularisedNoise P W ρ' ε
                                          (ξ' ε)) →
                                      (∀ ε ∈ Set.Ioc 0 1,
                                          ∀ (ω : Ω),
                                            RegularityStructures.Phi43.IsClassicalSolution
                                              (a +
                                                  3 *
                                                    RegularityStructures.Phi43.wickConstant ρ' ε -
                                                9 *
                                                  RegularityStructures.Phi43.sunsetConstant ρ' ε)
                                              (ξ' ε ω) u₀ (u' ε ω)) →
                                        RegularityStructures.Phi43.IsPhi43Limit P η u₀ u' τ' v' →
                                          τ' =ᵐ[P] τ ∧
                                            ∀ᵐ (ω : Ω) ∂P,
                                              ∀ (t : ℝ),
                                                0 ≤ t → ENNReal.ofReal t < τ ω → v' ω t = v ω t :=
  _root_.RegularityStructures.Phi43.theoremA

public theorem problem_proposition31.{u_1} :
    ∀ {Ω : Type u_1} {η : RegularityStructures.NegExponent}
      {u₀ : C(RegularityStructures.Torus3, ℝ)} {u : ℝ → Ω → ℝ → C(RegularityStructures.Torus3, ℝ)}
      {τ τ' : Ω → ENNReal} {v v' : Ω → ℝ → RegularityStructures.HolderBesov η}
      [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω},
      RegularityStructures.Phi43.IsPhi43Limit P η u₀ u τ v →
        RegularityStructures.Phi43.IsPhi43Limit P η u₀ u τ' v' →
          τ =ᵐ[P] τ' ∧ ∀ᵐ (ω : Ω) ∂P, ∀ (t : ℝ), 0 ≤ t → ENNReal.ofReal t < τ ω → v ω t = v' ω t :=
  _root_.RegularityStructures.Phi43.Statements.proposition31

public theorem problem_regularisedNoise_exists_unique.{u_1} :
    ∀ {Ω : Type u_1} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P] (W : (RegularityStructures.SpaceTime → ℝ) → Ω → ℝ),
      RegularityStructures.IsWhiteNoise P W →
        ∀ (ρ : ℝ × (Fin 3 → ℝ) → ℝ),
          RegularityStructures.Phi43.IsMollifier ρ →
            ∀ {ε : ℝ},
              ε ∈ Set.Ioc 0 1 →
                (∃ ξ, RegularityStructures.Phi43.IsRegularisedNoise P W ρ ε ξ) ∧
                  (∀ (ξ ξ' : Ω → RegularityStructures.SpaceTime → ℝ),
                      RegularityStructures.Phi43.IsRegularisedNoise P W ρ ε ξ →
                        RegularityStructures.Phi43.IsRegularisedNoise P W ρ ε ξ' →
                          ∀ᵐ (ω : Ω) ∂P, ξ ω = ξ' ω) ∧
                    ∀ (ξ : Ω → RegularityStructures.SpaceTime → ℝ),
                      RegularityStructures.Phi43.IsRegularisedNoise P W ρ ε ξ →
                        Measurable (β := ℝ) fun (p : Ω × RegularityStructures.SpaceTime) ↦
                          ξ p.1 p.2 :=
  _root_.RegularityStructures.Phi43.Statements.regularisedNoise_exists_unique

public theorem problem_constants_finite :
    ∀ (ρ : ℝ × (Fin 3 → ℝ) → ℝ),
      RegularityStructures.Phi43.IsMollifier ρ →
        ∀ {ε : ℝ},
          ε ∈ Set.Ioc 0 1 →
            @MeasureTheory.Integrable _ _ _ _ Prod.instMeasurableSpace
                RegularityStructures.massiveHeatKernel MeasureTheory.MeasureSpace.volume ∧
              (∀ (z : RegularityStructures.SpaceTime),
                  MeasureTheory.MemLp (m0 := Prod.instMeasurableSpace)
                    (RegularityStructures.Phi43.mollifierAt ρ ε z) 2
                    MeasureTheory.MeasureSpace.volume) ∧
                (∀ (z : RegularityStructures.SpaceTime),
                    @MeasureTheory.Integrable ℝ _ _ _ Prod.instMeasurableSpace
                      (fun (w : RegularityStructures.SpaceTime) ↦
                        RegularityStructures.massiveHeatKernel (z - w) *
                          RegularityStructures.Phi43.periodise ρ ε w)
                      MeasureTheory.MeasureSpace.volume) ∧
                  (Continuous (RegularityStructures.Phi43.mollifiedKernel ρ ε) ∧
                      @MeasureTheory.Integrable _ _ _ _ Prod.instMeasurableSpace
                          (RegularityStructures.Phi43.mollifiedKernel ρ ε)
                          MeasureTheory.MeasureSpace.volume ∧
                        ∃ C,
                          ∀ (z : RegularityStructures.SpaceTime),
                            |RegularityStructures.Phi43.mollifiedKernel ρ ε z| ≤ C) ∧
                    (∀ (z : RegularityStructures.SpaceTime),
                        @MeasureTheory.Integrable ℝ _ _ _ Prod.instMeasurableSpace
                          (fun (w : RegularityStructures.SpaceTime) ↦
                            RegularityStructures.Phi43.mollifiedKernel ρ ε (z + w) *
                              RegularityStructures.Phi43.mollifiedKernel ρ ε w)
                          MeasureTheory.MeasureSpace.volume) ∧
                      (Continuous (RegularityStructures.Phi43.covariance ρ ε) ∧
                          ∃ C,
                            ∀ (z : RegularityStructures.SpaceTime),
                              |RegularityStructures.Phi43.covariance ρ ε z| ≤ C) ∧
                        @MeasureTheory.Integrable ℝ _ _ _ Prod.instMeasurableSpace
                            (fun (z : RegularityStructures.SpaceTime) ↦
                              RegularityStructures.Phi43.mollifiedKernel ρ ε z ^ 2)
                            MeasureTheory.MeasureSpace.volume ∧
                          @MeasureTheory.Integrable ℝ _ _ _ Prod.instMeasurableSpace
                            (fun (z : RegularityStructures.SpaceTime) ↦
                              RegularityStructures.massiveHeatKernel z *
                                RegularityStructures.Phi43.covariance ρ ε z ^ 2)
                            MeasureTheory.MeasureSpace.volume :=
  _root_.RegularityStructures.Phi43.Statements.constants_finite

public theorem problem_classicalSolution_exists_unique :
    ∀ (c : ℝ) {f : RegularityStructures.SpaceTime → ℝ},
      RegularityStructures.IsSmoothOnSpaceTime f →
        ∀ {u₀ : C(RegularityStructures.Torus3, ℝ)},
          RegularityStructures.IsSmoothOnTorus (⇑u₀ : RegularityStructures.Torus3 → ℝ) →
            (∃ u, RegularityStructures.Phi43.IsClassicalSolution c f u₀ u) ∧
              ∀ (u u' : ℝ → C(RegularityStructures.Torus3, ℝ)),
                RegularityStructures.Phi43.IsClassicalSolution c f u₀ u →
                  RegularityStructures.Phi43.IsClassicalSolution c f u₀ u' →
                    ∀ (t : ℝ), 0 ≤ t → u t = u' t :=
  _root_.RegularityStructures.Phi43.Statements.classicalSolution_exists_unique

public theorem problem_constantsComparison :
    ∀ (N : ℕ),
      ∃ L₁ L₂ κ,
        ∀ (ρ : RegularityStructures.ParabolicSpace → ℝ),
          RegularityStructures.Phi43.IsMollifier ρ →
            Filter.Tendsto
                (fun ε ↦
                  RegularityStructures.Phi43.wickConstant ρ ε -
                    RegularityStructures.Phi43.hairerWickConstant N ρ ε)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds L₁) ∧
              Filter.Tendsto
                  (fun ε ↦
                    RegularityStructures.Phi43.sunsetConstant ρ ε -
                      RegularityStructures.Phi43.hairerSunsetConstant N ρ ε)
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds L₂) ∧
                Filter.Tendsto
                  (fun ε ↦
                    3 * RegularityStructures.Phi43.wickConstant ρ ε -
                        9 * RegularityStructures.Phi43.sunsetConstant ρ ε -
                      (3 * RegularityStructures.Phi43.hairerWickConstant N ρ ε -
                        9 * RegularityStructures.Phi43.hairerSunsetConstant N ρ ε))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds κ) :=
  _root_.RegularityStructures.Phi43.Statements.constantsComparison

public theorem problem_closureNorm_equiv_littlewoodPaley :
    ∀ η < 0,
      ∃ C,
        0 < C ∧
          ∀ (f : C(RegularityStructures.Torus3, ℝ)),
            RegularityStructures.holderBesovENorm η f ≤
                ENNReal.ofReal C *
                  RegularityStructures.Phi43.Statements.torusLittlewoodPaleyENorm η f ∧
              RegularityStructures.Phi43.Statements.torusLittlewoodPaleyENorm η f ≤
                ENNReal.ofReal C * RegularityStructures.holderBesovENorm η f :=
  _root_.RegularityStructures.Phi43.Statements.closureNorm_equiv_littlewoodPaley
