/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FastDynamo.Dynamics.VanishingDiffusivity.Limit
public import LeanPool.FastDynamo.MainTheoremStrengthened
public import LeanPool.FastDynamo.Palomar.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_challenge_statement :
    ∃ (u : FastDynamoChallenge.T3 → FastDynamoChallenge.R3),
      (∃ (L : NNReal), LipschitzWith L u) ∧
        FastDynamoChallenge.IsDivergenceFree u ∧
          ∃ (ε₀ : ℝ) (γ₀ : ℝ),
            0 < ε₀ ∧
             0 < γ₀ ∧
              (∀ (ε : ℝ),
                0 < ε →
                 ε ≤ ε₀ →
                  (∃ (S : NNReal → ↥FastDynamoChallenge.L2σ →L[ℂ] ↥FastDynamoChallenge.L2σ),
                    FastDynamoChallenge.IsInductionSemigroup u ε S) ∧
                   (∀
                     (S :
                      NNReal → ↥FastDynamoChallenge.L2σ →L[ℂ] ↥FastDynamoChallenge.L2σ),
                     FastDynamoChallenge.IsInductionSemigroup u ε S →
                      ∀ (t : NNReal), Real.exp (γ₀ * (↑t : ℝ)) ≤ ‖S t‖) ∧
                    ∃ (K : ℤ) (lam : ℂ) (V : ↥FastDynamoChallenge.L2σ),
                     K ≠ 0 ∧
                      γ₀ ≤ lam.re ∧
                       V ≠ 0 ∧
                        FastDynamoChallenge.MemH2
                          (↑(↑(↑V : FastDynamoChallenge.L2) :
                             FastDynamoChallenge.T3
                              →ₘ[MeasureTheory.MeasureSpace.volume]
                              FastDynamoChallenge.C3) :
                           FastDynamoChallenge.T3 → FastDynamoChallenge.C3) ∧
                         (∀ (m : Fin 3 → ℤ) (i : Fin 3),
                           m 2 ≠ K →
                            UnitAddTorus.mFourierCoeff
                              (fun (x : UnitAddTorus (Fin 3)) ↦
                               ((↑(↑(↑V : FastDynamoChallenge.L2) :
                                     FastDynamoChallenge.T3
                                      →ₘ[MeasureTheory.MeasureSpace.volume]
                                      FastDynamoChallenge.C3) :
                                   FastDynamoChallenge.T3 →
                                    FastDynamoChallenge.C3)
                                  x).ofLp
                                i)
                              m =
                             0) ∧
                          (∀ (m : Fin 3 → ℤ) (i : Fin 3),
                            FastDynamoChallenge.inductionRHS u ε
                              (↑(↑(↑V : FastDynamoChallenge.L2) :
                                 FastDynamoChallenge.T3
                                  →ₘ[MeasureTheory.MeasureSpace.volume]
                                  FastDynamoChallenge.C3) :
                               FastDynamoChallenge.T3 → FastDynamoChallenge.C3)
                              m i =
                             lam *
                              UnitAddTorus.mFourierCoeff
                               (fun (x : UnitAddTorus (Fin 3)) ↦
                                ((↑(↑(↑V : FastDynamoChallenge.L2) :
                                      FastDynamoChallenge.T3
                                       →ₘ[MeasureTheory.MeasureSpace.volume]
                                       FastDynamoChallenge.C3) :
                                    FastDynamoChallenge.T3 →
                                     FastDynamoChallenge.C3)
                                   x).ofLp
                                 i)
                               m) ∧
                           ∃ (Bin : ↥FastDynamoChallenge.L2σ),
                            Bin ≠ 0 ∧
                             FastDynamoChallenge.MemH2
                               (↑(↑(↑Bin : FastDynamoChallenge.L2) :
                                  FastDynamoChallenge.T3
                                   →ₘ[MeasureTheory.MeasureSpace.volume]
                                   FastDynamoChallenge.C3) :
                                FastDynamoChallenge.T3 →
                                 FastDynamoChallenge.C3) ∧
                              ((↑(↑(↑Bin : FastDynamoChallenge.L2) :
                                   FastDynamoChallenge.T3
                                    →ₘ[MeasureTheory.MeasureSpace.volume]
                                    FastDynamoChallenge.C3) :
                                 FastDynamoChallenge.T3 →
                                  FastDynamoChallenge.C3)
                                   =ᵐ[MeasureTheory.MeasureSpace.volume]
                                fun (x : FastDynamoChallenge.T3) ↦
                                FastDynamoChallenge.re3
                                 ((↑(↑(↑V : FastDynamoChallenge.L2) :
                                     FastDynamoChallenge.T3
                                      →ₘ[MeasureTheory.MeasureSpace.volume]
                                      FastDynamoChallenge.C3) :
                                   FastDynamoChallenge.T3 →
                                    FastDynamoChallenge.C3)
                                  x)) ∧
                               ∀
                                (S :
                                 NNReal →
                                  ↥FastDynamoChallenge.L2σ →L[ℂ]
                                   ↥FastDynamoChallenge.L2σ),
                                FastDynamoChallenge.IsInductionSemigroup u ε
                                  S →
                                 ∀ (t : NNReal),
                                  ((↑(↑(↑((S t :
                                            ↥FastDynamoChallenge.L2σ →
                                             ↥FastDynamoChallenge.L2σ)
                                           Bin) :
                                         FastDynamoChallenge.L2) :
                                       FastDynamoChallenge.T3
                                        →ₘ[MeasureTheory.MeasureSpace.volume]
                                        FastDynamoChallenge.C3) :
                                     FastDynamoChallenge.T3 →
                                      FastDynamoChallenge.C3)
                                       =ᵐ[MeasureTheory.MeasureSpace.volume]
                                    fun (x : FastDynamoChallenge.T3) ↦
                                    FastDynamoChallenge.re3
                                     (Complex.exp
                                       ((↑(↑t : ℝ) : ℂ) * lam) •
                                      (↑(↑(↑V :
                                            FastDynamoChallenge.L2) :
                                          FastDynamoChallenge.T3
                                            →ₘ[MeasureTheory.MeasureSpace.volume]
                                           FastDynamoChallenge.C3) :
                                        FastDynamoChallenge.T3 →
                                         FastDynamoChallenge.C3)
                                       x)) ∧
                                   Norm.norm (E :=
                                     ↥FastDynamoChallenge.L2σ)
                                     ((S t :
                                        ↥FastDynamoChallenge.L2σ →
                                         ↥FastDynamoChallenge.L2σ)
                                       Bin :
                                      ↥FastDynamoChallenge.L2σ) =
                                    Real.exp ((↑t : ℝ) * lam.re) *
                                     ‖Bin‖) ∧
               (∃ (Φ : ℝ → FastDynamoChallenge.T3 → FastDynamoChallenge.T3),
                 FastDynamoChallenge.IsFlow u Φ) ∧
                (∀ (Φ : ℝ → FastDynamoChallenge.T3 → FastDynamoChallenge.T3),
                  FastDynamoChallenge.IsFlow u Φ →
                   ∀ (t : ℝ),
                    Continuous (Φ t) ∧ Dynamics.coverEntropy (Φ t) Set.univ = 0) ∧
                 ∃ (T : ℝ → ↥FastDynamoChallenge.L2σ →L[ℂ] ↥FastDynamoChallenge.L2σ),
                  FastDynamoChallenge.IsIdealGroup u T ∧
                   (∀ (T' : ℝ → ↥FastDynamoChallenge.L2σ →L[ℂ] ↥FastDynamoChallenge.L2σ),
                     FastDynamoChallenge.IsIdealGroup u T' → T' = T) ∧
                    Filter.Tendsto (fun (t : ℝ) ↦ t⁻¹ * Real.log ‖T t‖) Filter.atTop
                     (nhds 0) :=
  _root_.FastDynamo.challenge_statement

public theorem problem_main_theorem_strengthened :
    FastDynamo.MainTheoremStrengthened :=
  _root_.FastDynamo.main_theorem_strengthened

public theorem problem_tendstoUniformlyOn_resistiveEvolution_mainIdealGroup :
    ∀ (B : ↥FastDynamo.literalSolenoidalSubspace) (T : ℝ),
      TendstoUniformlyOn (β := ↥FastDynamo.literalSolenoidalSubspace)
        (fun (ε t : ℝ) ↦ FastDynamo.resistiveEvolution ε t B)
        (fun (t : ℝ) ↦
          (FastDynamo.mainIdealGroup t :
             ↥FastDynamo.literalSolenoidalSubspace → ↥FastDynamo.literalSolenoidalSubspace)
            B)
        (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc 0 T) :=
  _root_.FastDynamo.tendstoUniformlyOn_resistiveEvolution_mainIdealGroup
