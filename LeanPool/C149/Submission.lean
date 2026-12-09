/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C149.Venue.Solution
public import LeanPool.C149.Venue.SolutionAlgebraic
public import LeanPool.C149.Venue.SolutionAllocation
public import LeanPool.C149.Venue.SolutionEnvelope
public import LeanPool.C149.Venue.SolutionOptimizer
public import LeanPool.C149.Venue.SolutionQubit
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_four_physical_profiles_tendsto_palomar.{u_1} :
    ∀ {H : Type u_1} [Fintype H] [DecidableEq H] [Nonempty H]
      (τ : Matrix H H ℂ),
      @Matrix.PosDef _ _ _ Complex.partialOrder _ τ →
        τ.trace = 1 →
          ∀ (α β : ℝ),
            0 < α →
             α ≤ β →
              ∀ (c : ℝ),
               0 < c →
                c < 1 →
                 ∀ (κ K : ℝ),
                  0 < κ →
                   0 < K →
                    ∀ (σ₀ σ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
                     C149Pilot.Noise.SourceNoise c α β κ K σ₀ σ₁ →
                      ∀ (x : ℝ → ℝ) (ξ : ℝ),
                       0 ≤ ξ →
                        (∀ᶠ (T : ℝ) in Filter.atTop, 0 ≤ x T) →
                         Filter.Tendsto (fun (T : ℝ) ↦ x T / T) Filter.atTop
                           (nhds ξ) →
                          ∀
                           (mode :
                            C149.DRE44.PhysicalProfileSupremum.InputMode),
                           Filter.Tendsto
                             (fun (T : ℝ) ↦
                              C149.DRE44.PhysicalProfileSupremum.noisyProfile
                                (σ₀ T) (σ₁ T) τ mode (x T) /
                               T)
                             Filter.atTop
                             (nhds
                              (C149.GeneralRateProfile.profile τ c α β
                               ξ)) ∧
                            Filter.Tendsto
                             (fun (T : ℝ) ↦
                              C149.DRE44.FaithfulProfileDomain.faithfulNoisyProfile
                                (σ₀ T) (σ₁ T) τ mode (x T) /
                               T)
                             Filter.atTop
                             (nhds
                              (C149.GeneralRateProfile.profile τ c α β ξ)) :=
  _root_.C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto_palomar

public theorem problem_profile_eq_sixBranchValue :
    ∀ (P : C149.GeneralQubitScalar.Params) (xi : ℝ),
      0 ≤ xi →
        C149.GeneralRateProfile.profile (C149.DRE44OnePlane.tau P.p P.q) P.c P.alpha P.beta
            xi =
          P.sixBranchValue xi :=
  _root_.C149Pilot.Qubit.profile_eq_sixBranchValue

public theorem problem_contact_unique :
    ∀ (P : C149.GeneralQubitScalar.Params),
      P.q < P.p → 0 < P.c → P.alpha < P.beta → ∃! z : ℝ, z ∈ Set.Ioo P.zs 1 ∧ P.J z = 0 :=
  _root_.C149Pilot.Envelope.contact_unique

public theorem problem_repeated_profile_eq_allocationValue :
    ∀ (P : C149.GeneralQubitScalar.Params) {ya z : ℝ},
      C149Pilot.Allocation.AnchorAt P ya z →
        ∀ {N : ℕ},
          0 < N →
            ∀ (xi : ℝ),
             0 ≤ xi →
              C149.GeneralRateProfile.profile
                (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q) P.c
                P.alpha P.beta xi =
               C149.GeneralAllocationScalar.allocationValue P.H P.a P.beta N xi :=
  _root_.C149Pilot.Allocation.repeated_profile_eq_allocationValue

public theorem problem_exists_simultaneous_optimizer_and_dual.{u_1} :
    ∀ {H : Type u_1} [Fintype H] [DecidableEq H] [Nonempty H]
      (tau : Matrix H H ℂ) (c alpha beta xi : ℝ),
      @Matrix.PosDef _ _ _ Complex.partialOrder _ tau →
        0 ≤ c →
          c < 1 →
            0 ≤ alpha →
             alpha ≤ beta →
              0 ≤ xi →
               ∃ (C : Matrix H H ℂ) (F0 : ↥(Matrix.unitaryGroup H ℂ)) (F1 :
                ↥(Matrix.unitaryGroup H ℂ)) (g0 : H → ℝ) (g1 : H → ℝ) (tstar : ℝ)
                (lambda : ℝ),
                C149.GeneralRateProfile.Feasible tau alpha beta xi C F0 F1 g0 g1 ∧
                 C149.GeneralRateProfile.profile tau c alpha beta xi =
                   C149.DRE43ThresholdSupport.physicalRateOutput C (tau - C) c beta
                    F0 F1 g0 g1 ∧
                  (∀ (i : H), g0 i = 0 ∨ g0 i = alpha ∨ g0 i = beta ∨ g0 i = tstar) ∧
                   (∀ (i : H),
                     g1 i = 0 ∨ g1 i = alpha ∨ g1 i = beta ∨ g1 i = tstar) ∧
                    C.rank + (tau - C).rank ≤ Fintype.card H + 1 ∧
                     (∃ (E : Matrix H H ℂ),
                       C149.ComparisonEffects.Effect E ∧
                        C149.AlmostProjectiveEffect.AlmostProjective E ∧
                         C = C149.ComparisonEffects.sandwich tau E) ∧
                      C149.ComparisonEffects.nativeFixedValue tau c beta xi F0 F1
                         g0 g1 =
                        C149.GeneralRateProfile.profile tau c alpha beta xi ∧
                       lambda ∈ Set.Icc 0 1 ∧
                        C149.ComparisonEffects.dualObjective tau
                           (C149.DRE43ThresholdSupport.rateMatrix F0 g0)
                           (C149.DRE43ThresholdSupport.rateMatrix F1 g1)
                           (C149.GeneralRateOperators.B0 c beta F0 F1 g0 g1)
                           (C149.GeneralRateOperators.B1 c beta F0 F1 g0 g1)
                           xi lambda =
                          C149.GeneralRateProfile.profile tau c alpha beta
                           xi ∧
                         ∀ mu ∈ Set.Icc 0 1,
                          C149.GeneralRateProfile.profile tau c alpha beta
                            xi ≤
                           C149.ComparisonEffects.dualObjective tau
                            (C149.DRE43ThresholdSupport.rateMatrix F0 g0)
                            (C149.DRE43ThresholdSupport.rateMatrix F1 g1)
                            (C149.GeneralRateOperators.B0 c beta F0 F1 g0
                             g1)
                            (C149.GeneralRateOperators.B1 c beta F0 F1 g0
                             g1)
                            xi mu :=
  _root_.C149Pilot.Optimizer.exists_simultaneous_optimizer_and_dual

public theorem problem_graph_isRationalSemialgebraic :
    ∀ {H : Type} [Fintype H] [DecidableEq H] [Nonempty H],
      C149.RealPolynomialMatrixEncoding.IsRationalSemialgebraic (σ :=
        C149.PolynomialCoordinates.Public H)
        {x : C149.PolynomialCoordinates.Public H → ℝ |
          C149.PhysicalDomainFormula.Valid (C149.PolynomialCoordinates.decodePublic x) ∧
            (C149.PolynomialCoordinates.decodePublic x).output =
             C149.GeneralRateProfile.profile
              (C149.PolynomialCoordinates.decodePublic x).tau
              (C149.PolynomialCoordinates.decodePublic x).c
              (C149.PolynomialCoordinates.decodePublic x).alpha
              (C149.PolynomialCoordinates.decodePublic x).beta
              (C149.PolynomialCoordinates.decodePublic x).xi} :=
  _root_.C149Pilot.Algebraic.graph_isRationalSemialgebraic
