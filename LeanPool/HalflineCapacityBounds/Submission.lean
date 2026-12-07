/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandProposition
public import LeanPool.HalflineCapacityBounds.C112DRE11CapacityTransfer
public import LeanPool.HalflineCapacityBounds.C112DRE11UniformGap
public import LeanPool.HalflineCapacityBounds.C112Headline
public import LeanPool.HalflineCapacityBounds.SolutionDomain
public import LeanPool.HalflineCapacityBounds.SolutionFeasibility
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_continuumTheoremOne_verified.{u_1, u_2} :
    ∀ {ι : Type u_1} {κ : Type u_2} (c : HilbertBasis κ ℂ ↥C112.FullLine)
      (b : HilbertBasis ι ℂ ↥C112.PositiveMomentumL2),
      C112.Hilbert.positiveParticleTrace b
            (C112.Hilbert.positiveOperatorPart C112.ordinaryBackflow) ≤
          C112.Hilbert.positiveParticleTrace c
            (C112.Hilbert.positiveOperatorPart C112.correctedBackflow) ∧
        C112.ContinuumBackflowConclusion c C112.correctedBackflow ∧
          C112.ContinuumBackflowConclusion b C112.ordinaryBackflow :=
  _root_.C112.continuumTheoremOne_verified

public theorem problem_ordinaryBandCompression_injective :
    ∀ {a b : ℝ},
      0 ≤ a →
        a < b →
          Function.Injective (α := ↥(C112.BandL2 a b)) (β := ↥(C112.BandL2 a b))
            (⇑(C112.ordinaryBandCompression a b) : ↥(C112.BandL2 a b) → ↥(C112.BandL2 a b)) :=
  _root_.C112.ordinaryBandCompression_injective

public theorem problem_ordinaryBandCompression_nuclear.{u_1} :
    ∀ {ι : Type u_1} {a b : ℝ},
      0 ≤ a →
        ∀ (_e : HilbertBasis ι ℂ ↥C112.BandTimeL2),
          ∃ (u : ι → ↥(C112.BandL2 a b)) (v : ι → ↥(C112.BandL2 a b)),
            (Summable (α := ℝ) fun (i : ι) ↦ ‖u i‖ * ‖v i‖) ∧
              HasSum
                (fun (i : ι) ↦
                  -(2 * (↑Real.pi : ℂ))⁻¹ •
                    HAdd.hAdd (α := ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b)) (β :=
                      ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                      ((((InnerProductSpace.rankOne ℂ :
                                  ↥(C112.BandL2 a b) →
                                    ↥(C112.BandL2 a b) →L⋆[ℂ]
                                      ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                                (u i) :
                              ↥(C112.BandL2 a b) →L⋆[ℂ]
                                ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b)) :
                            ↥(C112.BandL2 a b) → ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                          (v i) :
                        ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                      ((((InnerProductSpace.rankOne ℂ :
                                  ↥(C112.BandL2 a b) →
                                    ↥(C112.BandL2 a b) →L⋆[ℂ]
                                      ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                                (v i) :
                              ↥(C112.BandL2 a b) →L⋆[ℂ]
                                ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b)) :
                            ↥(C112.BandL2 a b) → ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b))
                          (u i) :
                        ↥(C112.BandL2 a b) →L[ℂ] ↥(C112.BandL2 a b)))
                (C112.ordinaryBandCompression a b) :=
  _root_.C112.ordinaryBandCompression_nuclear

public theorem problem_ordinaryBandCompression_modes :
    ∀ {a b : ℝ},
      0 ≤ a →
        a < b →
          ∀ (n : ℕ),
            (∃ (v : Fin n → ↥(C112.BandL2 a b)) (c : Fin n → ℝ),
                Orthonormal ℂ v ∧
                  ∀ (i : Fin n),
                    0 < c i ∧
                      (C112.ordinaryBandCompression a b : ↥(C112.BandL2 a b) → ↥(C112.BandL2 a b))
                          (v i) =
                        (↑(c i) : ℂ) • v i) ∧
              ∃ (v : Fin n → ↥(C112.BandL2 a b)) (c : Fin n → ℝ),
                Orthonormal ℂ v ∧
                  ∀ (i : Fin n),
                    c i < 0 ∧
                      (C112.ordinaryBandCompression a b : ↥(C112.BandL2 a b) → ↥(C112.BandL2 a b))
                          (v i) =
                        (↑(c i) : ℂ) • v i :=
  _root_.C112.ordinaryBandCompression_modes

public theorem problem_physical_form_domain :
    ∀ (F : ↥C112PhysicalDomain.HalfL2),
      ((∃ g ∈ C112PhysicalDomain.weightedGraph, g.1 = F) ↔
          C112PhysicalDomain.secondMoment C112PhysicalDomain.halfline
                (↑(↑F : ℝ →ₘ[C112PhysicalDomain.halfline] ℂ) : ℝ → ℂ) ≠
              ⊤ ∧
            C112PhysicalDomain.secondMoment MeasureTheory.MeasureSpace.volume
                (C112PhysicalDomain.positionWavefunction F) ≠
              ⊤) ∧
        (∀ (W D : ↥C112PhysicalDomain.HalfL2),
            (F, W, D) ∈ C112PhysicalDomain.weightedGraph ↔
              (F, D) ∈ C112PhysicalDomain.sobolevGraph ∧
                ∀ᵐ (u : ℝ) ∂C112PhysicalDomain.halfline,
                  (↑(↑W : ℝ →ₘ[C112PhysicalDomain.halfline] ℂ) : ℝ → ℂ) u =
                    u • (↑(↑F : ℝ →ₘ[C112PhysicalDomain.halfline] ℂ) : ℝ → ℂ) u) ∧
          ∀ (W D : ↥C112PhysicalDomain.HalfL2),
            (F, W, D) ∈ C112PhysicalDomain.weightedGraph →
              @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                  (fun (q : ℝ) ↦ q ^ 2 * ‖C112PhysicalDomain.positionWavefunction F q‖ ^ 2)
                  MeasureTheory.MeasureSpace.volume ∧
                Eq (α := ℝ)
                  (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                    MeasureTheory.MeasureSpace.volume fun (q : ℝ) ↦
                    q ^ 2 * ‖C112PhysicalDomain.positionWavefunction F q‖ ^ 2)
                  (∫ (u : ℝ),
                    ‖(↑(↑D : ℝ →ₘ[C112PhysicalDomain.halfline] ℂ) : ℝ → ℂ) u‖ ^
                      2 ∂C112PhysicalDomain.halfline) :=
  _root_.C112PhysicalDomain.physical_form_domain

public theorem problem_normalized_orbital_uncertainty :
    ∀ (F : ↥C112Pilot.Feasibility.Model.DirichletCore.HL2),
      ‖F‖ = 1 →
        C112Pilot.Feasibility.Model.DirichletCore.extendedMoment
              C112Pilot.Feasibility.Model.HalflineGround.halfline
              (↑(↑F : ℝ →ₘ[C112Pilot.Feasibility.Model.HalflineGround.halfline] ℂ) : ℝ → ℂ) ≠
            ⊤ →
          C112Pilot.Feasibility.Model.DirichletCore.extendedMoment
                MeasureTheory.MeasureSpace.volume
                (C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F) ≠
              ⊤ →
            MeasureTheory.Integrable (ε := ℝ)
                (fun (u : ℝ) ↦
                  u ^ 2 *
                    ‖(↑(↑F : ℝ →ₘ[C112Pilot.Feasibility.Model.HalflineGround.halfline] ℂ) : ℝ → ℂ)
                          u‖ ^
                      2)
                C112Pilot.Feasibility.Model.HalflineGround.halfline ∧
              @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                  (fun (q : ℝ) ↦
                    q ^ 2 *
                      ‖C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F q‖ ^ 2)
                  MeasureTheory.MeasureSpace.volume ∧
                9 / 4 ≤
                  HMul.hMul (α := ℝ)
                    (∫ (u : ℝ),
                      u ^ 2 *
                        ‖(↑(↑F : ℝ →ₘ[C112Pilot.Feasibility.Model.HalflineGround.halfline] ℂ) :
                                ℝ → ℂ)
                              u‖ ^
                          2 ∂C112Pilot.Feasibility.Model.HalflineGround.halfline)
                    (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                      MeasureTheory.MeasureSpace.volume fun (q : ℝ) ↦
                      q ^ 2 *
                        ‖C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F q‖ ^ 2) :=
  _root_.C112Pilot.Feasibility.normalized_orbital_uncertainty

public theorem problem_normalized_orbital_attains :
    ∃ (F : ↥C112Pilot.Feasibility.Model.DirichletCore.HL2),
      ‖F‖ = 1 ∧
        MeasureTheory.Integrable (ε := ℝ)
            (fun (u : ℝ) ↦
              u ^ 2 *
                ‖(↑(↑F : ℝ →ₘ[C112Pilot.Feasibility.Model.HalflineGround.halfline] ℂ) : ℝ → ℂ)
                      u‖ ^
                  2)
            C112Pilot.Feasibility.Model.HalflineGround.halfline ∧
          @MeasureTheory.Integrable ℝ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              (fun (q : ℝ) ↦
                q ^ 2 * ‖C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F q‖ ^ 2)
              MeasureTheory.MeasureSpace.volume ∧
            HMul.hMul (α := ℝ)
                (∫ (u : ℝ),
                  u ^ 2 *
                    ‖(↑(↑F : ℝ →ₘ[C112Pilot.Feasibility.Model.HalflineGround.halfline] ℂ) : ℝ → ℂ)
                          u‖ ^
                      2 ∂C112Pilot.Feasibility.Model.HalflineGround.halfline)
                (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
                  MeasureTheory.MeasureSpace.volume fun (q : ℝ) ↦
                  q ^ 2 *
                    ‖C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F q‖ ^ 2) =
              9 / 4 :=
  _root_.C112Pilot.Feasibility.normalized_orbital_attains

public theorem problem_positive_density_budget_iff.{u_1} :
    ∀ {ι : Type u_1} (b : HilbertBasis ι ℂ ↥C112Pilot.Feasibility.Model.DirichletCore.HL2)
      (E₀ Q₀ : ℝ),
      0 < E₀ →
        0 ≤ Q₀ →
          ((∃ (G :
              ↥C112Pilot.Feasibility.Model.DirichletCore.HL2 →L[ℂ]
                ↥C112Pilot.Feasibility.Model.DirichletCore.HL2),
              G.IsPositive ∧
                (1 - G).IsPositive ∧
                  C112Pilot.Feasibility.Model.Hilbert.positiveParticleTrace b G = 1 ∧
                    C112Pilot.Feasibility.Model.DirichletCore.physicalEnergyTrace b G ≤
                        ENNReal.ofReal E₀ ∧
                      C112Pilot.Feasibility.Model.DirichletCore.physicalPositionTrace b G ≤
                        ENNReal.ofReal Q₀) ↔
            9 / 4 ≤ E₀ * Q₀) :=
  _root_.C112Pilot.Feasibility.positive_density_budget_iff

public theorem problem_uniform_exact_lower_sub_upper :
    ∀ (R : ℝ),
      10 ≤ R →
        R ≤ 30 →
          C112DRE11.nativeExactMinimumGap ≤ C112DRE11.lowerEnvelope R - C112DRE11.upperEnvelope R :=
  _root_.C112DRE11.uniform_exact_lower_sub_upper

public theorem problem_endpoint_30_exact_gap :
    C112DRE11.lowerEnvelope 30 - C112DRE11.upperEnvelope 30 = C112DRE11.nativeExactMinimumGap :=
  _root_.C112DRE11.endpoint_30_exact_gap

public theorem problem_uniform_lower_sub_upper :
    ∀ (R : ℝ),
      10 ≤ R →
        R ≤ 30 → C112DRE11.advertisedGap ≤ C112DRE11.lowerEnvelope R - C112DRE11.upperEnvelope R :=
  _root_.C112DRE11.uniform_lower_sub_upper

public theorem problem_exact_capacity_gap_from_native_bounds :
    ∀ (C1 C2 : ℝ → ℝ),
      (∀ (i : Fin 4) (R : ℝ),
          C112DRE11.lowerNode i.castSucc ≤ R →
            R ≤ C112DRE11.lowerNode i.succ → C112DRE11.lowerChord i R ≤ C1 R) →
        (∀ (i : Fin 4) (R : ℝ), 10 ≤ R → R ≤ 30 → C2 R ≤ C112DRE11.upperLine i R) →
          ∀ (R : ℝ), 10 ≤ R → R ≤ 30 → C112DRE11.nativeExactMinimumGap ≤ C1 R - C2 R :=
  _root_.C112DRE11.exact_capacity_gap_from_native_bounds
