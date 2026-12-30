/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126AbstractChannelIdentityComponentNecessity
public import LeanPool.CyclicCompressionKMS.C126FiniteFactorOrderTransport
public import LeanPool.CyclicCompressionKMS.C126ActualCorrectedRisk
public import LeanPool.CyclicCompressionKMS.C126QuantumJordanMixtureDraft

/-!
# Actual finite correlated-catalytic reachability and universal necessity

Channels use the literal source-first order S×C → T×C. The finite catalyst
index type, ordinary continuous representation, density and complex-linear
CPTP map are unrestricted existential choices. Exact return concerns the
ENTIRE catalyst matrix. Correlations in the joint output are permitted.
Approximation concerns the actual emitted target marginal in traceNorm/2;
the catalyst type, dimension, representation and channel may change with ε.
-/

@[expose] public section

noncomputable section
namespace C126OperationalReachability
open C126AbstractChannelIdentityComponentNecessity
  (original_cptp_retained_target_invariance_on_identityComponent)

open Matrix C126TypedCyclicDraft C126TypedCyclicPhysicalRealization
open C126HaarOrbitDataDraft C126AbstractCPTPKraus
open C126ContinuousCyclicCorrelation C126ActualCorrectedRisk C126TraceNormCore
open C126FiniteFactorOrderTransport
open scoped BigOperators Matrix MatrixOrder ComplexOrder Topology Kronecker
attribute [local instance] Classical.propDecidable

variable {G S T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Ordinary continuous unitary representations are the accepted matrix Rep
with their literal underlying matrices and no projective law. -/
def ordinaryRep {A : Type} [Fintype A] [DecidableEq A]
    (U : G →* Matrix.unitaryGroup A ℂ) (hU : Continuous U) : Rep G A where
  matrix g := (U g : Matrix A A ℂ)
  one := by simp only [map_one, Matrix.UnitaryGroup.one_val]
  mul g k := by simp only [map_mul, Matrix.UnitaryGroup.mul_val]
  unitary g := (U g).property
  continuous := continuous_subtypeVal.comp hU

/-- The full stabilizer intersection Hρ∩G₀ ⊆ Hσ. No connectedness of Hρ
and no one-parameter/charge/offblock condition is supplied. -/
def IdentityCriterion
    (US : G →* Matrix.unitaryGroup S ℂ)
    (UT : G →* Matrix.unitaryGroup T ℂ) (ρ : Matrix S S ℂ) (σ : Matrix T T ℂ) : Prop :=
  ∀ g : G, g ∈ Subgroup.connectedComponentOfOne G →
    conjugate (US g : Matrix S S ℂ) ρ = ρ →
    conjugate (UT g : Matrix T T ℂ) σ = σ

/-- Actual exact correlated-catalytic reachability over arbitrary finite
catalyst types and arbitrary complex-linear CPTP maps. The all-group covariance
identity holds on ALL complex operators; the entire catalyst is returned. -/
def ExactReachable
    (US : G →* Matrix.unitaryGroup S ℂ)
    (UT : G →* Matrix.unitaryGroup T ℂ) (ρ : Matrix S S ℂ) (σ : Matrix T T ℂ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C),
    ∃ (UC : G →* Matrix.unitaryGroup C ℂ), Continuous UC ∧
    ∃ (τ : Matrix C C ℂ), Density τ ∧
    ∃ (Φ : Matrix (S × C) (S × C) ℂ →ₗ[ℂ] Matrix (T × C) (T × C) ℂ),
      CompletelyPositive Φ ∧ TracePreserving Φ ∧
      (∀ (g : G) (X : Matrix (S × C) (S × C) ℂ),
        Φ (((US g : Matrix S S ℂ) ⊗ₖ (UC g : Matrix C C ℂ)) * X *
            ((US g : Matrix S S ℂ) ⊗ₖ (UC g : Matrix C C ℂ))ᴴ) =
          ((UT g : Matrix T T ℂ) ⊗ₖ (UC g : Matrix C C ℂ)) * Φ X *
            ((UT g : Matrix T T ℂ) ⊗ₖ (UC g : Matrix C C ℂ))ᴴ) ∧
      C126NonnormalFiniteIndex.leftMarginal (Φ (ρ ⊗ₖ τ)) = τ ∧
      C126NonnormalFiniteIndex.rightMarginal (Φ (ρ ⊗ₖ τ)) = σ

/-- Arbitrarily accurate emitted target, permitting a different arbitrary
finite exact-return catalyst protocol at every positive tolerance. -/
def ApproxReachable
    (US : G →* Matrix.unitaryGroup S ℂ)
    (UT : G →* Matrix.unitaryGroup T ℂ) (ρ : Matrix S S ℂ) (σ : Matrix T T ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ' : Matrix T T ℂ,
    Density σ' ∧ ExactReachable US UT ρ σ' ∧ distance σ' σ < ε

section Necessity
variable (US : G →* Matrix.unitaryGroup S ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup T ℂ) (hUT : Continuous UT)
  (ρ : Matrix S S ℂ) (hρ : Density ρ)

include hUS hUT hρ in
/-- Universal necessity for the original source-first channel, using literal
factor-swap transport of CP, TP, covariance, product input and both marginals. -/
theorem exact_necessary (σ : Matrix T T ℂ) (h : ExactReachable US UT ρ σ) :
    IdentityCriterion US UT ρ σ := by
  rcases h with ⟨C, cF, cD, UC, hUC, τ, hτ, Φ, hCP, hTP, hcov, hreturn, hemit⟩
  let := cF
  let := cD
  intro g hg hsource
  have hr : C126ResidualSourceCovariance.traceRight
      (swapChannel Φ (τ ⊗ₖ ρ)) = τ := by
    rw [swapChannel_catalyst_marginal]
    exact hreturn
  have hc : ∀ k (X : Matrix (C × S) (C × S) ℂ),
      swapChannel Φ
          (((UC k : Matrix C C ℂ) ⊗ₖ (US k : Matrix S S ℂ)) * X *
            ((UC k : Matrix C C ℂ) ⊗ₖ (US k : Matrix S S ℂ))ᴴ) =
        ((UC k : Matrix C C ℂ) ⊗ₖ (UT k : Matrix T T ℂ)) *
          swapChannel Φ X *
            ((UC k : Matrix C C ℂ) ⊗ₖ (UT k : Matrix T T ℂ))ᴴ := by
    intro k X
    exact swapChannel_covariant Φ _ _ _ (hcov k) X
  have hi := original_cptp_retained_target_invariance_on_identityComponent
    (swapChannel Φ) (swapChannel_completelyPositive Φ hCP)
    (swapChannel_tracePreserving Φ hTP) ρ hρ.1 hρ.2 τ hτ.1 hτ.2 hr
    (ordinaryRep UC hUC) (ordinaryRep US hUS) (ordinaryRep UT hUT) hc g hg hsource
  rw [swapChannel_target_marginal, hemit] at hi
  exact hi

omit [DecidableEq T] in
theorem distance_symm (X Y : Mat T) : distance X Y = distance Y X := by
  unfold distance
  rw [show Y - X = -(X - Y) by abel, traceNorm_neg]

include hUS hUT hρ in
/-- Trace-norm closure of the universal necessity theorem. Each approximating
protocol can use a completely different finite catalyst; no common-dimensional
limit, uniform catalyst representation, or rank premise is imposed. -/
theorem approximate_necessary (σ : Matrix T T ℂ) (hσ : Density σ)
    (h : ApproxReachable US UT ρ σ) : IdentityCriterion US UT ρ σ := by
  intro g hg hsource
  let W : Matrix T T ℂ := (UT g : Matrix T T ℂ)
  have hW : Wᴴ * W = 1 := (ordinaryRep UT hUT).unitary g |>.1
  have hconj : Density (conjugate W σ) := conjugate_density W σ hW hσ
  have hzero : distance σ (conjugate W σ) = 0 := by
    apply le_antisymm
    · by_contra! hpos
      obtain ⟨ν, hν, hp, hclose⟩ := h (distance σ (conjugate W σ) / 4) (by positivity)
      have hinv : conjugate W ν = ν := exact_necessary US hUS UT hUT ρ hρ ν hp g hg hsource
      have hunit := distance_conjugate W ν σ hW
      rw [hinv] at hunit
      have ht := distance_triangle σ ν (conjugate W σ)
      rw [hunit, distance_symm σ ν] at ht
      nlinarith
    · exact div_nonneg (traceNorm_nonneg _) (by norm_num)
  exact ((C126QuantumJordanMixture.state_half_traceNorm_zero_iff σ
    (conjugate W σ) hσ hconj).mp hzero).symm

end Necessity
end C126OperationalReachability
