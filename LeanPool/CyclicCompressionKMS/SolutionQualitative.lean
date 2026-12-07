/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
-- Modified for Lean Pool integration.

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Matrix

public import LeanPool.CyclicCompressionKMS.C126AbstractCPTPKraus
public import LeanPool.CyclicCompressionKMS.C126ContinuousWholeCatalystSeparability
import LeanPool.CyclicCompressionKMS.C126QualitativeOperationalClassification
public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyProductDraft
public import LeanPool.CyclicCompressionKMS.C126TraceNormCore
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicActualReturn
public import LeanPool.CyclicCompressionKMS.C126TypedCyclicPhysicalRealization

/-!
# Qualitative classification for compact-group catalysis

Theorem 1 in §2 of the C126 v0.6 manuscript assumes a compact Lie group. The pinned Lean
development generalizes it to compact, locally connected Hausdorff topological groups.
The four declarations in the classification below extend that formulation by omitting the
Hausdorff hypothesis.
-/

@[expose] public section
noncomputable section
namespace C126Qualitative

open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder
attribute [local instance] Classical.propDecidable

/-- Complex square matrices on an index type. -/
abbrev Op (A : Type) := Matrix A A ℂ

/-- A positive semidefinite matrix of trace one. -/
def Density {A : Type} [Fintype A] (X : Op A) : Prop :=
  C126TypedCyclicPhysicalRealization.Density X

/-- Half the sum of the singular values of the matrix difference. -/
def traceDistance {A : Type} [Fintype A] (X Y : Op A) : ℝ :=
  C126TraceNormCore.traceNorm (X - Y) / 2

/-- The state of the target alone, obtained by tracing out the catalyst. -/
def targetMarginal {T C : Type} [Fintype C] (ω : Op (T × C)) : Op T :=
  Matrix.of (C126TypedCyclicDraft.rightTrace ω)

/-- The state of the catalyst alone, obtained by tracing out the target. -/
def catalystMarginal {T C : Type} [Fintype T] (ω : Op (T × C)) : Op C :=
  Matrix.of (C126TypedCyclicDraft.leftTrace ω)

/-- Finite convex mixtures of density products across target and whole catalyst. -/
def Separable {T C : Type} [Fintype T] [Fintype C] (ω : Op (T × C)) : Prop :=
  C126ContinuousWholeCatalystSeparability.Separable ω

/-- The von Neumann entropy given by the real part of the trace of the spectral function `x ↦ -x log
x`. -/
def entropy {A : Type} [Fintype A] [DecidableEq A] (X : Op A) : ℝ :=
  C126QuantumEntropy.entropy X

/-- Von Neumann mutual information of the target and the entire catalyst. -/
def mutualInformation {T C : Type} [Fintype T] [Fintype C] (ω : Op (T × C)) : ℝ :=
  C126QuantumEntropy.mutualInformation ω

/-- Apply the channel to every block of the reference-extended operator. -/
def amplify {A B W : Type} (Φ : Op A →ₗ[ℂ] Op B) (Z : Op (W × A)) : Op (W × B) :=
  C126TypedCyclicPhysicalRealization.amplify Φ Z

/-- The condition that the channel and every finite reference amplification preserve positive
semidefiniteness. -/
def CompletelyPositive {A B : Type} (Φ : Op A →ₗ[ℂ] Op B) : Prop :=
  C126AbstractCPTPKraus.CompletelyPositive Φ

/-- The condition that the map preserves the trace of every input matrix. -/
def TracePreserving {A B : Type} [Fintype A] [Fintype B] (Φ : Op A →ₗ[ℂ] Op B) : Prop :=
  C126AbstractCPTPKraus.TracePreserving Φ

variable {G S T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- The entire source stabilizer inside the ambient identity component fixes the target. -/
def IdentityCriterion (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  ∀ g : G, g ∈ Subgroup.connectedComponentOfOne G →
    (US g : Op S) * ρ * (US g : Op S)ᴴ = ρ →
    (UT g : Op T) * σ * (UT g : Op T)ᴴ = σ

/-- An unrestricted finite protocol with exact return of the whole catalyst.
The predicate P describes the catalyst input and the joint output of this same map. -/
def HasProtocol (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (P : ∀ (C : Type) [Fintype C] [DecidableEq C], Op C → Op (T × C) → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C),
    ∃ (UC : G →* Matrix.unitaryGroup C ℂ), Continuous UC ∧
    ∃ (τ : Op C), Density τ ∧
    ∃ (Φ : Op (S × C) →ₗ[ℂ] Op (T × C)),
      CompletelyPositive Φ ∧ TracePreserving Φ ∧
      (∀ (g : G) (X : Op (S × C)),
        Φ (((US g : Op S) ⊗ₖ (UC g : Op C)) * X * ((US g : Op S) ⊗ₖ (UC g : Op C))ᴴ) =
          ((UT g : Op T) ⊗ₖ (UC g : Op C)) * Φ X * ((UT g : Op T) ⊗ₖ (UC g : Op C))ᴴ) ∧
      catalystMarginal (Φ (ρ ⊗ₖ τ)) = τ ∧ P C τ (Φ (ρ ⊗ₖ τ))

/-- Exact target reachability by a finite covariant channel that returns the entire catalyst state.
-/
def ExactReachable (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  HasProtocol US UT ρ (fun _ _ _ _ ω => targetMarginal ω = σ)

/-- At each positive tolerance the finite protocol may be chosen anew. -/
def ApproxReachable (US : G →* Matrix.unitaryGroup S ℂ) (UT : G →* Matrix.unitaryGroup T ℂ)
    (ρ : Op S) (σ : Op T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ' : Op T, Density σ' ∧ ExactReachable US UT ρ σ' ∧ traceDistance σ' σ < ε

open C126ActualG0FiniteIndexCyclicBindingDraft
attribute [local instance] C126ActualG0FullRankPhysicalSufficiency.identityComponentCompact
  C126ActualG0FullRankPhysicalSufficiency.identityComponentMeasurable
  C126ActualG0FullRankPhysicalSufficiency.identityComponentBorel
  C126ActualG0FullRankPhysicalSufficiency.identityComponentFiniteIndex
  C126ActualG0FiniteIndexCyclicBindingDraft.identityCosetFintype

section Classification

variable {A : Type} [Fintype A] {d : ℕ} [CompactSpace G] [T2Space G] [LocallyConnectedSpace G]
variable (US : G →* Matrix.unitaryGroup (Fin d) ℂ) (hUS : Continuous US)
  (UT : G →* Matrix.unitaryGroup A ℂ) (hUT : Continuous UT)
  (ρ : Op (Fin d)) (hd : 0 < d) (hρ : Density ρ) (σ : Op A) (hσ : Density σ)
include hUS hUT hd hρ hσ

omit [T2Space G] in
/-- Generalization of Theorem 1, Eq. (5), to compact, locally connected topological groups.
The closure criterion applies to every target density. -/
theorem approximate_reachable_iff :
    ApproxReachable US UT ρ σ ↔ IdentityCriterion US UT ρ σ := by
  exact C126QualitativeOperationalClassification.approximate_reachable_iff
    US hUS UT hUT ρ hd hρ σ hσ

omit [T2Space G] in
/-- Generalization of the exact reachability clause of Theorem 1 to compact, locally connected
topological groups. A positive-definite target is exactly reachable iff it satisfies the criterion.
-/
theorem positiveDefinite_exact_reachable_iff (hfull : σ.PosDef) :
    ExactReachable US UT ρ σ ↔ IdentityCriterion US UT ρ σ := by
  exact C126QualitativeOperationalClassification.positiveDefinite_exact_reachable_iff
    US hUS UT hUT ρ hd hρ σ hσ hfull

omit [T2Space G] in
/-- Generalization of the separable approximation clause of Theorem 1 to compact, locally connected
topological groups. Independent tolerances bound target error and the separable output's distance
to the product of its actual target marginal with the exactly returned whole catalyst. -/
theorem approximate_separable_small_correlation
    (hH : IdentityCriterion US UT ρ σ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    HasProtocol US UT ρ (fun _ _ _ τ ω =>
      Density ω ∧ Separable ω ∧ traceDistance (targetMarginal ω) σ < ε ∧
        traceDistance ω (targetMarginal ω ⊗ₖ τ) < δ) := by
  obtain ⟨_, hcorr, hemit⟩ := ambient_errors_tendsto_zero US hUS UT hUT ρ σ hd hρ hσ hH
  obtain ⟨m, htarget, hjoint⟩ :=
    (((tendsto_order.mp hemit).2 ε hε).and ((tendsto_order.mp hcorr).2 δ hδ)).exists
  refine ⟨AmbientCatalyst (G := G) (d := d) (T := A) m, inferInstance, inferInstance,
    ambientCatalystHom US hUS UT hUT m, ambientCatalystHom_continuous US hUS UT hUT m,
    ambientTau US hUS UT hUT ρ σ hd hρ m, ambientTau_density US hUS UT hUT ρ σ hd hρ hσ m,
    ambientChannel US hUS UT hUT ρ σ m, ?_, ?_, ambientChannel_covariant US hUS UT hUT ρ σ hd hσ m,
    ambient_whole_return US hUS UT hUT ρ σ hd hρ hσ m,
    ambientOutput_density US hUS UT hUT ρ σ hd hρ hσ m,
    ambientOutput_separable US hUS UT hUT ρ σ hd hρ hσ m, htarget, hjoint⟩
  · intro W _ Z hZ
    exact C126ActualG0FullRankPhysicalSufficiency.ambientChannel_completely_positive
      US hUS UT hUT ρ σ m W Z hZ
  · exact C126ActualG0FullRankPhysicalSufficiency.ambientChannel_trace US hUS UT hUT ρ hd σ hσ m

omit [T2Space G] in
/-- Generalization of the exact, small mutual information clause of Theorem 1 to compact, locally
connected topological groups. A single exact finite protocol gives separability and both arbitrarily
small trace-distance correlation and mutual information with the whole catalyst. -/
theorem positiveDefinite_exact_separable_small_information
    (hfull : σ.PosDef) (hH : IdentityCriterion US UT ρ σ) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    HasProtocol US UT ρ (fun _ _ _ τ ω =>
      Density ω ∧ targetMarginal ω = σ ∧ Separable ω ∧ traceDistance ω (σ ⊗ₖ τ) < δ ∧
        0 ≤ mutualInformation ω ∧ mutualInformation ω < η) := by
  obtain ⟨m, ν, _, _, _, _, _, hUC, hτ, _, hCP, hTP, hCov, _, _, hJoint,
      hReturn, hEmit, hSep, hDistance, hNonneg, hInfo⟩ :=
    C126ActualG0FullRankInformationSufficiency.fullRank_exact_physical_small_mutualInformation
      US hUS UT hUT ρ hd hρ σ hσ hfull hH δ η hδ hη
  refine ⟨AmbientCatalyst (G := G) (d := d) (T := A) m, inferInstance, inferInstance,
    ambientCatalystHom US hUS UT hUT m, hUC, ambientTau US hUS UT hUT ρ ν hd hρ m, hτ,
    ambientChannel US hUS UT hUT ρ ν m, ?_, hTP, hCov, hReturn, hJoint, hEmit, hSep, hDistance,
    hNonneg, hInfo⟩
  intro W _ Z hZ
  exact hCP W Z hZ

end Classification
end C126Qualitative
end
end
