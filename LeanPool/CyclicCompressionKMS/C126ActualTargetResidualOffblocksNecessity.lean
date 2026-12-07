/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualTargetResidualNecessity

/-!+# C126: actual pointwise target invariance from full central offblocks

The offblock hypothesis is an explicit intermediate interface for the SAME
actually constructed central family. It is not an end-to-end necessity claim.
The proof needs no additive charge or exponential representation: actual
recurrence, individual central weights, and target invariance follow from
ordinary physical unitary/source-stabilizing intertwiner equations and the
displayed full-space offblocks. No Lie coverage or dilation existence is asserted.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126ActualTargetResidualOffblocksNecessity

open C126ActualRecurrentPhysicalAssembly
open C126ActualCentralWeightsNecessity
open C126ActualTargetResidualNecessity
open C126RecurrentInclusionTransport

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {C A B : Type*}
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- Charge-free actual recurrence and EACH individual central weight. The
full-space offblocks are supplied for the one actual family, then compressed;
completeness and the two derived inclusion intertwinings yield full embedded
commutation. Weight preservation holds for every full matrix, not just tau0. -/
theorem actual_individual_central_weights_of_full_offblocks
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hUCleft : UCᴴ * UC = 1) (hUCright : UC * UCᴴ = 1)
    (hUBleft : UBᴴ * UB = 1)
    (hsource : UA * d.eta * UAᴴ = d.eta)
    (hinter : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA))
    (hoff : ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → extend d.inclusion p * UC * extend d.inclusion q = 0) :
    C126ResidualActualRecurrentUnitaryAction.RecurrentActionPacket d.Phi UC ∧
    (∀ p ∈ actualCentralFamily d,
      p * actualRestrictedAction d UC = actualRestrictedAction d UC * p) ∧
    (∀ p ∈ actualCentralFamily d,
      extend d.inclusion p * UC = UC * extend d.inclusion p) ∧
    (∀ p ∈ actualCentralFamily d, ∀ tau : Op C,
      Matrix.trace (extend d.inclusion p * (UC * tau * UCᴴ)) =
        Matrix.trace (extend d.inclusion p * tau)) := by
  have action := C126ResidualActualRecurrentUnitaryAction.actual_recurrent_unitary_action
    d.eta d.V UC UA UB hUCleft hUCright hUBleft hsource hinter
  have hf : UC * d.inclusion = d.inclusion * actualRestrictedAction d UC :=
    action.intertwining
  have hb : UCᴴ * d.inclusion = d.inclusion * (actualRestrictedAction d UC)ᴴ :=
    action.adjoint_intertwining
  have hcompressed : ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → p * actualRestrictedAction d UC * q = 0 := by
    intro p hp q hq hpq
    exact compress_full_offblock d.inclusion d.inclusion_isometry UC p q
      (hoff p hp q hq hpq)
  have hcomm : ∀ p ∈ actualCentralFamily d,
      p * actualRestrictedAction d UC = actualRestrictedAction d UC * p := by
    intro p hp
    exact complete_offblocks_commute (actualCentralFamily d)
      (actualCentralFamily_spec d).2.2 (actualRestrictedAction d UC) hcompressed p hp
  have hfull : ∀ p ∈ actualCentralFamily d,
      extend d.inclusion p * UC = UC * extend d.inclusion p := by
    intro p hp
    exact extend_commutes_of_two_intertwinings d.inclusion UC
      (actualRestrictedAction d UC) p hf hb (hcomm p hp)
  refine ⟨action, hcomm, hfull, ?_⟩
  intro p hp tau
  exact trace_weight_of_commutation (extend d.inclusion p) UC tau hUCleft (hfull p hp)

/-- The accepted SAME-family complementary-output theorem applies to the
actual stationary compressions. Their stationarity and their individual weight
equalities are derived here, with no charge or exponential premise. -/
theorem actual_rotated_restricted_complement_eq_of_full_offblocks
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hUCleft : UCᴴ * UC = 1) (hUCright : UC * UCᴴ = 1)
    (hUBleft : UBᴴ * UB = 1)
    (hsource : UA * d.eta * UAᴴ = d.eta)
    (hinter : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA))
    (hoff : ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → extend d.inclusion p * UC * extend d.inclusion q = 0) :
    C126ActualStationaryComplementCenter.actualComplement d.restrictedW
        (compress d.inclusion (UC * d.tau0 * UCᴴ)) =
      C126ActualStationaryComplementCenter.actualComplement d.restrictedW
        (compress d.inclusion d.tau0) := by
  have weights := actual_individual_central_weights_of_full_offblocks
    d UC UA UB hUCleft hUCright hUBleft hsource hinter hoff
  have hrot := weights.1.density_forward d.tau0 d.initial_stationary
  have h0 := actual_stationary_compression d d.tau0 d.initial_stationary
  have h1 := actual_stationary_compression d (UC * d.tau0 * UCᴴ) hrot
  apply C126ConstructedFamilyPhysicalOutput.actual_complement_eq_of_same_minimal_family_weights
    d.faithfulState d.faithfulState_posDef d.restrictedW
    d.actual_support_restriction.2.2 d.restricted_trace_stationarity
    (actualCentralFamily d) (actualCentralFamily_spec d).1
    (actualCentralFamily_spec d).2.2
    (compress d.inclusion (UC * d.tau0 * UCᴴ))
    (compress d.inclusion d.tau0) h1.2.2 h0.2.2
  intro p hp
  calc
    Matrix.trace (p * compress d.inclusion (UC * d.tau0 * UCᴴ)) =
        Matrix.trace (extend d.inclusion p * (UC * d.tau0 * UCᴴ)) :=
      compressed_weight_eq_full_weight d.inclusion _ p
    _ = Matrix.trace (extend d.inclusion p * d.tau0) := weights.2.2.2 p hp d.tau0
    _ = Matrix.trace (p * compress d.inclusion d.tau0) :=
      (compressed_weight_eq_full_weight d.inclusion d.tau0 p).symm

/-- Actual pointwise physical target invariance, conditional only on the
explicit full central offblock interface and the displayed physical equations.
No charge, exponential, desired target equality or target stabilizer is assumed.
Only the unitary equations used by the accepted transport are required. -/
theorem actual_target_residual_invariance_of_full_offblocks
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (UC : Op C) (UA : Op A) (UB : Op B)
    (hUCleft : UCᴴ * UC = 1) (hUCright : UC * UCᴴ = 1)
    (hUBleft : UBᴴ * UB = 1)
    (hsource : UA * d.eta * UAᴴ = d.eta)
    (hinter : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA))
    (hoff : ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → extend d.inclusion p * UC * extend d.inclusion q = 0) :
    UB * C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 * UBᴴ =
      C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 := by
  have action := C126ResidualActualRecurrentUnitaryAction.actual_recurrent_unitary_action
    d.eta d.V UC UA UB hUCleft hUCright hUBleft hsource hinter
  have hrot := action.density_forward d.tau0 d.initial_stationary
  calc
    UB * C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 * UBᴴ =
        C126ResidualSourceCovariance.targetOutput d.eta d.V (UC * d.tau0 * UCᴴ) :=
      (C126ResidualSourceCovariance.actual_target_covariance d.eta d.V
        UC UA UB hUCleft hsource hinter d.tau0).symm
    _ = C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 := by
      rw [actual_target_from_restricted_complement d _ hrot,
        actual_target_from_restricted_complement d d.tau0 d.initial_stationary]
      exact congrArg C126StationaryComplementaryOutput.traceAncilla
        (actual_rotated_restricted_complement_eq_of_full_offblocks
          d UC UA UB hUCleft hUCright hUBleft hsource hinter hoff)

end C126ActualTargetResidualOffblocksNecessity
