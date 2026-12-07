/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualCentralWeightsNecessity
public import LeanPool.CyclicCompressionKMS.C126ConstructedFamilyPhysicalOutput

/-!
Current supervised status: focused kernel acceptance, before this comment-only
revision's complete cold validation. Actual pointwise physical target residual invariance from
ReturnedSource plus genuine additive Hermitian
charge/full-exponential/unitary/source-stabilizing intertwiner data. Physical-output dependency
has been root accepted at exact original pin. No desired output or target-stabilizer premise, no
kernel group/dilation existence claim.

Original draft wording and failures remain frozen in the case acceptance
evidence. Any remaining historical draft-status comment describes that earlier
development; current exact scope and prerequisites are those stated here.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126ActualTargetResidualNecessity

open C126ActualRecurrentPhysicalAssembly
open C126ActualCentralWeightsNecessity
open C126RecurrentInclusionTransport

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {C A B : Type*}
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- Exact equality from the supplied definitions, not a guessed API join.
Both lifts are X tensor I, and both duals are W† (X tensor I) W. -/
theorem dual_eq_restrictedDual
    {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E]
    (w : Matrix (R × E) R ℂ) (X : Op R) :
    C126FaithfulSector.dual w X = restrictedDual w X := by
  rfl

omit [DecidableEq C] in
/-- Rectangular cyclic trace pairs extension and compression, without a
support, density, stationarity, isometry or Hermiticity premise. -/
theorem trace_extend_pairing
    {R : Type*} [Fintype R]
    (J : Matrix C R ℂ) (ρ : Op R) (Z : Op C) :
    Matrix.trace (extend J ρ * Z) = Matrix.trace (ρ * compress J Z) := by
  classical
  calc
    Matrix.trace (extend J ρ * Z) = Matrix.trace (Z * extend J ρ) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ * compress J Z) :=
      C126ResidualSourceCovariance.sandwich_trace J ρ Z

/-- Every actual stationary density is in the ALL-stationary-state recurrent
join. Its actual compression is a density, reconstructs the full input, and is
trace-stationary for the actual restricted W. No supportedness is supplied. -/
theorem actual_stationary_compression
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (τ : Op C) (hτ : C126RecurrentFaithfulMixture.StationaryDensity d.Phi τ) :
    C126FaithfulSector.Density (compress d.inclusion τ) ∧
      extend d.inclusion (compress d.inclusion τ) = τ ∧
      (∀ Z : Op d.RecurrentIndex,
        Matrix.trace (compress d.inclusion τ *
          C126FaithfulSector.dual d.restrictedW Z) =
            Matrix.trace (compress d.inclusion τ * Z)) := by
  have hrange : LinearMap.range τ.mulVecLin ≤
      LinearMap.range d.inclusion.mulVecLin := by
    rw [d.inclusion_range]
    exact le_iSup (fun ρ : C126RecurrentFaithfulMixture.FixedDensity d.Phi =>
      LinearMap.range ρ.val.mulVecLin) ⟨τ, hτ⟩
  have hreconstruct : extend d.inclusion (compress d.inclusion τ) = τ :=
    C126RecurrentFaithfulMixture.reconstruct_from_range
      d.inclusion d.inclusion_isometry τ hτ.1.isHermitian hrange
  refine ⟨⟨hτ.1.conjTranspose_mul_mul_same d.inclusion, ?_⟩,
    hreconstruct, ?_⟩
  · exact (C126RecurrentFaithfulMixture.compression_trace_of_range
      d.inclusion d.inclusion_isometry τ hrange).trans hτ.2.1
  · intro Z
    have hdual := d.compressed_actual_dual (extend d.inclusion Z)
    rw [compress_extend d.inclusion d.inclusion_isometry Z] at hdual
    calc
      Matrix.trace (compress d.inclusion τ *
          C126FaithfulSector.dual d.restrictedW Z) =
          Matrix.trace (compress d.inclusion τ *
            compress d.inclusion (d.actualWᴴ *
              lift (E := B × A) (extend d.inclusion Z) * d.actualW)) := by
        rw [dual_eq_restrictedDual, hdual]
      _ = Matrix.trace (extend d.inclusion (compress d.inclusion τ) *
          (d.actualWᴴ * lift (E := B × A) (extend d.inclusion Z) * d.actualW)) :=
        (trace_extend_pairing d.inclusion (compress d.inclusion τ) _).symm
      _ = Matrix.trace (τ *
          (d.actualWᴴ * lift (E := B × A) (extend d.inclusion Z) * d.actualW)) := by
        rw [hreconstruct]
      _ = Matrix.trace (d.Phi τ * extend d.inclusion Z) :=
        (d.actual_trace_duality τ (extend d.inclusion Z)).symm
      _ = Matrix.trace (τ * extend d.inclusion Z) := by rw [hτ.2.2]
      _ = Matrix.trace (extend d.inclusion (compress d.inclusion τ) *
          extend d.inclusion Z) := by rw [hreconstruct]
      _ = Matrix.trace (compress d.inclusion τ *
          compress d.inclusion (extend d.inclusion Z)) :=
        trace_extend_pairing d.inclusion (compress d.inclusion τ) _
      _ = Matrix.trace (compress d.inclusion τ * Z) := by
        rw [compress_extend d.inclusion d.inclusion_isometry Z]

omit [DecidableEq C] in
/-- FULL embedded weights are exactly compressed weights for every full input.
No reconstruction or recurrent-invariance premise is required for this identity. -/
theorem compressed_weight_eq_full_weight
    {R : Type*} [Fintype R]
    (J : Matrix C R ℂ) (τ : Op C) (p : Op R) :
    Matrix.trace (p * compress J τ) = Matrix.trace (extend J p * τ) := by
  classical
  calc
    Matrix.trace (p * compress J τ) = Matrix.trace (τ * extend J p) :=
      (C126ResidualSourceCovariance.sandwich_trace J p τ).symm
    _ = Matrix.trace (extend J p * τ) := Matrix.trace_mul_comm _ _

omit [DecidableEq C] in
/-- Exact complementary-output restriction from WJ=(J tensor I)w. Partial
trace over the system cancels J†J; this is an actual map identity for every ρ,
not an equality of the two desired stationary outputs supplied as a premise. -/
theorem actual_complement_restriction
    {R E : Type*} [Fintype R] [Fintype E]
    [DecidableEq R] [DecidableEq E]
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1)
    (W : Matrix (C × E) C ℂ) (w : Matrix (R × E) R ℂ)
    (hnoLeak : W * J = lift (E := E) J * w) (ρ : Op R) :
    C126ActualStationaryComplementCenter.actualComplement W (extend J ρ) =
      C126ActualStationaryComplementCenter.actualComplement w ρ := by
  classical
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro D
  have houtput : W * extend J ρ * Wᴴ = (W * J) * ρ * (W * J)ᴴ := by
    simp only [extend, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have hobservable :
      (lift (E := E) J)ᴴ * ((1 : Op C) ⊗ₖ D) * lift (E := E) J =
        (1 : Op R) ⊗ₖ D := by
    change (J ⊗ₖ (1 : Op E))ᴴ * ((1 : Op C) ⊗ₖ D) *
      (J ⊗ₖ (1 : Op E)) = (1 : Op R) ⊗ₖ D
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, hJ]
  calc
    Matrix.trace (D * C126ActualStationaryComplementCenter.actualComplement
        W (extend J ρ)) =
        Matrix.trace (((1 : Op C) ⊗ₖ D) * (W * extend J ρ * Wᴴ)) :=
      C126ResidualSourceCovariance.trace_traceLeft D _
    _ = Matrix.trace (ρ * ((W * J)ᴴ * ((1 : Op C) ⊗ₖ D) * (W * J))) := by
      rw [houtput]
      exact C126ResidualSourceCovariance.sandwich_trace (W * J) ρ _
    _ = Matrix.trace (ρ * (wᴴ *
        ((lift (E := E) J)ᴴ * ((1 : Op C) ⊗ₖ D) * lift (E := E) J) * w)) := by
      rw [hnoLeak]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (ρ * (wᴴ * ((1 : Op R) ⊗ₖ D) * w)) := by
      rw [hobservable]
    _ = Matrix.trace (((1 : Op R) ⊗ₖ D) * (w * ρ * wᴴ)) :=
      (C126ResidualSourceCovariance.sandwich_trace w ρ _).symm
    _ = Matrix.trace (D * C126ActualStationaryComplementCenter.actualComplement w ρ) :=
      (C126ResidualSourceCovariance.trace_traceLeft D _).symm

/-- Pointwise SAME-family join. Stationarity and both actual compressed states
are derived from ReturnedSource and the residual physical equations. The full
weight equality is the accepted theorem, transported by exact cyclic trace.
CONDITIONAL on adoption of the pinned any-family physical-output dependency. -/
theorem actual_rotated_restricted_complement_eq
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge) :
    C126ActualStationaryComplementCenter.actualComplement d.restrictedW
        (compress d.inclusion (sym.UC * d.tau0 * sym.UCᴴ)) =
      C126ActualStationaryComplementCenter.actualComplement d.restrictedW
        (compress d.inclusion d.tau0) := by
  have hrot := actual_returned_state_central_weights d charge sym
  have h0 := actual_stationary_compression d d.tau0 d.initial_stationary
  have h1 := actual_stationary_compression d
    (sym.UC * d.tau0 * sym.UCᴴ) hrot.1
  apply C126ConstructedFamilyPhysicalOutput.actual_complement_eq_of_same_minimal_family_weights
    d.faithfulState d.faithfulState_posDef d.restrictedW
    d.actual_support_restriction.2.2 d.restricted_trace_stationarity
    (actualCentralFamily d) (actualCentralFamily_spec d).1
    (actualCentralFamily_spec d).2.2
    (compress d.inclusion (sym.UC * d.tau0 * sym.UCᴴ))
    (compress d.inclusion d.tau0) h1.2.2 h0.2.2
  intro p hp
  calc
    Matrix.trace (p * compress d.inclusion (sym.UC * d.tau0 * sym.UCᴴ)) =
        Matrix.trace (extend d.inclusion p * (sym.UC * d.tau0 * sym.UCᴴ)) :=
      compressed_weight_eq_full_weight d.inclusion _ p
    _ = Matrix.trace (extend d.inclusion p * d.tau0) := hrot.2 p hp
    _ = Matrix.trace (p * compress d.inclusion d.tau0) :=
      (compressed_weight_eq_full_weight d.inclusion d.tau0 p).symm

/-- The actual physical target, for any actual stationary density, is precisely
the reference partial trace of the actual restricted complement. Both the
actual W/purification map equality and the support restriction are proved
upstream; no target postprocessing identity is supplied by the caller. -/
theorem actual_target_from_restricted_complement
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (τ : Op C) (hτ : C126RecurrentFaithfulMixture.StationaryDensity d.Phi τ) :
    C126ResidualSourceCovariance.targetOutput d.eta d.V τ =
      C126StationaryComplementaryOutput.traceAncilla
        (C126ActualStationaryComplementCenter.actualComplement d.restrictedW
          (compress d.inclusion τ)) := by
  have hreconstruct := (actual_stationary_compression d τ hτ).2.1
  calc
    C126ResidualSourceCovariance.targetOutput d.eta d.V τ =
        C126StationaryComplementaryOutput.targetOutput d.actualW τ :=
      (C126ResidualSourceCovariance.psd_actual_target_map
        d.eta d.source_psd d.V τ).symm
    _ = C126StationaryComplementaryOutput.traceAncilla
        (C126ActualStationaryComplementCenter.actualComplement d.actualW τ) :=
      C126StationaryComplementaryOutput.targetOutput_eq_traceAncilla_traceSystem d.actualW τ
    _ = C126StationaryComplementaryOutput.traceAncilla
        (C126ActualStationaryComplementCenter.actualComplement d.actualW
          (extend d.inclusion (compress d.inclusion τ))) := by
      rw [hreconstruct]
    _ = C126StationaryComplementaryOutput.traceAncilla
        (C126ActualStationaryComplementCenter.actualComplement d.restrictedW
          (compress d.inclusion τ)) :=
      congrArg C126StationaryComplementaryOutput.traceAncilla
        (actual_complement_restriction d.inclusion d.inclusion_isometry
          d.actualW d.restrictedW d.actual_support_restriction.2.1 _)

/-- Historical development note before the 2026-11-26 pinned build.
Actual pointwise residual-target necessity for the returned catalyst.
The only physical hypotheses are those of d, charge and sym. In particular,
no desired weight/output equality, separation or target stabilizer is a premise.
CONDITIONAL on adoption of the pinned any-family physical-output dependency;
this uncompiled statement asserts no Lie coverage or dilation-existence result. -/
theorem actual_pointwise_target_residual_invariance
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge) :
    sym.UB * C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 * sym.UBᴴ =
      C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 := by
  have hrot := (actual_returned_state_central_weights d charge sym).1
  calc
    sym.UB * C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 * sym.UBᴴ =
        C126ResidualSourceCovariance.targetOutput d.eta d.V
          (sym.UC * d.tau0 * sym.UCᴴ) :=
      (C126ResidualSourceCovariance.actual_target_covariance d.eta d.V
        sym.UC sym.UA sym.UB sym.catalyst_left_unitary sym.source_stabilizes
          sym.physical_intertwining d.tau0).symm
    _ = C126ResidualSourceCovariance.targetOutput d.eta d.V d.tau0 := by
      rw [actual_target_from_restricted_complement d _ hrot,
        actual_target_from_restricted_complement d d.tau0 d.initial_stationary]
      exact congrArg C126StationaryComplementaryOutput.traceAncilla
        (actual_rotated_restricted_complement_eq d charge sym)

end C126ActualTargetResidualNecessity

-- Ordinary rooted audit REQUESTS ONLY. They have not been executed.
