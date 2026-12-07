/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualRecurrentPhysicalAssembly
public import LeanPool.CyclicCompressionKMS.C126MinimalActualCentralProjectionFamily
public import LeanPool.CyclicCompressionKMS.C126ResidualActualRecurrentUnitaryAction

/-!
# Central weights for the recurrent physical assembly

The construction uses the same recurrent family, full-charge powers and
exponentials, actual residual recurrence, and individual embedded central
commutation and weights. Additive charge, exponential, unitary, and
source-stabilizing intertwiner data remain explicit assumptions. Existence
of the Lie or dilation data is outside this module's scope.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126ActualCentralWeightsNecessity

open C126ActualRecurrentPhysicalAssembly
open C126RecurrentInclusionTransport
open C126MinimalActualCentralProjectionFamily

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {C A B : Type*}
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- Exactly the fixed algebra of d's actual faithful restricted channel. -/
noncomputable def actualFixedAlgebra
    (d : ReturnedSource (C := C) (A := A) (B := B)) :
    StarSubalgebra ℂ (Op d.RecurrentIndex) :=
  C126FixedAlgebraKrausCommutant.fixedStarSubalgebra
    d.faithfulState d.faithfulState_posDef d.restrictedW
    d.actual_support_restriction.2.2 d.restricted_trace_stationarity

theorem mem_actualFixedAlgebra
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (Y : Op d.RecurrentIndex) :
    Y ∈ actualFixedAlgebra d ↔ restrictedDual d.restrictedW Y = Y := by
  exact C126FixedAlgebraKrausCommutant.mem_fixedStarSubalgebra
    d.faithfulState d.faithfulState_posDef d.restrictedW
    d.actual_support_restriction.2.2 d.restricted_trace_stationarity Y

/-- Choice of a proved complete minimal family in the SAME actual algebra.
The family is chosen independently of every charge and physical symmetry. -/
noncomputable def actualCentralFamily
    (d : ReturnedSource (C := C) (A := A) (B := B)) :
    Finset (Op d.RecurrentIndex) :=
  Classical.choose (exists_complete_minimal_central_family (actualFixedAlgebra d))

theorem actualCentralFamily_spec
    (d : ReturnedSource (C := C) (A := A) (B := B)) :
    (∀ p ∈ actualCentralFamily d,
      IsMinimalCentralProjection (actualFixedAlgebra d) p) ∧
    (∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → p * q = 0) ∧
    (∑ p ∈ actualCentralFamily d, p) = 1 := by
  exact Classical.choose_spec
    (exists_complete_minimal_central_family (actualFixedAlgebra d))

theorem actualCentralFamily_fixed
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d) :
    restrictedDual d.restrictedW p = p := by
  exact (mem_actualFixedAlgebra d p).mp
    ((actualCentralFamily_spec d).1 p hp).toIsCentralProjection.mem

theorem actualCentralFamily_projection
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d) :
    OrthogonalProjection p := by
  exact ((actualCentralFamily_spec d).1 p hp).toIsCentralProjection.orthogonalProjection

theorem actualCentralFamily_central
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (Y : Op d.RecurrentIndex) (hY : restrictedDual d.restrictedW Y = Y) :
    p * Y = Y * p := by
  exact ((actualCentralFamily_spec d).1 p hp).toIsCentralProjection.central Y
    ((mem_actualFixedAlgebra d Y).mpr hY)

/-- Only genuine additive Hermitian physical charge data. The source eta, V,
faithful state, recurrent inclusion, restricted W and center are all d's. -/
structure ActualChargeInputs
    (d : ReturnedSource (C := C) (A := A) (B := B)) where
  /-- The catalyst charge appearing in both total charge operators. -/
  QC : Op C
  /-- The source charge in the input total charge operator. -/
  QA : Op A
  /-- The output charge in the output total charge operator. -/
  QB : Op B
  catalyst_charge_hermitian : QCᴴ = QC
  source_charge_hermitian : QAᴴ = QA
  output_charge_hermitian : QBᴴ = QB
  charge_intertwining :
    C126MixedSourceMoments.totalCharge QC QB * d.V =
      d.V * C126MixedSourceMoments.totalCharge QC QA

/-- No sector property is supplied by the caller. Both chosen sectors are
members of the one actual family; all required pair fields are derived. -/
noncomputable def actualChargeSectorInputs
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d)
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (hpq : p ≠ q) : ChargeSectorInputs d where
  QC := charge.QC
  QA := charge.QA
  QB := charge.QB
  catalyst_charge_hermitian := charge.catalyst_charge_hermitian
  source_charge_hermitian := charge.source_charge_hermitian
  output_charge_hermitian := charge.output_charge_hermitian
  charge_intertwining := charge.charge_intertwining
  pa := p
  pb := q
  sectorA_projection := actualCentralFamily_projection d p hp
  sectorB_projection := actualCentralFamily_projection d q hq
  sectorA_fixed := actualCentralFamily_fixed d p hp
  sectorB_fixed := actualCentralFamily_fixed d q hq
  distinct_orthogonal := (actualCentralFamily_spec d).2.1 q hq p hp (Ne.symm hpq)
  sectorA_central := actualCentralFamily_central d p hp
  sectorB_central := actualCentralFamily_central d q hq

/-- FULL QC powers, retaining transient excursions, for actual family members. -/
theorem actual_family_full_charge_all_powers
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d)
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (hpq : p ≠ q) (k : ℕ) :
    extend d.inclusion p * charge.QC ^ k * extend d.inclusion q = 0 := by
  exact (actualChargeSectorInputs d charge p hp q hq hpq).full_charge_all_powers k

theorem actual_family_full_charge_entire_exponential
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d)
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (hpq : p ≠ q) (z : ℂ) :
    extend d.inclusion p * NormedSpace.exp (z • charge.QC) *
      extend d.inclusion q = 0 := by
  exact (actualChargeSectorInputs d charge p hp q hq hpq).full_charge_entire_exponential z

theorem actual_family_full_charge_one_parameter
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d)
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (hpq : p ≠ q) (t : ℝ) :
    extend d.inclusion p *
      NormedSpace.exp (((-Complex.I) * (t : ℂ)) • charge.QC) *
        extend d.inclusion q = 0 := by
  exact (actualChargeSectorInputs d charge p hp q hq hpq).full_charge_one_parameter t

/-- Honest pointwise physical residual symmetry. The source stabilizer and
unitary intertwiner are physical equations, not covariance or recurrent support
invariance hypotheses. UC is identified with the FULL additive charge's
exponential. UA and UB are genuine unitaries; some equations are deliberately
retained even though the accepted covariance proof needs fewer of them. -/
structure ActualResidualInputs
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) where
  /-- The real parameter in the catalyst charge exponential. -/
  t : ℝ
  /-- The catalyst factor of the residual unitary action. -/
  UC : Op C
  /-- The source factor of the residual unitary action, which stabilizes the source state. -/
  UA : Op A
  /-- The output factor of the residual unitary action. -/
  UB : Op B
  catalyst_left_unitary : UCᴴ * UC = 1
  catalyst_right_unitary : UC * UCᴴ = 1
  source_left_unitary : UAᴴ * UA = 1
  source_right_unitary : UA * UAᴴ = 1
  output_left_unitary : UBᴴ * UB = 1
  output_right_unitary : UB * UBᴴ = 1
  source_stabilizes : UA * d.eta * UAᴴ = d.eta
  physical_intertwining : (UC ⊗ₖ UB) * d.V = d.V * (UC ⊗ₖ UA)
  catalyst_exponential :
    UC = NormedSpace.exp (((-Complex.I) * (t : ℂ)) • charge.QC)

/-- This theorem DERIVES actual onto recurrence, forward/adjoint inclusion
intertwining and the two-sided unitary compression from source physics. -/
theorem actual_recurrent_action
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge) :
    C126ResidualActualRecurrentUnitaryAction.RecurrentActionPacket d.Phi sym.UC := by
  exact C126ResidualActualRecurrentUnitaryAction.actual_recurrent_unitary_action
    d.eta d.V sym.UC sym.UA sym.UB sym.catalyst_left_unitary
    sym.catalyst_right_unitary sym.output_left_unitary
    sym.source_stabilizes sym.physical_intertwining

/-- Compression of the catalyst operator to the recurrent subspace through the recurrent inclusion.
-/
noncomputable def actualRestrictedAction
    (d : ReturnedSource (C := C) (A := A) (B := B)) (U : Op C) :
    Op d.RecurrentIndex := d.inclusionᴴ * U * d.inclusion

section ElementaryTransport

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [DecidableEq C] in
/-- Compress a DERIVED full-space offblock. No U-support invariance is needed
for this algebraic step, and no powers of a compressed charge occur. -/
theorem compress_full_offblock
    (J : Matrix C R ℂ) (hJ : Jᴴ * J = 1) (U : Op C) (p q : Op R)
    (hfull : extend J p * U * extend J q = 0) :
    p * (Jᴴ * U * J) * q = 0 := by
  have h := congrArg (fun X : Op C => Jᴴ * X * J) hfull
  have hcompress :
      Jᴴ * (extend J p * U * extend J q) * J = p * (Jᴴ * U * J) * q := by
    unfold extend
    calc
      _ = (Jᴴ * J) * p * (Jᴴ * U * J) * q * (Jᴴ * J) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hJ, Matrix.one_mul, Matrix.mul_one]
  rw [hcompress] at h
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using h

/-- Completeness rules out a permutation of central labels: each row and each
column has ONLY its diagonal block. No assumption that u is an algebra member,
normalizer, central, or already block preserving is made. -/
theorem complete_offblocks_commute
    (s : Finset (Op R)) (hcomplete : (∑ p ∈ s, p) = 1) (u : Op R)
    (hoff : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p * u * q = 0)
    (p : Op R) (hp : p ∈ s) : p * u = u * p := by
  classical
  have hrow : p * u = p * u * p := by
    calc
      p * u = p * u * 1 := (Matrix.mul_one _).symm
      _ = p * u * (∑ q ∈ s, q) := by rw [hcomplete]
      _ = ∑ q ∈ s, p * u * q := by rw [Finset.mul_sum]
      _ = p * u * p := Finset.sum_eq_single p
        (fun q hq hqp => hoff p hp q hq (Ne.symm hqp))
        (fun h => (h hp).elim)
  have hcolumn : u * p = p * u * p := by
    calc
      u * p = 1 * u * p := by rw [Matrix.one_mul]
      _ = (∑ q ∈ s, q) * u * p := by rw [hcomplete]
      _ = ∑ q ∈ s, q * u * p := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = p * u * p := Finset.sum_eq_single p
        (fun q hq hqp => hoff q hq p hp hqp)
        (fun h => (h hp).elim)
  exact hrow.trans hcolumn.symm

omit [DecidableEq C] [DecidableEq R] in
/-- Both inclusion intertwinings are essential. Taking the adjoint of the
backward relation gives J†U=uJ† and therefore full embedded commutation. -/
theorem extend_commutes_of_two_intertwinings
    (J : Matrix C R ℂ) (U : Op C) (u p : Op R)
    (hf : U * J = J * u) (hb : Uᴴ * J = J * uᴴ)
    (hp : p * u = u * p) : extend J p * U = U * extend J p := by
  have hright : Jᴴ * U = u * Jᴴ := by
    have h := congrArg (fun X : Matrix C R ℂ => Xᴴ) hb
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  calc
    extend J p * U = J * p * (Jᴴ * U) := by
      simp only [extend, Matrix.mul_assoc]
    _ = J * p * (u * Jᴴ) := by rw [hright]
    _ = J * (p * u) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = J * (u * p) * Jᴴ := by rw [hp]
    _ = (J * u) * p * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = (U * J) * p * Jᴴ := by rw [← hf]
    _ = U * extend J p := by simp only [extend, Matrix.mul_assoc]

/-- Exact full-space trace equality; no faithfulness, stationarity or even
positivity of tau is needed after full embedded commutation is proved. -/
theorem trace_weight_of_commutation
    (P U tau : Op C) (hU : Uᴴ * U = 1) (hPU : P * U = U * P) :
    Matrix.trace (P * (U * tau * Uᴴ)) = Matrix.trace (P * tau) := by
  have hconj : Uᴴ * P * U = P := by
    calc
      Uᴴ * P * U = Uᴴ * (P * U) := by rw [Matrix.mul_assoc]
      _ = Uᴴ * (U * P) := by rw [hPU]
      _ = (Uᴴ * U) * P := by rw [Matrix.mul_assoc]
      _ = P := by rw [hU, Matrix.one_mul]
  calc
    Matrix.trace (P * (U * tau * Uᴴ)) = Matrix.trace (tau * (Uᴴ * P * U)) :=
      C126ResidualSourceCovariance.sandwich_trace U tau P
    _ = Matrix.trace (tau * P) := by rw [hconj]
    _ = Matrix.trace (P * tau) := Matrix.trace_mul_comm _ _

end ElementaryTransport

/-- Accepted FULL-charge exponential separation, transported for EACH ordered
pair of different members of the actual family, at the genuine physical UC. -/
theorem actual_restricted_offblocks
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge)
    (p : Op d.RecurrentIndex) (hp : p ∈ actualCentralFamily d)
    (q : Op d.RecurrentIndex) (hq : q ∈ actualCentralFamily d)
    (hpq : p ≠ q) :
    p * actualRestrictedAction d sym.UC * q = 0 := by
  apply compress_full_offblock d.inclusion d.inclusion_isometry sym.UC p q
  rw [sym.catalyst_exponential]
  exact actual_family_full_charge_one_parameter d charge p hp q hq hpq sym.t

/-- Pointwise source-to-central-weights endpoint. The returned packet includes
actual onto recurrence and two-sided unitary restriction as derived conclusions.
Every individual family member commutes with u and its embedding commutes with
the FULL UC; exact weight equality consequently holds for every full matrix tau.
This conclusion is stronger than merely preserving the sum of the sectors. -/
theorem actual_individual_central_weights
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge) :
    C126ResidualActualRecurrentUnitaryAction.RecurrentActionPacket d.Phi sym.UC ∧
    (∀ p ∈ actualCentralFamily d,
      p * actualRestrictedAction d sym.UC = actualRestrictedAction d sym.UC * p) ∧
    (∀ p ∈ actualCentralFamily d,
      extend d.inclusion p * sym.UC = sym.UC * extend d.inclusion p) ∧
    (∀ p ∈ actualCentralFamily d, ∀ tau : Op C,
      Matrix.trace (extend d.inclusion p * (sym.UC * tau * sym.UCᴴ)) =
        Matrix.trace (extend d.inclusion p * tau)) := by
  have action := actual_recurrent_action d charge sym
  have hf : sym.UC * d.inclusion = d.inclusion * actualRestrictedAction d sym.UC :=
    action.intertwining
  have hb : sym.UCᴴ * d.inclusion = d.inclusion * (actualRestrictedAction d sym.UC)ᴴ :=
    action.adjoint_intertwining
  have hoff : ∀ p ∈ actualCentralFamily d, ∀ q ∈ actualCentralFamily d,
      p ≠ q → p * actualRestrictedAction d sym.UC * q = 0 := by
    intro p hp q hq hpq
    exact actual_restricted_offblocks d charge sym p hp q hq hpq
  have hcomm : ∀ p ∈ actualCentralFamily d,
      p * actualRestrictedAction d sym.UC = actualRestrictedAction d sym.UC * p := by
    intro p hp
    exact complete_offblocks_commute (actualCentralFamily d)
      (actualCentralFamily_spec d).2.2 (actualRestrictedAction d sym.UC) hoff p hp
  have hfull : ∀ p ∈ actualCentralFamily d,
      extend d.inclusion p * sym.UC = sym.UC * extend d.inclusion p := by
    intro p hp
    exact extend_commutes_of_two_intertwinings d.inclusion sym.UC
      (actualRestrictedAction d sym.UC) p hf hb (hcomm p hp)
  refine ⟨action, hcomm, hfull, ?_⟩
  intro p hp tau
  exact trace_weight_of_commutation (extend d.inclusion p) sym.UC tau
    sym.catalyst_left_unitary (hfull p hp)

/-- The actual returned catalyst may be singular. Its rotated state is again
stationary and has exactly the same individual constructed central weights. -/
theorem actual_returned_state_central_weights
    (d : ReturnedSource (C := C) (A := A) (B := B))
    (charge : ActualChargeInputs d) (sym : ActualResidualInputs d charge) :
    C126RecurrentFaithfulMixture.StationaryDensity d.Phi
      (sym.UC * d.tau0 * sym.UCᴴ) ∧
    (∀ p ∈ actualCentralFamily d,
      Matrix.trace (extend d.inclusion p * (sym.UC * d.tau0 * sym.UCᴴ)) =
        Matrix.trace (extend d.inclusion p * d.tau0)) := by
  have result := actual_individual_central_weights d charge sym
  exact ⟨result.1.density_forward d.tau0 d.initial_stationary,
    fun p hp => result.2.2.2 p hp d.tau0⟩

end C126ActualCentralWeightsNecessity
