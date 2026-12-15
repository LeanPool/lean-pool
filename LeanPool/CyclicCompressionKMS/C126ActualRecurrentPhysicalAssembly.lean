/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ResidualSourceCovariance
public import LeanPool.CyclicCompressionKMS.C126RecurrentFaithfulMixture
public import LeanPool.CyclicCompressionKMS.C126PhysicalFullChargeJoin

/-!
# C126: actual returned source to recurrent physical data

The physical inputs are a normalized PSD source, an isometry V, and a
normalized PSD density returned by the actual induced catalyst map. The
support is the join of ranges of all actual normalized PSD fixed matrices.
The inclusion, faithful state, global Phi/W duality, absence of leakage,
and restricted isometry are derived from these inputs.

The final charge continuation assumes an additive intertwiner and
restricted fixed central projection data. The full QC powers and
exponential are formed before sandwiching by embedded projections,
without a charge-invariance assumption on the recurrent support.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126ActualRecurrentPhysicalAssembly


variable {C A B : Type*}
variable [Fintype C] [Fintype A] [Fintype B]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B]

/-- Source-induced data, including exact return of one actual density.
There are no recurrent-subspace, duality or fixed-center existence fields. -/
structure ReturnedSource where
  /-- The source density given to the dilation. -/
  eta : Matrix A A ℂ
  source_psd : eta.PosSemidef
  source_trace_one : Matrix.trace eta = 1
  /-- The dilation isometry from the catalyst and source to the catalyst and output. -/
  V : Matrix (C × B) (C × A) ℂ
  dilation_isometry : Vᴴ * V = 1
  /-- The catalyst density returned by the source-induced catalyst channel. -/
  tau0 : Matrix C C ℂ
  returned_psd : tau0.PosSemidef
  returned_trace_one : Matrix.trace tau0 = 1
  exact_return : C126ResidualSourceCovariance.catalystOutput eta V tau0 = tau0

namespace ReturnedSource

variable (d : ReturnedSource (C := C) (A := A) (B := B))

/-- The actual complex-linear Schrödinger map, not an abstract chosen channel. -/
noncomputable def Phi : Matrix C C ℂ →ₗ[ℂ] Matrix C C ℂ :=
  C126ResidualSourceCovariance.catalystOutputLinearMap d.eta d.V

omit [DecidableEq B] in
theorem initial_stationary : C126RecurrentFaithfulMixture.StationaryDensity d.Phi d.tau0 := by
  exact ⟨d.returned_psd, d.returned_trace_one, d.exact_return⟩

/-- This is the ALL-stationary-state join, independent of the selected finite
family. Matrix ranges equal supports for the PSD matrices in that index type. -/
noncomputable def recurrent : Submodule ℂ (C → ℂ) := C126RecurrentFaithfulMixture.recurrent d.Phi

/-- The index of the chosen orthonormal basis of the recurrent subspace. -/
abbrev RecurrentIndex := C126RecurrentFaithfulMixture.BasisIndex d.recurrent

/-- The accepted finite-dimensional compactness theorem selects actual fixed
densities. Choice selects witnesses of a proved existence statement. -/
noncomputable def stationaryFamily : Finset (C126RecurrentFaithfulMixture.FixedDensity d.Phi) :=
  Classical.choose
    (C126RecurrentFaithfulMixture.exists_finite_stationary_spanning d.Phi
      ⟨d.tau0, d.initial_stationary⟩)

omit [DecidableEq B] in
theorem stationaryFamily_spec :
    d.stationaryFamily.Nonempty ∧
      d.recurrent = ⨆ rho ∈ d.stationaryFamily,
        LinearMap.range rho.val.mulVecLin := by
  exact Classical.choose_spec
    (C126RecurrentFaithfulMixture.exists_finite_stationary_spanning d.Phi
      ⟨d.tau0, d.initial_stationary⟩)

/-- Every selected density has the same strictly positive weight 1/card(s). -/
noncomputable def stationaryState : Matrix C C ℂ :=
  C126RecurrentFaithfulMixture.mixture d.stationaryFamily

/-- Actual orthonormal-basis inclusion of the entire recurrent join. -/
noncomputable def inclusion : Matrix C d.RecurrentIndex ℂ :=
  C126RecurrentFaithfulMixture.basisInclusion d.recurrent

/-- The stationary state compressed through the recurrent inclusion. -/
noncomputable def faithfulState : Matrix d.RecurrentIndex d.RecurrentIndex ℂ :=
  d.inclusionᴴ * d.stationaryState * d.inclusion

/-- Purifying reference is A; the environment has the explicit type B × A. -/
noncomputable def actualW : Matrix (C × (B × A)) C ℂ :=
  C126MixedSourceMoments.associatedStinespring
    (C126PsdPurification.purificationFactor d.eta) d.V

/-- This definition is exactly (J† tensor I_(B×A)) W J. -/
noncomputable def restrictedW :
    Matrix (d.RecurrentIndex × (B × A)) d.RecurrentIndex ℂ :=
  C126StationarySupportNoLeakageCore.restrictedDilation d.inclusion d.actualW

omit [DecidableEq B] in
theorem inclusion_isometry : d.inclusionᴴ * d.inclusion = 1 :=
  C126RecurrentFaithfulMixture.basisInclusion_isometry d.recurrent

omit [DecidableEq B] in
theorem inclusion_range :
    LinearMap.range d.inclusion.mulVecLin = d.recurrent :=
  C126RecurrentFaithfulMixture.basisInclusion_range d.recurrent

omit [DecidableEq B] in
theorem stationaryState_stationary :
    C126RecurrentFaithfulMixture.StationaryDensity d.Phi d.stationaryState := by
  exact ⟨C126RecurrentFaithfulMixture.mixture_posSemidef d.stationaryFamily,
    C126RecurrentFaithfulMixture.mixture_trace_one d.stationaryFamily_spec.1,
    C126RecurrentFaithfulMixture.mixture_fixed d.stationaryFamily⟩

omit [DecidableEq B] in
theorem stationaryState_range :
    LinearMap.range d.stationaryState.mulVecLin ≤
      LinearMap.range d.inclusion.mulVecLin := by
  rw [d.inclusion_range]
  exact C126RecurrentFaithfulMixture.mixture_range_le_recurrent d.stationaryFamily

omit [DecidableEq B] in
theorem faithfulState_posDef : d.faithfulState.PosDef := by
  exact C126RecurrentFaithfulMixture.mixture_compression_posDef d.stationaryFamily
    d.stationaryFamily_spec.1 d.stationaryFamily_spec.2 d.inclusion
    d.inclusion_isometry d.inclusion_range

omit [DecidableEq B] in
theorem faithfulState_trace_one : Matrix.trace d.faithfulState = 1 := by
  exact (C126RecurrentFaithfulMixture.compression_trace_of_range d.inclusion d.inclusion_isometry
    d.stationaryState d.stationaryState_range).trans
      d.stationaryState_stationary.2.1

omit [DecidableEq B] in
theorem stationaryState_reconstruction :
    C126RecurrentInclusionTransport.extend d.inclusion d.faithfulState = d.stationaryState := by
  exact C126RecurrentFaithfulMixture.reconstruct_from_range d.inclusion d.inclusion_isometry
    d.stationaryState d.stationaryState_stationary.1.isHermitian
    d.stationaryState_range

omit [DecidableEq B] in
/-- Normalization and V-isometry discharge the actual W-isometry premise. -/
theorem actualW_isometry : d.actualWᴴ * d.actualW = 1 := by
  exact C126PsdPurificationInterfaces.actual_psd_stinespring_isometry
    d.eta d.source_psd d.source_trace_one d.V d.dilation_isometry

/-- The previously accepted actual Phi/W identification discharges duality;
this theorem has no abstract global-duality hypothesis. -/
theorem actual_trace_duality (X Z : Matrix C C ℂ) :
    Matrix.trace (d.Phi X * Z) =
      Matrix.trace (X *
        (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A) Z * d.actualW)) := by
  exact C126ResidualSourceCovariance.psd_actual_catalyst_trace_duality d.eta d.source_psd d.V X Z

/-- Full-C trace stationarity of the actual finite stationary mixture. -/
theorem stationaryState_trace_stationarity (Z : Matrix C C ℂ) :
    Matrix.trace (d.stationaryState *
      (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A) Z * d.actualW)) =
      Matrix.trace (d.stationaryState * Z) := by
  exact C126RecurrentFaithfulMixture.mixture_physical_trace_stationary d.Phi d.actualW
    d.actual_trace_duality d.stationaryFamily Z

/-- Same actual stationarity in precisely the reconstructed J sigma J† form
required by the accepted no-leakage and physical-engine APIs. -/
theorem trace_stationarity (Z : Matrix C C ℂ) :
    Matrix.trace (C126RecurrentInclusionTransport.extend d.inclusion d.faithfulState *
      (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A) Z * d.actualW)) =
      Matrix.trace (C126RecurrentInclusionTransport.extend d.inclusion d.faithfulState * Z) := by
  rw [d.stationaryState_reconstruction]
  exact d.stationaryState_trace_stationarity Z

/-- Actual leakage vanishes, WJ=(J tensor I)w, and the explicitly compressed w
is isometric. All three facts are derived rather than supplied. -/
theorem actual_support_restriction :
    C126StationarySupportNoLeakageCore.leakage d.inclusion d.actualW = 0 ∧
      d.actualW * d.inclusion =
        C126RecurrentInclusionTransport.lift (E := B × A) d.inclusion * d.restrictedW ∧
      d.restrictedWᴴ * d.restrictedW = 1 := by
  exact C126StationarySupportNoLeakage.stationary_support_restriction
    d.inclusion d.inclusion_isometry d.faithfulState d.faithfulState_posDef
    d.actualW d.actualW_isometry d.trace_stationarity

/-- Compression of the actual full dual equals the actual restricted dual.
The arbitrary full-space observable Z may contain transient excursions. -/
theorem compressed_actual_dual (Z : Matrix C C ℂ) :
    C126RecurrentInclusionTransport.compress d.inclusion
      (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A) Z * d.actualW) =
      C126RecurrentInclusionTransport.restrictedDual d.restrictedW
        (C126RecurrentInclusionTransport.compress d.inclusion Z) := by
  calc
    _ = (d.actualW * d.inclusion)ᴴ * C126RecurrentInclusionTransport.lift (E := B × A) Z *
        (d.actualW * d.inclusion) := by
      simp only [C126RecurrentInclusionTransport.compress, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = (C126RecurrentInclusionTransport.lift (E := B × A) d.inclusion * d.restrictedW)ᴴ *
        C126RecurrentInclusionTransport.lift (E := B × A) Z *
          (C126RecurrentInclusionTransport.lift (E := B × A) d.inclusion * d.restrictedW) := by
      rw [d.actual_support_restriction.2.1]
    _ = d.restrictedWᴴ *
        ((C126RecurrentInclusionTransport.lift (E := B × A) d.inclusion)ᴴ *
          C126RecurrentInclusionTransport.lift (E := B × A) Z *
          C126RecurrentInclusionTransport.lift (E := B × A) d.inclusion) *
            d.restrictedW := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [C126RecurrentInclusionTransport.lift_compression]
      rfl

/-- Faithful stationarity of the actual restricted channel, useful for its
fixed-observable algebra. No arbitrary supported subspace was substituted. -/
theorem restricted_trace_stationarity
    (Y : Matrix d.RecurrentIndex d.RecurrentIndex ℂ) :
    Matrix.trace (d.faithfulState *
      C126RecurrentInclusionTransport.restrictedDual d.restrictedW Y) =
      Matrix.trace (d.faithfulState * Y) := by
  have h := d.trace_stationarity (C126RecurrentInclusionTransport.extend d.inclusion Y)
  rw [← C126StationarySupportNoLeakageCore.trace_compression d.inclusion d.faithfulState
      (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A)
        (C126RecurrentInclusionTransport.extend d.inclusion Y) * d.actualW),
    ← C126StationarySupportNoLeakageCore.trace_compression d.inclusion d.faithfulState
      (C126RecurrentInclusionTransport.extend d.inclusion Y)] at h
  change Matrix.trace (d.faithfulState * C126RecurrentInclusionTransport.compress d.inclusion
      (d.actualWᴴ * C126RecurrentInclusionTransport.lift (E := B × A)
        (C126RecurrentInclusionTransport.extend d.inclusion Y) * d.actualW)) =
    Matrix.trace (d.faithfulState * C126RecurrentInclusionTransport.compress d.inclusion
      (C126RecurrentInclusionTransport.extend d.inclusion Y)) at h
  rw [d.compressed_actual_dual,
    C126RecurrentInclusionTransport.compress_extend d.inclusion d.inclusion_isometry Y] at h
  exact h

end ReturnedSource

/-- Precisely the remaining charge/sector data for this continuation. No
minimal central family, completeness or group representation is asserted.
Both projections are required central to match the intended source application;
the existing induction actually uses only sector A's centrality. -/
structure ChargeSectorInputs
    (d : ReturnedSource (C := C) (A := A) (B := B)) where
  /-- The catalyst charge appearing in both total charge operators. -/
  QC : Matrix C C ℂ
  /-- The source charge in the input total charge operator. -/
  QA : Matrix A A ℂ
  /-- The output charge in the output total charge operator. -/
  QB : Matrix B B ℂ
  catalyst_charge_hermitian : QCᴴ = QC
  source_charge_hermitian : QAᴴ = QA
  output_charge_hermitian : QBᴴ = QB
  charge_intertwining :
    C126MixedSourceMoments.totalCharge QC QB * d.V =
      d.V * C126MixedSourceMoments.totalCharge QC QA
  /-- The central fixed projection for the first recurrent charge sector. -/
  pa : Matrix d.RecurrentIndex d.RecurrentIndex ℂ
  /-- The central fixed projection for the second recurrent charge sector. -/
  pb : Matrix d.RecurrentIndex d.RecurrentIndex ℂ
  sectorA_projection : C126RecurrentInclusionTransport.OrthogonalProjection pa
  sectorB_projection : C126RecurrentInclusionTransport.OrthogonalProjection pb
  sectorA_fixed : C126RecurrentInclusionTransport.restrictedDual d.restrictedW pa = pa
  sectorB_fixed : C126RecurrentInclusionTransport.restrictedDual d.restrictedW pb = pb
  distinct_orthogonal : pb * pa = 0
  sectorA_central : ∀ Y : Matrix d.RecurrentIndex d.RecurrentIndex ℂ,
    C126RecurrentInclusionTransport.restrictedDual d.restrictedW Y = Y → pa * Y = Y * pa
  sectorB_central : ∀ Y : Matrix d.RecurrentIndex d.RecurrentIndex ℂ,
    C126RecurrentInclusionTransport.restrictedDual d.restrictedW Y = Y → pb * Y = Y * pb

namespace ChargeSectorInputs

variable {d : ReturnedSource (C := C) (A := A) (B := B)}
variable (q : ChargeSectorInputs d)

/-- The previous StationaryInputs API is populated using the constructed
actual recurrent basis and mixture. It has no remaining physical-support field
whose proof is merely restated as a new assumption. -/
noncomputable def toStationaryInputs :
    C126PhysicalFullChargeJoin.StationaryInputs (C := C) (A := A) (B := B)
      (R := d.RecurrentIndex) where
  QC := q.QC
  QA := q.QA
  QB := q.QB
  eta := d.eta
  catalyst_charge_hermitian := q.catalyst_charge_hermitian
  output_charge_hermitian := q.output_charge_hermitian
  source_psd := d.source_psd
  source_trace_one := d.source_trace_one
  V := d.V
  dilation_isometry := d.dilation_isometry
  charge_intertwining := q.charge_intertwining
  J := d.inclusion
  inclusion_isometry := d.inclusion_isometry
  sigma := d.faithfulState
  support_density_posDef := d.faithfulState_posDef
  trace_stationarity := d.trace_stationarity
  pa := q.pa
  pb := q.pb
  sectorA_projection := q.sectorA_projection
  sectorB_projection := q.sectorB_projection
  sectorA_fixed := q.sectorA_fixed
  sectorB_fixed := q.sectorB_fixed
  distinct_orthogonal := q.distinct_orthogonal
  restricted_centrality := q.sectorA_central

/-- FULL QC is powered before any recurrent or sector compression. -/
theorem full_charge_all_powers (n : ℕ) :
    C126RecurrentInclusionTransport.extend d.inclusion q.pa * q.QC ^ n *
      C126RecurrentInclusionTransport.extend d.inclusion q.pb = 0 := by
  exact q.toStationaryInputs.full_charge_all_powers n

/-- The entire exponential is formed on C, retaining transient excursions. -/
theorem full_charge_entire_exponential (z : ℂ) :
    C126RecurrentInclusionTransport.extend d.inclusion q.pa * NormedSpace.exp (z • q.QC) *
      C126RecurrentInclusionTransport.extend d.inclusion q.pb = 0 := by
  exact q.toStationaryInputs.full_charge_entire_exponential z

theorem full_charge_one_parameter (t : ℝ) :
    C126RecurrentInclusionTransport.extend d.inclusion q.pa *
      NormedSpace.exp (((-Complex.I) * (t : ℂ)) • q.QC) *
        C126RecurrentInclusionTransport.extend d.inclusion q.pb = 0 := by
  exact q.toStationaryInputs.full_charge_one_parameter t

end ChargeSectorInputs

end C126ActualRecurrentPhysicalAssembly
