/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126PsdPurificationInterfaces
public import LeanPool.CyclicCompressionKMS.C126RecurrentInclusionTransport
public import LeanPool.CyclicCompressionKMS.C126FullChargeFunctionalCalculus
public import LeanPool.CyclicCompressionKMS.C126StationarySupportNoLeakage

/-!
# C126: actual PSD source to the full-charge engine

The exact physical-to-engine join uses pinned accepted dependencies and
ordinary fully rooted audits; guarded focused compilation has separate receipts.

The physical W is DEFINED from eta and V, with reference A and environment
B x A. It is not an independent field. Restricted fixedness and centrality
are stated on R. The full-space moment, isometry, sector-preservation and
supported-centrality fields are consequences, not renamed assumptions.

Existence of a covariant V, differentiation to charge intertwining, recurrent
support/faithful mixture and the choice of isometric J, minimal-center
existence, and represented-group/operational completion remain upstream.
The stationary specialization constructs w and derives no-leakage from the
actual trace stationarity and a supplied positive-definite sigma on R.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.Operator
open Matrix

namespace C126PhysicalFullChargeJoin

variable {C A B R : Type*}
variable [Fintype C] [Fintype A] [Fintype B] [Fintype R]
variable [DecidableEq C] [DecidableEq A] [DecidableEq B] [DecidableEq R]

/-- Honest finite physical and restricted-channel inputs. No full-C fixedness,
full-C centrality, moment identity, charge invariance or separation is a field.
The actual source state need not be faithful; eta may be singular.
Hermiticity of QA is not needed by the accepted algebraic moment API. -/
structure Inputs where
  /-- The catalyst charge appearing in both total charge operators. -/
  QC : Matrix C C ℂ
  /-- The source charge in the input total charge operator. -/
  QA : Matrix A A ℂ
  /-- The output charge in the output total charge operator. -/
  QB : Matrix B B ℂ
  /-- The positive semidefinite source density used to construct the Stinespring map. -/
  eta : Matrix A A ℂ
  catalyst_charge_hermitian : QCᴴ = QC
  output_charge_hermitian : QBᴴ = QB
  source_psd : eta.PosSemidef
  source_trace_one : Matrix.trace eta = 1
  /-- The dilation isometry from the catalyst and source to the catalyst and output. -/
  V : Matrix (C × B) (C × A) ℂ
  dilation_isometry : Vᴴ * V = 1
  charge_intertwining :
    C126MixedSourceMoments.totalCharge QC QB * V =
      V * C126MixedSourceMoments.totalCharge QC QA
  /-- The isometric inclusion of the chosen support in the full catalyst. -/
  J : Matrix C R ℂ
  inclusion_isometry : Jᴴ * J = 1
  /-- The restricted dilation on the support, with the output and source-copy environment. -/
  w : Matrix (R × (B × A)) R ℂ
  no_leakage :
    C126MixedSourceMoments.associatedStinespring
        (C126PsdPurification.purificationFactor eta) V * J =
      C126RecurrentInclusionTransport.lift (E := B × A) J * w
  /-- The first fixed sector projection on the support, with centrality assumed in the restricted
  fixed algebra. -/
  pa : Matrix R R ℂ
  /-- The second fixed sector projection on the support. -/
  pb : Matrix R R ℂ
  sectorA_projection : C126RecurrentInclusionTransport.OrthogonalProjection pa
  sectorB_projection : C126RecurrentInclusionTransport.OrthogonalProjection pb
  sectorA_fixed : C126RecurrentInclusionTransport.restrictedDual w pa = pa
  sectorB_fixed : C126RecurrentInclusionTransport.restrictedDual w pb = pb
  distinct_orthogonal : pb * pa = 0
  restricted_centrality : ∀ Y : Matrix R R ℂ,
    C126RecurrentInclusionTransport.restrictedDual w Y = Y → pa * Y = Y * pa

namespace Inputs

variable (d : Inputs (C := C) (A := A) (B := B) (R := R))

/-- The actual chosen PSD-source dilation, including the explicit associator. -/
noncomputable def actualW : Matrix (C × (B × A)) C ℂ :=
  C126MixedSourceMoments.associatedStinespring
    (C126PsdPurification.purificationFactor d.eta) d.V

/-- Normalized PSD eta and V-isometry discharge physical W-isometry. -/
theorem actualW_isometry : d.actualWᴴ * d.actualW = 1 := by
  exact C126PsdPurificationInterfaces.actual_psd_stinespring_isometry
    d.eta d.source_psd d.source_trace_one d.V d.dilation_isometry

/-- Every field of the existing full-charge induction hypotheses is populated
from the actual physical source and the actual restricted interfaces. -/
noncomputable def toHypotheses :
    C126FullChargeInduction.Hypotheses (C := C) (E := B × A) where
  P := C126RecurrentInclusionTransport.support d.J
  Q := d.QC
  Pa := C126RecurrentInclusionTransport.extend d.J d.pa
  Pb := C126RecurrentInclusionTransport.extend d.J d.pb
  B := d.QB ⊗ₖ (1 : Matrix A A ℂ)
  W := d.actualW
  mu := fun n => Matrix.trace (d.eta * d.QA ^ n)
  charge_hermitian := d.catalyst_charge_hermitian
  output_charge_hermitian := by
    exact C126MixedSourceMoments.environmental_charge_hermitian
      (R := A) d.QB d.output_charge_hermitian
  support_hermitian :=
    (C126RecurrentInclusionTransport.support_projection d.J d.inclusion_isometry).1
  support_idempotent :=
    (C126RecurrentInclusionTransport.support_projection d.J d.inclusion_isometry).2
  sectorA_hermitian :=
    (C126RecurrentInclusionTransport.extend_projection
      d.J d.inclusion_isometry d.pa d.sectorA_projection).1
  sectorB_hermitian :=
    (C126RecurrentInclusionTransport.extend_projection
      d.J d.inclusion_isometry d.pb d.sectorB_projection).1
  sectorA_idempotent :=
    (C126RecurrentInclusionTransport.extend_projection
      d.J d.inclusion_isometry d.pa d.sectorA_projection).2
  sectorB_idempotent :=
    (C126RecurrentInclusionTransport.extend_projection
      d.J d.inclusion_isometry d.pb d.sectorB_projection).2
  sectorA_supported :=
    C126RecurrentInclusionTransport.support_extend d.J d.inclusion_isometry d.pa
  sectorB_supported :=
    C126RecurrentInclusionTransport.extend_support d.J d.inclusion_isometry d.pb
  distinct_orthogonal :=
    C126RecurrentInclusionTransport.extend_orthogonal
      d.J d.inclusion_isometry d.pb d.pa d.distinct_orthogonal
  isometry := d.actualW_isometry
  sectorA_preserved := by
    exact C126RecurrentInclusionTransport.sector_preserved_from_restricted_fixed
      d.J d.inclusion_isometry d.actualW d.actualW_isometry
      d.w d.no_leakage d.pa d.sectorA_projection d.sectorA_fixed
  sectorB_preserved := by
    exact C126RecurrentInclusionTransport.sector_preserved_from_restricted_fixed
      d.J d.inclusion_isometry d.actualW d.actualW_isometry
      d.w d.no_leakage d.pb d.sectorB_projection d.sectorB_fixed
  mu_zero := by
    simpa only [pow_zero, Matrix.mul_one] using d.source_trace_one
  conserved_moments := by
    intro n
    simpa only [C126FullChargeInduction.pullback, actualW] using
      C126PsdPurificationInterfaces.actual_psd_conserved_moments
        d.QC d.QA d.QB d.eta d.source_psd d.V
        d.charge_intertwining d.dilation_isometry n
  fixed_centrality := by
    intro X hX hfixed
    change C126RecurrentInclusionTransport.recurrentDual
      (C126RecurrentInclusionTransport.support d.J) d.actualW X = X at hfixed
    exact C126RecurrentInclusionTransport.supported_fixed_centrality
      d.J d.inclusion_isometry d.actualW d.w d.no_leakage
      d.pa d.restricted_centrality X hX hfixed

/-- The actual source/restricted inputs give separation of every FULL QC power. -/
theorem full_charge_all_powers (n : ℕ) :
    C126RecurrentInclusionTransport.extend d.J d.pa * d.QC ^ n *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact C126FullChargeInduction.full_charge_offSector_all_moments
    d.toHypotheses n

/-- Entire exponential separation with no convergence or separation premise. -/
theorem full_charge_entire_exponential (z : ℂ) :
    C126RecurrentInclusionTransport.extend d.J d.pa *
      NormedSpace.exp (z • d.QC) *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact C126FullChargeFunctionalCalculus.full_charge_exponential_of_induction
    d.toHypotheses z

/-- Original Eq. (2) for the full charge, conditional only on the honest inputs. -/
theorem full_charge_one_parameter (t : ℝ) :
    C126RecurrentInclusionTransport.extend d.J d.pa *
      NormedSpace.exp (((-Complex.I) * (t : ℂ)) • d.QC) *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact C126FullChargeFunctionalCalculus.full_charge_one_parameter_of_induction
    d.toHypotheses t

end Inputs

/-- Actual physical data with a faithful stationary density on a given
isometric support. The restricted dilation and its no-leakage equation are
conclusions. Restricted fixed projections and centrality remain explicit
hypotheses; recurrent support and the fixed center are not constructed. -/
structure StationaryInputs where
  /-- The catalyst charge appearing in both total charge operators. -/
  QC : Matrix C C ℂ
  /-- The source charge in the input total charge operator. -/
  QA : Matrix A A ℂ
  /-- The output charge in the output total charge operator. -/
  QB : Matrix B B ℂ
  /-- The positive semidefinite source density used in the actual dilation. -/
  eta : Matrix A A ℂ
  catalyst_charge_hermitian : QCᴴ = QC
  output_charge_hermitian : QBᴴ = QB
  source_psd : eta.PosSemidef
  source_trace_one : Matrix.trace eta = 1
  /-- The dilation isometry from the catalyst and source to the catalyst and output. -/
  V : Matrix (C × B) (C × A) ℂ
  dilation_isometry : Vᴴ * V = 1
  charge_intertwining :
    C126MixedSourceMoments.totalCharge QC QB * V =
      V * C126MixedSourceMoments.totalCharge QC QA
  /-- The isometric inclusion of the given support in the full catalyst. -/
  J : Matrix C R ℂ
  inclusion_isometry : Jᴴ * J = 1
  /-- The positive definite matrix on the support whose extension gives a stationary trace pairing.
  -/
  sigma : Matrix R R ℂ
  support_density_posDef : sigma.PosDef
  trace_stationarity : ∀ Z : Matrix C C ℂ,
    Matrix.trace (C126RecurrentInclusionTransport.extend J sigma *
      ((C126MixedSourceMoments.associatedStinespring
        (C126PsdPurification.purificationFactor eta) V)ᴴ *
        C126RecurrentInclusionTransport.lift (E := B × A) Z *
        C126MixedSourceMoments.associatedStinespring
          (C126PsdPurification.purificationFactor eta) V)) =
      Matrix.trace (C126RecurrentInclusionTransport.extend J sigma * Z)
  /-- The first fixed sector projection on the given support. -/
  pa : Matrix R R ℂ
  /-- The second fixed sector projection on the given support. -/
  pb : Matrix R R ℂ
  sectorA_projection : C126RecurrentInclusionTransport.OrthogonalProjection pa
  sectorB_projection : C126RecurrentInclusionTransport.OrthogonalProjection pb
  sectorA_fixed : C126RecurrentInclusionTransport.restrictedDual
    (C126StationarySupportNoLeakageCore.restrictedDilation J
      (C126MixedSourceMoments.associatedStinespring
        (C126PsdPurification.purificationFactor eta) V)) pa = pa
  sectorB_fixed : C126RecurrentInclusionTransport.restrictedDual
    (C126StationarySupportNoLeakageCore.restrictedDilation J
      (C126MixedSourceMoments.associatedStinespring
        (C126PsdPurification.purificationFactor eta) V)) pb = pb
  distinct_orthogonal : pb * pa = 0
  restricted_centrality : ∀ Y : Matrix R R ℂ,
    C126RecurrentInclusionTransport.restrictedDual
      (C126StationarySupportNoLeakageCore.restrictedDilation J
        (C126MixedSourceMoments.associatedStinespring
          (C126PsdPurification.purificationFactor eta) V)) Y = Y →
      pa * Y = Y * pa

namespace StationaryInputs

variable (d : StationaryInputs (C := C) (A := A) (B := B) (R := R))

/-- The same actual PSD-source dilation as the original engine join. -/
noncomputable def actualW : Matrix (C × (B × A)) C ℂ :=
  C126MixedSourceMoments.associatedStinespring
    (C126PsdPurification.purificationFactor d.eta) d.V

/-- w is defined by compression, rather than supplied with a no-leakage law. -/
noncomputable def restrictedW : Matrix (R × (B × A)) R ℂ :=
  C126StationarySupportNoLeakageCore.restrictedDilation d.J d.actualW

theorem actualW_isometry : d.actualWᴴ * d.actualW = 1 := by
  exact C126PsdPurificationInterfaces.actual_psd_stinespring_isometry
    d.eta d.source_psd d.source_trace_one d.V d.dilation_isometry

/-- Faithful actual trace stationarity gives leakage zero, the factorization,
and the isometry equation for the explicitly defined restricted dilation. -/
theorem actual_support_restriction :
    C126StationarySupportNoLeakageCore.leakage d.J d.actualW = 0 ∧
      d.actualW * d.J =
        C126RecurrentInclusionTransport.lift (E := B × A) d.J * d.restrictedW ∧
      d.restrictedWᴴ * d.restrictedW = 1 := by
  exact C126StationarySupportNoLeakage.stationary_support_restriction
    d.J d.inclusion_isometry d.sigma d.support_density_posDef
    d.actualW d.actualW_isometry d.trace_stationarity

theorem actual_no_leakage : d.actualW * d.J =
    C126RecurrentInclusionTransport.lift (E := B × A) d.J * d.restrictedW := by
  exact d.actual_support_restriction.2.1

theorem restrictedW_isometry : d.restrictedWᴴ * d.restrictedW = 1 := by
  exact d.actual_support_restriction.2.2

/-- Build exactly the existing engine inputs. Only the new no-leakage field
needs a proof from stationarity; fixedness and centrality are still on R. -/
noncomputable def toInputs : Inputs (C := C) (A := A) (B := B) (R := R) where
  QC := d.QC
  QA := d.QA
  QB := d.QB
  eta := d.eta
  catalyst_charge_hermitian := d.catalyst_charge_hermitian
  output_charge_hermitian := d.output_charge_hermitian
  source_psd := d.source_psd
  source_trace_one := d.source_trace_one
  V := d.V
  dilation_isometry := d.dilation_isometry
  charge_intertwining := d.charge_intertwining
  J := d.J
  inclusion_isometry := d.inclusion_isometry
  w := d.restrictedW
  no_leakage := d.actual_no_leakage
  pa := d.pa
  pb := d.pb
  sectorA_projection := d.sectorA_projection
  sectorB_projection := d.sectorB_projection
  sectorA_fixed := d.sectorA_fixed
  sectorB_fixed := d.sectorB_fixed
  distinct_orthogonal := d.distinct_orthogonal
  restricted_centrality := d.restricted_centrality

/-- Same full-QC-power conclusion with stationarity supplying no-leakage. -/
theorem full_charge_all_powers (n : ℕ) :
    C126RecurrentInclusionTransport.extend d.J d.pa * d.QC ^ n *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact d.toInputs.full_charge_all_powers n

/-- Full charge is exponentiated before the sector projections are applied. -/
theorem full_charge_entire_exponential (z : ℂ) :
    C126RecurrentInclusionTransport.extend d.J d.pa *
      NormedSpace.exp (z • d.QC) *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact d.toInputs.full_charge_entire_exponential z

theorem full_charge_one_parameter (t : ℝ) :
    C126RecurrentInclusionTransport.extend d.J d.pa *
      NormedSpace.exp (((-Complex.I) * (t : ℂ)) • d.QC) *
      C126RecurrentInclusionTransport.extend d.J d.pb = 0 := by
  exact d.toInputs.full_charge_one_parameter t

end StationaryInputs

end C126PhysicalFullChargeJoin

-- Ordinary fully rooted owned-interface audits.
