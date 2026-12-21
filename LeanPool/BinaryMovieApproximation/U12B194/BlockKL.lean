/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.MeasuredScore
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! The exact finite-machine S2 relative entropy price, for the
actual originally counted chronological microscopic block. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter InformationTheory A62U12.Ideal U12B161 U12B164 U12B169
open U12B172 U12B176 U12B179 U12B182 U12B184 U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal NNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Combine the two internal hazard charges, the crossing entropy, and the endpoint charge at
their block multiplicities. -/
def quantitativePrice (C : Rival X) (d : X → Bool) (k : ℕ) : ℝ :=
  (2*(k:ℝ))*internalHazardCharge C d+(2*(k:ℝ)-1)*internalHazardCharge C (opp d)+
    (2*(k:ℝ)-1)*crossingEntropy C d+endpointCharge C d

include law in
theorem actual_held_score_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    Integrable (fun z : AllTraces X=>heldScore C d z.2) (U12B169.law C d k) ∧
      (∫ z : AllTraces X,heldScore C d z.2 ∂U12B169.law C d k)=quantitativePrice C d k := by
  have E := held_edge_price C P law seed d k hk
  have B := held_endpoint_integrable C P law seed d k hk
  have j : ((2*k-1:ℕ):ℝ)=2*(k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have j1 : ((2*k-1+1:ℕ):ℝ)=2*(k:ℝ) := by
    rw [Nat.cast_add,j,Nat.cast_one]
    ring
  change Integrable (fun z=>allEdgeScore C z+endpointObs C d z) _ ∧
    (∫ z,allEdgeScore C z+endpointObs C d z ∂_)=_
  refine ⟨E.1.add B,?_⟩
  rw [integral_add E.1 B,E.2,actual_boundary_integral C P law seed d k hk r0,j1,j]
  rfl

include law in
theorem actual_held_llr_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let L := U12B169.law C d k
    let R := U12B169.law (reversedRival C) d k
    Integrable (llr L R) L ∧ (∫ z,llr L R z ∂L)=quantitativePrice C d k := by
  intro L R
  have a : L≪R := (mutually_ac C d k).1
  have E : llr L R=ᵐ[L] (fun z=>heldScore C d z.2) :=
    a.ae_le (integrated_log_rn C d k)
  have I := actual_held_score_price C P law seed d k hk r0
  exact ⟨I.1.congr E.symm,(integral_congr_ae E).trans I.2⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem quantitative_price_bound (C : Rival X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    quantitativePrice C d k≤(2*(k:ℝ))*dissipation C :=
  reflected_charge_budget C d r0 k hk

include law in
/-- The exact raw finite-measure relative entropy price. L and R have
equal mass r, so there is no hidden mass-defect term. -/
theorem actual_held_KL_raw (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let L := U12B169.law C d k
    let R := U12B169.law (reversedRival C) d k
    klDiv L R≠∞ ∧ (klDiv L R).toReal=quantitativePrice C d k := by
  intro L R
  have m : L univ=ENNReal.ofReal (∑ i : Inside d,entering C d i) :=
    original_held_total_mass C P law seed d k hk
  have K : L.map allRev=R := law_reverses C d k
  have E : L univ=R univ := by
    rw [←K,Measure.map_apply allRev_measurable MeasurableSet.univ,preimage_univ]
  let _ : IsFiniteMeasure L := ⟨m.trans_lt ENNReal.ofReal_lt_top⟩
  let _ : IsFiniteMeasure R := ⟨(E.symm.trans m).trans_lt ENNReal.ofReal_lt_top⟩
  have a : L≪R := (mutually_ac C d k).1
  have I := actual_held_llr_price C P law seed d k hk r0
  exact ⟨klDiv_ne_top a I.1,(toReal_klDiv_of_measure_eq a E).trans I.2⟩

include law in
/-- The original finite rival coefficient: with the exact unnormalized
CP44 held law and its literal order reversal divided by the true
crossing rate, r KL is the complete active jump and boundary price. -/
theorem actual_held_KL (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let r : ℝ≥0 := ⟨∑ i : Inside d,entering C d i,r0.le⟩
    let L := U12B169.law C d k
    let R := U12B169.law (reversedRival C) d k
    let D := klDiv (r⁻¹ • L) (r⁻¹ • R)
    IsProbabilityMeasure (r⁻¹ • L) ∧ IsProbabilityMeasure (r⁻¹ • R) ∧
      D≠∞ ∧ (r:ℝ)*D.toReal=quantitativePrice C d k ∧
      (r:ℝ)*D.toReal≤(2*(k:ℝ))*dissipation C := by
  intro r L R D
  have m : L univ=(r:ℝ≥0∞) := by
    rw [←ENNReal.ofReal_coe_nnreal]
    exact original_held_total_mass C P law seed d k hk
  have K : L.map allRev=R := law_reverses C d k
  have E : L univ=R univ := by
    rw [←K,Measure.map_apply allRev_measurable MeasurableSet.univ,preimage_univ]
  have mR := E.symm.trans m
  let _ : IsFiniteMeasure L := ⟨m.trans_lt ENNReal.coe_lt_top⟩
  let _ : IsFiniteMeasure R := ⟨mR.trans_lt ENNReal.coe_lt_top⟩
  have rp : 0<(r:ℝ) := r0
  have rn : r≠0 := by exact_mod_cast rp.ne'
  have en : (r:ℝ≥0∞)≠0 := by exact_mod_cast rn
  have nrm (M : Measure (AllTraces X)) (h : M univ=(r:ℝ≥0∞)) :
      IsProbabilityMeasure (r⁻¹ • M) := by
    constructor
    rw [←Measure.coe_nnreal_smul,_root_.smul_apply,h,ENNReal.coe_inv rn,smul_eq_mul,
      ENNReal.inv_mul_cancel en ENNReal.coe_ne_top]
  have raw := actual_held_KL_raw C P law seed d k hk r0
  have a : L≪R := (mutually_ac C d k).1
  have I := actual_held_llr_price C P law seed d k hk r0
  have fin : D≠∞ := by
    change klDiv (r⁻¹ • L) (r⁻¹ • R)≠∞
    rw [klDiv_smul_same]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top raw.1
  have price : (r:ℝ)*D.toReal=quantitativePrice C d k := by
    change (r:ℝ)*(klDiv (r⁻¹ • L) (r⁻¹ • R)).toReal=_
    rw [toReal_klDiv_smul_same a I.1,NNReal.coe_inv,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul,raw.2]
  exact ⟨nrm L m,nrm R mR,fin,price,price.le.trans (quantitative_price_bound C d k hk r0)⟩

include law in
/-- Direct readout statement on the actually sampled held data and
its literal order reversal, with no unexplained law parameter. -/
theorem original_physical_block_KL (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let r : ℝ≥0 := ⟨∑ i : Inside d,entering C d i,r0.le⟩
    let L := (sampledAnchor C P law seed d).map (taggedRead seed d k ∘ wholeMovie)
    let R := L.map allRev
    let D := klDiv (r⁻¹ • L) (r⁻¹ • R)
    IsProbabilityMeasure (r⁻¹ • L) ∧ IsProbabilityMeasure (r⁻¹ • R) ∧
      D≠∞ ∧ (r:ℝ)*D.toReal=quantitativePrice C d k ∧
      (r:ℝ)*D.toReal≤(2*(k:ℝ))*dissipation C := by
  dsimp only
  rw [sampledAnchor_read_held C P law seed d k hk,law_reverses C d k]
  exact actual_held_KL C P law seed d k hk r0

end
end U12B194
