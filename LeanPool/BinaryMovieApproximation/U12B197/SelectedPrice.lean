/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B197.SquareRootRN
public import LeanPool.BinaryMovieApproximation.U12B197.RestrictProject
public import LeanPool.BinaryMovieApproximation.U12B169.MatchedGate

/-! The exact original finite-machine common-flank selected D₀
bound, on a subprobability rather than a conditionally renormalized
duration. The proof does not assert spectral shape or a weak limit. -/

@[expose] public section
namespace U12B197
open Set MeasureTheory Filter InformationTheory A62U12.Ideal U12B161 U12B164 U12B169 U12B194
open U12B179 U12B182 U12B188 U12B191
open A62U12.Path hiding density flux
open scoped ENNReal NNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Distribution of the central duration after restricting the trace law to a selected event. -/
def gatedCenter (d : X → Bool) (k : ℕ) (A : Set (AllTraces X)) (μ : Measure (AllTraces X)) :
    Measure ℝ :=
  (μ.restrict A).map (center d k)

omit [Fintype X] in
omit [DecidableEq X] in
theorem gated_smul [Finite X] (a : ℝ≥0) (d : X → Bool) (k : ℕ) (A : Set (AllTraces X)) (μ : Measure
    (AllTraces X)) :
    gatedCenter d k A (a • μ)=a • gatedCenter d k A μ := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [gatedCenter,Measure.restrict_smul,Measure.map_smul a
    (center_measurable d k).aemeasurable,gatedCenter]

omit [Fintype X] in
omit [DecidableEq X] in
theorem gated_mass [Finite X]
    (d : X → Bool) (k : ℕ) (A : Set (AllTraces X)) (μ : Measure (AllTraces X)) :
    gatedCenter d k A μ univ=μ A := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [gatedCenter,Measure.map_apply (center_measurable d k) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

omit [DecidableEq X] in
theorem gated_overlap_le (C : Rival X) (d : X → Bool) (k : ℕ) {A : Set (AllTraces X)}
    (mA : MeasurableSet A) (rev : ∀ z, allRev z ∈ A ↔ z ∈ A)
    (dur : ∀ z ∈ A, center d k (allRev z) = center d k z) :
    gatedCenter d k A (overlap C d k) ≤ gatedCenter d k A (U12B169.law C d k) := by
  classical
  apply Measure.le_iff.mpr
  intro B mB
  have pre := (center_measurable (X := X) d k) mB
  rw [gatedCenter, gatedCenter, Measure.map_apply (center_measurable d k) mB,
    Measure.map_apply (center_measurable d k) mB, Measure.restrict_apply pre,
    Measure.restrict_apply pre]
  apply overlap_on_symmetric C d k (pre.inter mA)
  intro z
  change (center d k (allRev z) ∈ B ∧ allRev z ∈ A) ↔ (center d k z ∈ B ∧ z ∈ A)
  rw [rev z]
  by_cases h : z ∈ A
  · rw [dur z h]
  · simp [h]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_midpoint_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    finiteLLR (U12B169.law C d k) (overlap C d k) ∧
      logEntropy (U12B169.law C d k) (overlap C d k)=(1/2)*quantitativePrice C d k := by
  have Q := actual_held_llr_price C P law seed d k hk r0
  have E := native_half_llr C d k
  exact ⟨⟨native_forward_ac_overlap C d k,(Q.1.const_mul (1/2)).congr E.symm⟩,by
    rw [logEntropy,integral_congr_ae E,integral_const_mul,Q.2]⟩

/-- Entropy, absolute continuity, domination, and genuine subprobability
normalization. In particular positive forward selection forces a
nonzero overlap, even without a spectral calculation. -/
def selectedPriceSpec (C : Rival X) (_d : X → Bool) (k : ℕ) (r : ℝ) (F H : Measure ℝ) : Prop :=
  finiteLLR F H ∧ H≤F ∧ F univ≤1 ∧
    (0<F univ→0<H univ) ∧ r*logEntropy F H≤(k:ℝ)*dissipation C

include law in
theorem native_symmetric_gate_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i)
    {A : Set (AllTraces X)} (mA : MeasurableSet A) (rev : ∀ z, allRev z ∈ A ↔ z ∈ A)
    (dur : ∀ z ∈ A, center d k (allRev z) = center d k z) :
    let r : ℝ≥0 := ⟨∑ i : Inside d,entering C d i,r0.le⟩
    let F := gatedCenter d k A (r⁻¹ • U12B169.law C d k)
    let H := gatedCenter d k A (r⁻¹ • overlap C d k)
    selectedPriceSpec C d k r F H := by
  intro r F H
  let L := U12B169.law C d k
  let M := overlap C d k
  let f := gatedCenter d k A L
  let h := gatedCenter d k A M
  have LM : L univ=(r:ℝ≥0∞) := by
    rw [←ENNReal.ofReal_coe_nnreal]
    exact original_held_total_mass C P law seed d k hk
  let _ : IsFiniteMeasure L := ⟨LM.trans_lt ENNReal.coe_lt_top⟩
  let _ : IsFiniteMeasure M := ⟨(overlap_mass_le C d k).trans_lt (LM.trans_lt ENNReal.coe_lt_top)⟩
  let _ : IsFiniteMeasure f := by unfold f gatedCenter;infer_instance
  let _ : IsFiniteMeasure h := by unfold h gatedCenter;infer_instance
  have E : F=r⁻¹ • f := gated_smul _ d k A L
  have J : H=r⁻¹ • h := gated_smul _ d k A M
  have comp : M Aᶜ≤L Aᶜ :=
    overlap_on_symmetric C d k mA.compl (fun z=>not_congr (rev z))
  have cost := native_midpoint_price C P law seed d k hk r0
  have raw : finiteLLR f h ∧ logEntropy f h≤logEntropy L M :=
    restricted_projected_price mA (center_measurable d k) cost.1 comp
  have scale := log_entropy_smul r⁻¹ raw.1
  have rp : 0<(r:ℝ) := r0
  have rn : r≠0 := by exact_mod_cast rp.ne'
  have en : (r:ℝ≥0∞)≠0 := by exact_mod_cast rn
  have fmass : f univ=L A := gated_mass d k A L
  have x : F univ≤1 := by
    rw [E,Measure.coe_nnreal_smul_apply,ENNReal.coe_inv rn,fmass]
    calc
      _≤(r:ℝ≥0∞)⁻¹ * (r:ℝ≥0∞) := by
        rw [←LM]
        exact mul_le_mul_right (measure_mono (μ:=L) (subset_univ A)) _
      _=1 := ENNReal.inv_mul_cancel en ENNReal.coe_ne_top
  have dom : H≤F := by
    rw [E,J]
    apply Measure.le_iff.mpr
    intro B mB
    rw [Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
    apply mul_le_mul_right
    exact Measure.le_iff.mp (gated_overlap_le C d k mA rev dur) B mB
  have ok : finiteLLR F H := by rw [E,J];exact scale.1
  refine ⟨ok,dom,x,fun fp=>pos_iff_ne_zero.mpr (fun hz=>fp.ne' (ok.1 hz)),?_⟩
  rw [E,J,scale.2,NNReal.coe_inv,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul]
  apply raw.2.trans
  rw [cost.2]
  have b := quantitative_price_bound C d k hk r0
  linarith

include law in
/-- Original S2 finite-machine selected D₀ price, for an arbitrary
measurable same-flank gate on the actual held records of the
physical crossing count, using the geometric native overlap. -/
theorem original_matched_selector_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let L := (sampledAnchor C P law seed d).map (taggedRead seed d k ∘ wholeMovie)
    let F := gatedCenter d k (chosen d k G) (r⁻¹ • L)
    let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
    selectedPriceSpec C d k r F H := by
  dsimp only
  rw [sampledAnchor_read_held C P law seed d k hk]
  exact
    native_symmetric_gate_price C P law seed d k hk r0 (chosen_measurable d k mG)
      (chosen_reverse d k G) (fun _ p => center_reverse_on d k p)

/-- Traces selected by the flank test or by its complement in the same diagonal construction. -/
def diagonalChoice (d : X → Bool) (k : ℕ) (G : Set (Fin (2 * k - 1) → ℝ)) :
    Set (AllTraces X) :=
  chosen d k G ∪ chosen d k Gᶜ

include law in
/-- The second original diagonal gate (both pass or both fail) is
also allowed at exactly the same finite-machine entropy price. -/
theorem original_diagonal_selector_price (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (r0 : 0 < ∑ i : Inside d, entering C d i) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    let L := (sampledAnchor C P law seed d).map (taggedRead seed d k ∘ wholeMovie)
    let F := gatedCenter d k (diagonalChoice d k G) (r⁻¹ • L)
    let H := gatedCenter d k (diagonalChoice d k G) (r⁻¹ • overlap C d k)
    selectedPriceSpec C d k r F H := by
  dsimp only
  rw [sampledAnchor_read_held C P law seed d k hk]
  apply
    native_symmetric_gate_price C P law seed d k hk r0
      ((chosen_measurable d k mG).union (chosen_measurable d k mG.compl))
  · intro z
    simp only [mem_union, chosen_reverse]
  · intro z hz
    rcases hz with left | right
    · exact center_reverse_on d k left
    · exact center_reverse_on d k right

end
end U12B197
