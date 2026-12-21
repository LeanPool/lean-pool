/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.NativeChart
public import LeanPool.BinaryMovieApproximation.U12B203.SelectedBinPrice

/-! The two matched outward flank selectors and central bin are
exactly a measurable gate of the observed whole chronological
packet. Both orientations use the same actual crossing intensity. -/

@[expose] public section
namespace U12B220
open Set MeasureTheory Filter A62U12.Ideal A62U12.Path
open U12B182 U12B191 U12B197 U12B203 U12B206 U12B209 U12B216
open scoped ENNReal NNReal Topology
noncomputable section




/-- Read left-flank durations from the center outward by reversing the left part of the vector. -/
def leftRead (k : ℕ) (v : Fin ((2 * k - 1) + 2 * k) → ℝ) : Fin (2 * k - 1) → ℝ := fun i =>
  v ⟨2 * k - 1 - (i.val + 1), by have h := i.isLt; omega⟩

/-- Read right-flank durations from the center outward, skipping the central entry. -/
def rightRead (k : ℕ) (v : Fin ((2 * k - 1) + 2 * k) → ℝ) : Fin (2 * k - 1) → ℝ := fun i =>
  v ⟨2 * k - 1 + (i.val + 1), by have h := i.isLt; omega⟩

/-- Select the duration between the left and right flanks. -/
def centerRead {k : ℕ} (hk : 0 < k) (v : Fin ((2 * k - 1) + 2 * k) → ℝ) : ℝ :=
  v ⟨2 * k - 1, by omega⟩

/-- Require both outward-read flanks to pass the same test and the central duration to pass its
own test. -/
def symmetricBinGate {k : ℕ} (hk : 0 < k) (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) :
    Set (Fin ((2 * k - 1) + 2 * k) → ℝ) :=
  {v | leftRead k v ∈ G ∧ rightRead k v ∈ G ∧ centerRead hk v ∈ D}

theorem symmetricBinGate_measurable {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)}
    (mG : MeasurableSet G) {D : Set ℝ} (mD : MeasurableSet D) :
    MeasurableSet (symmetricBinGate hk G D) := by
  have L : Measurable (leftRead k) := Measurable.of_eval fun _ => measurable_pi_apply _
  have R : Measurable (rightRead k) := Measurable.of_eval fun _ => measurable_pi_apply _
  have T : Measurable (centerRead hk) := measurable_pi_apply _
  exact (L mG).inter ((R mG).inter (T mD))

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] in
theorem selected_chart_apply (d : X → Bool) {k : ℕ} (hk : 0 < k) (μ : Measure (RegularPath X))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {D : Set ℝ}
    (mD : MeasurableSet D) :
    (μ.map (outerVector d k)) (symmetricBinGate hk G D) =
      physicalSelected d (2 * k - 1) G μ D := by
  classical
  rw [Measure.map_apply (outerVector_measurable d k) (symmetricBinGate_measurable hk mG mD),
    physicalSelected, Measure.map_apply (phase_span_meas d _) mD,
    Measure.restrict_apply ((phase_span_meas d _) mD)]
  congr 1
  ext f
  change
    (physicalFlank d (2 * k - 1) false f ∈ G ∧
        physicalFlank d (2 * k - 1) true f ∈ G ∧ phaseSpan d (2 * k - 1) f ∈ D) ↔
      (phaseSpan d (2 * k - 1) f ∈ D ∧
        physicalFlank d (2 * k - 1) false f ∈ G ∧ physicalFlank d (2 * k - 1) true f ∈ G)
  tauto

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem stationary_cross_rates (C : Rival X) (d : X → Bool) :
    (∑ i : Inside (opp d),entering C (opp d) i)=∑ i : Inside d,entering C d i := by
  have split (b : X→Bool) (f : X→ℝ) :
      (∑ x,if b x then 0 else f x)=∑ x : Inside (opp b),f x := by
    have a := U12B164.split_color_sum b f
    have b := palette_sum b f
    linarith only [a,b]
  have S (i : Inside d) :
      (∑ j : Inside d,flux C i j)+(∑ j : Inside (opp d),flux C i j)=
        (∑ j : Inside d,flux C j i)+(∑ j : Inside (opp d),flux C j i) := by
    rw [U12B164.split_color_sum d (fun j : X=>flux C i j),
      U12B164.split_color_sum d (fun j : X=>flux C j i)]
    exact C.stationary i
  have A := Finset.sum_congr (rfl : (Finset.univ : Finset (Inside d))=Finset.univ) (fun i _=>S i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at A
  have E : (∑ i : Inside d,∑ j : Inside d,flux C i j)=(∑ i : Inside d,∑ j : Inside d,flux C j i) :=
    Finset.sum_comm
  rw [E,add_right_inj] at A
  have cross (b : X→Bool) : (∑ i : Inside b,entering C b i)=
      ∑ i : Inside b,∑ j : Inside (opp b),flux C j i := by
    exact Finset.sum_congr rfl (fun i _=>split b (fun j=>flux C j i))
  rw [cross (opp d),cross d,opp_involution]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset (Inside (opp d)))) (t:=(Finset.univ : Finset
    (Inside d)))]
  exact A

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_selected_bin_exact (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {D : Set ℝ}
    (mD : MeasurableSet D) :
    ENNReal.ofReal
        (wholeMean (P.map (U12B213.colorFilm (opp d))) (2 * k - 1) (2 * k)
          (symmetricBinGate hk G D)) =
      (physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)) D := by
  rw [native_whole_outer_vector C P law seed d hk (symmetricBinGate_measurable hk mG mD),
    selected_chart_apply d hk _ mG mD]

include law in
theorem native_selected_bin_normalized (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {D : Set ℝ} (mD : MeasurableSet D)
    (r0 : 0 < ∑ i : Inside d, entering C d i) :
    let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
    ((r⁻¹ • physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)) D).toReal =
      wholeMean (P.map (U12B213.colorFilm (opp d))) (2 * k - 1) (2 * k)
          (symmetricBinGate hk G D) /
        (r : ℝ) := by
  dsimp only
  have z := native_selected_bin_exact C P law seed d hk mG mD
  have non :
    0 ≤
      wholeMean (P.map (U12B213.colorFilm (opp d))) (2 * k - 1) (2 * k)
        (symmetricBinGate hk G D) :=
    (measured_whole_bounded _ (actual_color_count_flux C (opp d) P law).1 _ _
        (symmetricBinGate_measurable hk mG mD)).1
  let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, r0.le⟩
  change
    ((r⁻¹ • physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)) D).toReal =
      _ / (r : ℝ)
  rw [Measure.coe_nnreal_smul_apply, ← z, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal non, NNReal.coe_inv, div_eq_mul_inv, mul_comm]

end
end U12B220
