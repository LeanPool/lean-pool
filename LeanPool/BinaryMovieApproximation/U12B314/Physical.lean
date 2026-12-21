/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B314.Parities
public import LeanPool.BinaryMovieApproximation.U12B308.OneDigitLimit

/-! The original symmetric matching gate on complete native physical
packets, with exact masses and atomless cut boundaries. -/

@[expose] public section
namespace U12B314
open Set Filter MeasureTheory A62U12.Family A62U12.Bridge A62U12.Mark
open A62U12.Ideal hiding leftRead rightRead
open A62U12 (leftSite rightSite)
open U12B206 U12B216 U12B220 U12B303 U12B308
noncomputable section



open scoped Classical ENNReal NNReal Topology in
/-- Number of phase durations in one outward flank of the parity test. -/
abbrev flankDim (k : ℕ) := 2*(k+1)-1
open scoped Classical ENNReal NNReal Topology in
/-- Number of forward phase durations including the central hold in the parity test. -/
abbrev forwardDim (k : ℕ) := 2*(k+1)

open scoped Classical ENNReal NNReal Topology in
/-- Zero-indexed outward positions of the A holds only. The discarded
positions are the physical intervening B holds of the original packet. -/
def outwardA (k : ℕ) (j : Fin (k + 1)) : Fin (flankDim k) :=
  ⟨2*j.val,by have h:=j.isLt; unfold flankDim;omega⟩

open scoped Classical ENNReal NNReal Topology in
/-- Decode the indicated bit from each outward duration at its designated site and sum modulo
two. -/
def outwardParity (k : ℕ) (v : Fin (flankDim k) → ℝ) : F₂ :=
  ∑ j : Fin (k+1),readWord k (v (outwardA k j)) j

open scoped Classical ENNReal NNReal Topology in
/-- Outward duration vectors whose decoded flank parity is even. -/
def evenOutward (k : ℕ) : Set (Fin (flankDim k)→ℝ) := {v | outwardParity k v=0}

open scoped Classical ENNReal NNReal Topology in
theorem even_outward_meas (k : ℕ) : MeasurableSet (evenOutward k) := by
  have m : Measurable (outwardParity k) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact (measurable_pi_apply j).comp ((read_word_meas k).comp (measurable_pi_apply _))
  exact measurableSet_eq_fun m measurable_const

open scoped Classical ENNReal NNReal Topology in
private theorem slot_left_A (z : ℤ) : slot true (-(2*z+1))=(false,-z) := by
  apply Prod.ext
  · change decide ((-(2*z+1)+1)%2=1)=false
    simp only [decide_eq_false_iff_not]
    omega
  · change (-(2*z+1)+1)/2= -z
    omega

open scoped Classical ENNReal NNReal Topology in
private theorem slot_right_A (z : ℤ) : slot true (2*z+1)=(false,z+1) := by
  apply Prod.ext
  · change decide ((2*z+1+1)%2=1)=false
    simp only [decide_eq_false_iff_not]
    omega
  · change (2*z+1+1)/2=z+1
    omega

open scoped Classical ENNReal NNReal Topology in
private theorem left_indexed_half (k : ℕ) (w : Holds) :
    outwardParity k (leftRead (k+1) (rootPacket (flankDim k) (forwardDim k) (center true w)))=
      observedHalf k false w := by
  apply Finset.sum_congr rfl
  intro j _
  have z : ((flankDim k-(2*j.val+1):ℕ):ℤ)-(flankDim k:ℤ)= -(2*(j.val:ℤ)+1) := by
    have h:=j.isLt
    unfold flankDim
    omega
  change readWord k (w (slot true (((flankDim k-(2*j.val+1):ℕ):ℤ)-(flankDim k:ℤ)))) j=
    readWord k (w (false,halfSite false j)) j
  rw [z,slot_left_A]
  congr 4
  simp [halfSite,leftSite]

open scoped Classical ENNReal NNReal Topology in
private theorem right_indexed_half (k : ℕ) (w : Holds) :
    outwardParity k (rightRead (k+1) (rootPacket (flankDim k) (forwardDim k) (center true w)))=
      observedHalf k true w := by
  apply Finset.sum_congr rfl
  intro j _
  have z : ((flankDim k+(2*j.val+1):ℕ):ℤ)-(flankDim k:ℤ)=2*(j.val:ℤ)+1 := by push_cast; ring
  change readWord k (w (slot true (((flankDim k+(2*j.val+1):ℕ):ℤ)-(flankDim k:ℤ)))) j=
    readWord k (w (false,halfSite true j)) j
  rw [z,slot_right_A]
  congr 4
  simp [halfSite,rightSite]

open scoped Classical ENNReal NNReal Topology in
private theorem central_indexed (k : ℕ) (w : Holds) :
    centerRead (k:=k+1) (by omega) (rootPacket (flankDim k) (forwardDim k) (center true w))=
      (w (true,0):ℝ) := by
  change ((w (slot true ((flankDim k:ℤ)-(flankDim k:ℤ)))):ℝ)=_
  rw [sub_self,show slot true 0=(true,0) by decide]

open scoped Classical ENNReal NNReal Topology in
private theorem native_gate_preimage (k : ℕ) (a b : ℝ) :
    center true ⁻¹' (rootPacket (flankDim k) (forwardDim k) ⁻¹'
      symmetricBinGate (k:=k+1) (by omega) (evenOutward k) (Ioc a b))=
      parityBin k (times a b) := by
  ext w
  change (outwardParity k (leftRead (k+1) (rootPacket _ _ (center true w)))=0 ∧
    outwardParity k (rightRead (k+1) (rootPacket _ _ (center true w)))=0 ∧
    centerRead (k:=k+1) (by omega) (rootPacket _ _ (center true w))∈Ioc a b) ↔ _
  rw [left_indexed_half,right_indexed_half,central_indexed]
  simp only [parityBin,mem_ofPred_eq,observedPair,Prod.mk.injEq,mem_Ioc,times]
  tauto

open scoped Classical ENNReal NNReal Topology in
/-- Exact native CP54 normalized bin for the original parity gate.
The formula applies at every degree to every half-open central bin. -/
theorem native_cp54_palm_bin (k c hc) (a b : ℝ) :
    observedBin (idealPath k c hc) (k:=k+1) (by omega) (evenOutward k) (Ioc a b)
        (∫ f,trueCount f ∂idealPath k c hc)=
      (dwell k c hc true (0:ZMod 2)).real (times a b)/4 := by
  let P := symmetricBinGate (k:=k+1) (by omega) (evenOutward k) (Ioc a b)
  have mP : MeasurableSet P :=
      symmetricBinGate_measurable (by omega) (even_outward_meas k) measurableSet_Ioc
  rw [observedBin,(ideal_oriented_rate k c hc).2]
  change wholeMean (idealPath k c hc) (flankDim k) (forwardDim k) P / (1/2)=_
  rw [ideal_whole_packet_mean k c hc _ _ mP]
  have e : atCross k c hc true
      (rootPacket (flankDim k) (forwardDim k) ⁻¹' P)=
       ((1:ℝ≥0∞)/4)*dwell k c hc true (0:ZMod 2) (times a b) := by
    rw [atCross,Measure.map_apply (center_meas true) ((root_packet_meas _ _) mP),
      native_gate_preimage,indexed_observed_half_bin k c hc (times_meas ..)]
  unfold Measure.real
  rw [e,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  ring

open scoped Classical ENNReal NNReal Topology in
private theorem exp_duration_bin (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) :
    expLaw (times l r)=ENNReal.ofReal (Real.exp (-l)-Real.exp (-r)) := by
  have m : Measurable Real.toNNReal := by fun_prop
  rw [expLaw,withDensity_apply _ (times_meas ..),clockVol,
    setLIntegral_map (times_meas ..) (by unfold lift age;fun_prop) m,
    posVol,Measure.restrict_restrict ((times_meas ..).preimage m)]
  have eq : Real.toNNReal ⁻¹' times l r ∩ Ioi (0:ℝ)=Ioc l r := by
    ext t
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      simpa [Real.coe_toNNReal _ h.le] using And.intro a b
    · intro h
      have pos := hl.trans_lt h.1
      refine ⟨?_,pos⟩
      change l<(t.toNNReal:ℝ) ∧ (t.toNNReal:ℝ)≤r
      simpa [Real.coe_toNNReal _ pos.le] using h
  rw [eq]
  have E : ∫⁻ t in Ioc l r,lift age t.toNNReal ∂volume =
      ∫⁻ t in Ioc l r,ENNReal.ofReal (Real.exp (-t)) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [lift,age,Real.coe_toNNReal _ (hl.trans ht.1.le)]
  rw [E,←ofReal_integral_eq_lintegral_ofReal]
  · rw [←intervalIntegral.integral_of_le hlr,intervalIntegral.integral_comp_neg,integral_exp]
  · exact (((Real.continuous_exp.comp continuous_neg).intervalIntegrable l r).1)
  · exact Eventually.of_forall (fun t=> (Real.exp_pos (-t)).le)

open scoped Classical ENNReal NNReal Topology in
/-- The literal original two-bin witness at every positive degree. -/
theorem native_cp54_all_degree_signal (k c hc) :
    let V := idealPath k c hc
    let rate := ∫ f,trueCount f ∂V
    observedBin V (k:=k+1) (by omega) (evenOutward k) (Ioc c (hi c)) rate=0 ∧
    observedBin V (k:=k+1) (by omega) (evenOutward k) (Ioc (hi c) (hi c+Real.log 2)) rate=
      Real.exp (-c)/16 := by
  dsimp only
  rw [native_cp54_palm_bin,native_cp54_palm_bin]
  have width : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lo : 0≤c := (Real.log_nonneg (by norm_num : (1:ℝ)≤3/2)).trans hc
  have h0 : 0≤hi c := lo.trans (le_add_of_nonneg_right width.le)
  have ex : Real.exp (-(Real.log 2))=(2:ℝ)⁻¹ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]
  unfold Measure.real
  rw [depleted_dwell k c hc (times_meas ..) (fun _ h=>h),
    neutral_dwell k c hc (0:ZMod 2) (times_meas ..) (fun _ h=>Or.inr h.1),
    exp_duration_bin _ _ h0 (le_add_of_nonneg_right width.le)]
  have q : Real.exp (-(hi c))-Real.exp (-(hi c+Real.log 2))=Real.exp (-c)/4 := by
    simp only [hi,neg_add,Real.exp_add,ex]
    ring
  rw [q,ENNReal.toReal_zero,ENNReal.toReal_ofReal (by positivity)]
  constructor <;> ring

open scoped Classical ENNReal NNReal Topology in
private theorem even_frontier_subset (k : ℕ) :
    frontier (evenOutward k) ⊆
      {v | ∃ j : Fin (k+1),v (outwardA k j)∈cuts (2^(k+1))} := by
  intro u
  contrapose
  intro hu
  have close (j : Fin (k+1)) :
      ∀ᶠ v in 𝓝 u,readWord k (v (outwardA k j))=readWord k (u (outwardA k j)) := by
    have m : ContinuousAt (fun v : Fin (flankDim k)→ℝ=>v (outwardA k j)) u :=
      (continuous_apply _).continuousAt
    exact m.eventually (read_word_locally_constant k (fun h=>hu ⟨j,h⟩))
  have joint := Filter.eventually_all.mpr close
  have loc : ∀ᶠ v in 𝓝 u,(v∈evenOutward k ↔ u∈evenOutward k) := by
    filter_upwards [joint] with v h
    have eq : outwardParity k v=outwardParity k u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h j]
    change outwardParity k v=0 ↔ outwardParity k u=0
    rw [eq]
  by_cases inU : u∈evenOutward k
  · have e : u∈interior (evenOutward k) :=
      mem_interior_iff_mem_nhds.mpr (loc.mono fun _ h=>h.mpr inU)
    exact fun f=>f.2 e
  · have e : u∈interior (evenOutward k)ᶜ :=
      mem_interior_iff_mem_nhds.mpr (loc.mono fun _ h q=>inU (h.mp q))
    rw [←frontier_compl]
    exact fun f=>f.2 e

open scoped Classical ENNReal NNReal Topology in
private def flankRead (k : ℕ) (right : Bool) :
    (Fin (flankDim k+forwardDim k)→ℝ)→(Fin (flankDim k)→ℝ) :=
  if right then rightRead (k+1) else leftRead (k+1)

open scoped Classical ENNReal NNReal Topology in
private def flankCoord (k : ℕ) (right : Bool) (j : Fin (k + 1)) :
    Fin (flankDim k+forwardDim k) :=
  if right then ⟨flankDim k+(2*j.val+1),by have h:=j.isLt;unfold flankDim forwardDim;omega⟩
  else ⟨flankDim k-(2*j.val+1),by unfold flankDim forwardDim;omega⟩

open scoped Classical ENNReal NNReal Topology in
private theorem flank_read_continuous (k : ℕ) (right : Bool) :
    Continuous (flankRead k right) := by
  cases right <;> apply continuous_pi <;> intro i <;> exact continuous_apply _

open scoped Classical ENNReal NNReal Topology in
private theorem flank_coord_eq (k : ℕ) (right : Bool) (j : Fin (k + 1))
    (p : Fin (flankDim k + forwardDim k) → ℝ) :
    flankRead k right p (outwardA k j)=p (flankCoord k right j) := by cases right <;> rfl

open scoped Classical ENNReal NNReal Topology in
private theorem parity_frontier_root_null (k c hc) (r : Bool) :
    ((atCross k c hc true).map (rootPacket (flankDim k) (forwardDim k)))
      (flankRead k r ⁻¹' frontier (evenOutward k))=0 := by
  let P := (atCross k c hc true).map (rootPacket (flankDim k) (forwardDim k))
  let D := cuts (2^(k+1))
  have sub : flankRead k r ⁻¹' frontier (evenOutward k) ⊆
      ⋃ j : Fin (k+1),⋃ u : D, (fun p : Fin (flankDim k+forwardDim k)→ℝ=>p
        (flankCoord k r j)) ⁻¹' {(u:ℝ)} := by
    intro p hp
    obtain ⟨j,u⟩:=even_frontier_subset k hp
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨⟨_,u⟩,?_⟩⟩
    change p (flankCoord k r j)=flankRead k r p (outwardA k j)
    rw [flank_coord_eq]
  apply measure_mono_null sub
  exact measure_iUnion_null fun j=>measure_iUnion_null fun u=>
    packet_coordinate_null k c hc (flankDim k) (forwardDim k) (flankCoord k r j) (u:ℝ)

open scoped Classical ENNReal NNReal Topology in
private theorem center_root_boundary_null (k c hc) {a b : ℝ} (lt : a < b) :
    ((atCross k c hc true).map (rootPacket (flankDim k) (forwardDim k)))
      (centerRead (k:=k+1) (by omega) ⁻¹' frontier (Ioc a b))=0 := by
  rw [frontier_Ioc lt,show ({a,b}:Set ℝ)={a}∪{b} by ext z; simp [or_comm],preimage_union]
  let j : Fin (flankDim k+forwardDim k) := ⟨flankDim k,by unfold flankDim forwardDim;omega⟩
  exact measure_union_null
    (packet_coordinate_null k c hc (flankDim k) (forwardDim k) j a)
    (packet_coordinate_null k c hc (flankDim k) (forwardDim k) j b)

open scoped Classical ENNReal NNReal Topology in
private theorem whole_null_from_root (k c hc)
    {E : Set (Fin (flankDim k + forwardDim k) → ℝ)} (mE : MeasurableSet E)
    (z : ((atCross k c hc true).map (rootPacket (flankDim k) (forwardDim k))) E = 0) :
    wholeMean (idealPath k c hc) (flankDim k) (forwardDim k) E=0 := by
  rw [Measure.map_apply (root_packet_meas _ _) mE] at z
  rw [ideal_whole_packet_mean k c hc _ _ mE]
  simp [Measure.real,z]

open scoped Classical ENNReal NNReal Topology in
/-- All original left/right and selected central boundary events
are really null in the measured physical CP54 packet law. -/
theorem native_cp54_all_degree_boundaries (k c hc) {a b : ℝ} (lt : a < b) :
    let V := idealPath k c hc
    let l := flankDim k
    let r := forwardDim k
    wholeMean V l r (leftRead (k+1) ⁻¹' frontier (evenOutward k))=0 ∧
    wholeMean V l r (rightRead (k+1) ⁻¹' frontier (evenOutward k))=0 ∧
    wholeMean V l r (symmetricBinGate (k:=k+1) (by omega) (evenOutward k) (frontier (Ioc a b)))=0 ∧
    wholeMean V l r (frontier (symmetricBinGate (k:=k+1)
      (by omega) (evenOutward k) (Ioc a b)))=0 := by
  dsimp only
  have L : Continuous (leftRead (k+1)) := flank_read_continuous k false
  have R : Continuous (rightRead (k+1)) := flank_read_continuous k true
  have C : Continuous (centerRead (k:=k+1) (by omega)) := continuous_apply _
  have hL := parity_frontier_root_null k c hc false
  have hR := parity_frontier_root_null k c hc true
  have hC := center_root_boundary_null k c hc lt
  refine ⟨whole_null_from_root k c hc (L.measurable isClosed_frontier.measurableSet) hL,
    whole_null_from_root k c hc (R.measurable isClosed_frontier.measurableSet) hR,?_,?_⟩
  · apply whole_null_from_root k c hc
      (symmetricBinGate_measurable (by omega) (even_outward_meas k) isClosed_frontier.measurableSet)
    exact measure_mono_null (fun _ h=>h.2.2) hC
  · apply whole_null_from_root k c hc isClosed_frontier.measurableSet
    change ((atCross k c hc true).map (rootPacket (flankDim k) (forwardDim k)))
      (frontier ((leftRead (k+1) ⁻¹' evenOutward k) ∩
        ((rightRead (k+1) ⁻¹' evenOutward k) ∩ (centerRead (k:=k+1) (by omega) ⁻¹' Ioc a b))))=0
    exact null_frontier_inter (measure_mono_null (L.frontier_preimage_subset _) hL)
      (null_frontier_inter (measure_mono_null (R.frontier_preimage_subset _) hR)
        (measure_mono_null (C.frontier_preimage_subset _) hC))

end
end U12B314
