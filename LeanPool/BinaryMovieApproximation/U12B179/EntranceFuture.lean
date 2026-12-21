/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.WholeFuture

/-! Exact complete future-ray law at an actual stationary color
entrance, by finite cylinder uniqueness of the finite count measure. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Restrict a nonnegative-time ray to its initial window of length `L`. -/
def crop (L : ℝ) (m : PositiveRay X) (q : Icc 0 L) := m ⟨q.val,q.property.1⟩

omit [Fintype X] [DecidableEq X] in
theorem bound_atom (J : Finset (Ici (0 : ℝ))) (v : J → X) :
    ∃ (L : ℝ) (_ : 0≤L) (B : Set (Icc 0 L→X)), MeasurableSet B ∧
      crop L ⁻¹' B=atom J v := by
  let L := ∑ j : J,(j.val:ℝ)
  have hL : 0≤L := Finset.sum_nonneg (fun j _=>j.val.property)
  have le (j : J) : (j.val:ℝ)≤L :=
    Finset.single_le_sum (f:=fun i : J=>(i.val:ℝ)) (fun i _=>i.val.property) (Finset.mem_univ j)
  let read (m : Icc 0 L→X) (j : J) := m ⟨j.val, j.val.property,le j⟩
  let B := read ⁻¹' {v}
  have mr : Measurable read := Measurable.of_eval (fun j=>measurable_pi_apply (X:=fun _ :
    Icc 0 L=>X) ⟨j.val,j.val.property,le j⟩)
  exact ⟨L,hL,B,(measurableSet_singleton _).preimage mr,rfl⟩

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Future-ray measure obtained by pinning the path’s state at time zero. -/
def pinnedFuture (e : X) : Measure (PositiveRay X) := (pinned C P 0 e).map wholeMovie

include law in
/-- The exact full positive-ray measure of all actual stationary
physical jumps with this ordered edge, restricted to any measurable
time set. The mark is the same film after the same real jump. -/
theorem whole_future_law (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    wholeIntensity C P law x e mE=
      (directedFlux C x e*volume (E∩Ioo 0 1)) • pinnedFuture C P e := by
  let _ : IsFiniteMeasure (wholeIntensity C P law x e mE) := wholeIntensity_finite C P law x e mE
  apply atom_ext
  intro J v
  obtain ⟨L,hL,B,mB,eq⟩:=bound_atom J v
  rw [←eq,wholeIntensity_apply C P law x e mE,_root_.smul_apply,smul_eq_mul,
    pinnedFuture,Measure.map_apply wholeMovie_meas (eq.symm ▸ atom_meas J v)]
  · have times (f : RegularPath X) : wholeTimes E (crop L ⁻¹' B) f = queryTimes L E B f := rfl
    simp_rw [times]
    exact native_future_campbell C P law L hL x e mE mB
  · exact eq.symm ▸ atom_meas J v

include law in
theorem whole_future_campbell (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,((jumpSet f x e∩wholeTimes E B f).ncard:ℝ≥0∞) ∂P)=
      directedFlux C x e*volume (E∩Ioo 0 1)*(pinnedFuture C P e) B := by
  rw [←wholeIntensity_apply C P law x e mE mB,whole_future_law C P law x e mE,
    _root_.smul_apply,smul_eq_mul]

include law in
/-- The real future ray observed from each physical crossing into
state e, counting every such arrival, has exactly the native law
pinned in e; there is no assumption on an arbitrary stopping field. -/
theorem native_entrance_future (d : X → Bool) (e : Inside d) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,((arrivals d f e (wholeTimes E B f)).ncard:ℝ≥0∞) ∂P)=
      ENNReal.ofReal (entering C d e)*volume (E∩Ioo 0 1)*(pinnedFuture C P e) B := by
  have ae (x : Inside (opp d)) :
      AEMeasurable (fun f=>((jumpSet f (x:X) (e:X)∩wholeTimes E B f).ncard:ℝ≥0∞)) P := by
    simp_rw [←pathCount_apply (x:X) (e:X) E _ mB]
    exact pathCount_ae C P law x e mE mB
  simp_rw [arrival_card,Nat.cast_sum]
  rw [lintegral_finsetSum' (μ:=P) (Finset.univ : Finset (Inside (opp d))) (fun x _=>ae x)]
  simp_rw [whole_future_campbell C P law _ _ mE mB,directedFlux]
  rw [←Finset.sum_mul,←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg
    (fun x _=>mul_nonneg (C.positive _).le (C.nonneg ..))]
  change ENNReal.ofReal (∑ x : Inside (opp d),A62U12.Ideal.flux C x e)*_*_ = _
  rw [opposite_entry_sum]

include law in
omit [IsProbabilityMeasure P] in
theorem pinnedFuture_probability (e : X) : IsProbabilityMeasure (pinnedFuture C P e) := by
  constructor
  rw [pinnedFuture,Measure.map_apply wholeMovie_meas MeasurableSet.univ,preimage_univ,pinned_mass C
    P law]

include law in
/-- Normalized actual count-Palm entrance law for arbitrary measurable
native full future rays. Ingress state and its time are kept as marks. -/
theorem native_count_palm_future (d : X → Bool) (e : Inside d)
    (pos : 0 < ∑ i : Inside d, entering C d i) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,((arrivals d f e (wholeTimes E B f)).ncard:ℝ≥0∞) ∂P).toReal /
      (∫⁻ f,((crossings d f univ).ncard:ℝ≥0∞) ∂P).toReal =
    (entering C d e/(∑ i : Inside d,entering C d i))*(volume (E∩Ioo 0 1)).toReal*
      ((pinnedFuture C P e) B).toReal := by
  rw [native_entrance_future C P law d e mE mB,
    native_total_crossing_measure C P law d MeasurableSet.univ,univ_inter,Real.volume_Ioo]
  norm_num only [sub_zero,ENNReal.ofReal_one,mul_one,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal (U12B161.entering_nonneg C d e)]
  ring

end
end U12B179
