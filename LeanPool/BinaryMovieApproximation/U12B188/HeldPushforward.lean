/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B188.MicroscopicFiber
public import LeanPool.BinaryMovieApproximation.U12B188.TaggedRead

/-! Actual all-length central-count held-block law on the exact
common chronological CP38 reference. -/

@[expose] public section
namespace U12B188
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [Fintype X] in
theorem tagged_law_decomp [Finite X] (M : Measure (AllTraces X)) {S : Set (AllTraces X)}
    (mS : MeasurableSet S) :
    M S = ∑' n, M (Sigma.mk n '' ((Sigma.mk n : Trace X n → AllTraces X) ⁻¹' S)) := by
  classical
  let := Fintype.ofFinite X
  let A (n : ℕ) :=
    (Sigma.mk n : Trace X n → AllTraces X) '' ((Sigma.mk n : Trace X n → AllTraces X) ⁻¹' S)
  have eq : S = ⋃ n, A n := by
    ext p
    constructor
    · intro a
      exact mem_iUnion.mpr ⟨p.1, p.2, a, by cases p; rfl⟩
    · intro h
      obtain ⟨n, z, zin, eq⟩ := mem_iUnion.mp h
      exact eq ▸ zin
  have dis : Pairwise (Disjoint on A) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro p ⟨z, _, hz⟩ ⟨w, _, hw⟩
    exact ne (congrArg Sigma.fst (hz.trans hw.symm))
  calc
    _ = M (⋃ n, A n) := congrArg M eq
    _ = _ := measure_iUnion dis (fun n => measurable_fiberImage ((measurable_fiber n) mS))

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Law of the length-tagged held trace read from the entrance-weighted future. -/
def physicalHeld (seed : X) (d : X → Bool) (k : ℕ) : Measure (AllTraces X) :=
  (outerRayLaw C P d).map (taggedRead seed d k)

include law in
theorem outerRay_CP38_fiber (seed : X) (d : X → Bool) (k n : ℕ) {A : Set (Trace X n)}
    (mA : MeasurableSet A) :
    outerRayLaw C P d (observedStop d k n A)=U12B169.law C d k (Sigma.mk n '' A) := by
  rw [←native_CP38_fiber C P law seed d k n mA,
    native_central_outer_future C P law seed d _ (observedStop_meas d k n mA),
    outerRay_apply C P d (observedStop_meas d k n mA)]

include law in
/-- Exact all-length chronological joint measure of the actual
physical outer-rooted held record. Unlike the per-length law, this
pushforward includes every stationary crossing almost surely. -/
theorem physicalHeld_eq_CP38 (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    physicalHeld C P seed d k=U12B169.law C d k := by
  ext S mS
  have mapM := taggedRead_meas seed d k
  have R := Measure.restrict_eq_self_of_ae_mem (native_finished_ae C P law seed d k hk)
  rw [physicalHeld,Measure.map_apply mapM mS]
  calc
    _=((outerRayLaw C P d).restrict (finished d k)) (taggedRead seed d k ⁻¹' S) :=
      congrArg (fun M : Measure (PositiveRay X)=>M (taggedRead seed d k ⁻¹' S)) R.symm
    _=∑' n,outerRayLaw C P d (observedStop d k n ((Sigma.mk n : Trace X n→AllTraces X) ⁻¹' S)) := by
      rw [Measure.restrict_apply (mS.preimage mapM),tagged_preimage,
        measure_iUnion (observed_fibers_disjoint d k S)
          (fun n=>observedStop_meas d k n ((measurable_fiber n) mS))]
    _=_ := by
      rw [tagged_law_decomp (U12B169.law C d k) mS]
      exact tsum_congr (fun n=>outerRay_CP38_fiber C P law seed d k n ((measurable_fiber n) mS))

include law in
/-- The original physically counted central sample, rerooted at
its real outer entrance, has literally the CP38 common-reference
held law for every measurable test across all microscopic lengths. -/
theorem original_physical_held_law (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    {S : Set (AllTraces X)} (mS : MeasurableSet S) :
    (∫⁻ f,nativeCount (opp d) 0
      (pullMark (toOuter d (k-1)) (outerFutureMark (taggedRead seed d k ⁻¹' S))) f ∂P)=
      U12B169.law C d k S := by
  have B := mS.preimage (taggedRead_meas seed d k)
  calc
    _=outerRayLaw C P d (taggedRead seed d k ⁻¹' S) := by
      rw [native_central_outer_future C P law seed d _ B,outerRay_apply C P d B]
    _=physicalHeld C P seed d k S := (Measure.map_apply (taggedRead_meas seed d k) mS).symm
    _=_ := by rw [physicalHeld_eq_CP38 C P law seed d k hk]

include law in
theorem original_held_total_mass (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    U12B169.law C d k univ=ENNReal.ofReal (∑ x : Inside d,entering C d x) := by
  have yes := original_physical_held_law C P law seed d k hk (S:=univ) MeasurableSet.univ
  have all : outerFutureMark (univ : Set (PositiveRay X))=univ := by simp [outerFutureMark,anchored]
  rw [preimage_univ,all] at yes
  simp only [pullMark,preimage_univ] at yes
  rw [←yes,native_central_total_mass C P law seed d (k-1)]

include law in
/-- Reversing the actual held record in its exact ordering gives
the actual physical held law of the stationary reversed rival. -/
theorem physicalHeld_reverses (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k)
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure Q]
    (rLaw : hiddenLaw (rivalSkeleton (reversedRival C)) (Q.map Subtype.val)) :
    (physicalHeld C P seed d k).map allRev=physicalHeld (reversedRival C) Q seed d k := by
  rw [physicalHeld_eq_CP38 C P law seed d k hk,
    physicalHeld_eq_CP38 (reversedRival C) Q rLaw seed d k hk,law_reverses C d k]

end
end U12B188
