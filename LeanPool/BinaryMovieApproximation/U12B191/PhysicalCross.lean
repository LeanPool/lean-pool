/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.PhaseReroot

/-! Exact directed and endpoint marginals of each indexed crossing
in the native central-count sample, including its pre-jump label. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Paths having the specified directed jump at time zero. -/
def edgeAtZero (x e : X) : Set (RegularPath X) := {f | Jump f x e 0}

omit [DecidableEq X] in
omit [Fintype X] in
theorem edgeAtZero_meas (x e : X) [Finite X] : MeasurableSet (edgeAtZero x e) := by
  classical
  let := Fintype.ofFinite X
  exact
    (jump_joint_meas x e).preimage (measurable_prodMk_left (x:=0))

/-- Paths taking the specified state at time zero. -/
def stateAtZero (e : X) : Set (RegularPath X) := regPin 0 e

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem section_edge [Finite X] (x e : X) (f : RegularPath X) :
    sectionMark (anchored (edgeAtZero x e)) f={t | Jump f x e t} := by
  let : Fintype X := Fintype.ofFinite X
  ext t
  change Jump (timeShift t f) x e 0↔_
  simpa only [add_zero,mem_ofPred_eq] using (jump_shift (f:=f) (a:=t) (t:=0) (x:=x) (e:=e))

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem section_state (e : X) (f : RegularPath X) :
    sectionMark (anchored (stateAtZero (e:X))) f={t | f.val t=e} := by
  ext t
  change f.val (0+t)=e ↔ _
  simp

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem section_edge_count [Finite X] (d : X → Bool) (f : RegularPath X) {x e : X}
    (hx : d x = false) (he : d e = true) :
    crossings d f (sectionMark (anchored (edgeAtZero x e)) f)=jumpSet f x e := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [section_edge,crossings_ingress]
  ext t
  exact ⟨fun ⟨⟨w,_⟩,h⟩=>⟨w,h⟩,fun ⟨w,h⟩=>⟨⟨w,x,e,hx,he,h⟩,h⟩⟩

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem section_state_count [Finite X] (d : X → Bool) (f : RegularPath X) (e : Inside d) :
    crossings d f (sectionMark (anchored (stateAtZero (e:X))) f)=arrivals d f e univ := by
  let : Fintype X := Fintype.ofFinite X
  rw [section_state,crossings_ingress]
  ext t
  constructor
  · rintro ⟨⟨ht,x,y,hx,hy,j⟩,eq⟩
    have z : y=(e:X) := j.2.1.symm.trans eq
    subst y
    exact mem_iUnion.mpr ⟨⟨x,by simp [opp,hx]⟩,⟨ht,j⟩,mem_univ _⟩
  · intro h
    obtain ⟨x,⟨ht,j⟩,_⟩:=mem_iUnion.mp h
    exact ⟨⟨ht,x,e,by simpa [opp] using x.property,e.property,j⟩,j.2.1⟩

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_ingress_edge (d : X → Bool) {x e : X} (hx : d x = false) (he : d e = true) :
    (∫⁻ f,nativeCount d 0 (anchored (edgeAtZero x e)) f ∂P)=ENNReal.ofReal (flux C x e) := by
  change (∫⁻ f,nativeCount d 0 (anchored (edgeAtZero x e)) f ∂P)=ENNReal.ofReal (C.π x*C.rate x e)
  rw [←native_full_directed_count C P law x e]
  apply lintegral_congr_ae
  exact (native_count_open_agree_ae C P law d (anchored (edgeAtZero x e))).mono (fun f h=>by
    rw [section_edge_count d f hx he] at h
    exact h.symm)

include law in
theorem native_ingress_state (d : X → Bool) (e : Inside d) :
    (∫⁻ f,nativeCount d 0 (anchored (stateAtZero (e:X))) f ∂P)=ENNReal.ofReal (entering C d e) := by
  calc
    _=(∫⁻ f,((arrivals d f e univ).ncard:ℝ≥0∞) ∂P) := by
      apply lintegral_congr_ae
      exact (native_count_open_agree_ae C P law d (anchored (stateAtZero (e:X)))).mono (fun f h=>by
        rw [section_state_count d f e] at h
        exact h.symm)
    _=_ := by rw [native_entrance_measure C P law d e MeasurableSet.univ];simp

/-- Expected native count of opposite-side marks pulled back from the specified central-phase
event. -/
def sampledMark (d : X → Bool) (central : ℕ) (B : Set (RegularPath X)) : ℝ≥0∞ :=
  ∫⁻ f,nativeCount (opp d) 0 (pullMark (toOuter d central) (anchored B)) f ∂P

include law in
theorem sampled_even_mark (seed : X) (d : X → Bool) (central i : ℕ)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    sampledMark P d central (rerootEvent (walk d true i) B)=
      ∫⁻ f,nativeCount d 0 (anchored B) f ∂P := by
  unfold sampledMark
  rw [←native_outer_central_transport C P law seed d central
    (rerootEvent_meas (walk_meas d true i) mB)]
  exact native_even_phase C P law seed d i mB

include law in
theorem sampled_odd_mark (seed : X) (d : X → Bool) (central i : ℕ)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    sampledMark P d central (rerootEvent (toCentral d i) B)=
      ∫⁻ f,nativeCount (opp d) 0 (anchored B) f ∂P := by
  unfold sampledMark
  rw [←native_outer_central_transport C P law seed d central
    (rerootEvent_meas (toCentral_meas d i) mB)]
  exact native_odd_phase C P law seed d i mB

include law in
theorem sampled_even_edge (seed : X) (d : X → Bool) (central i : ℕ)
    (x : Inside (opp d)) (e : Inside d) :
    sampledMark P d central (rerootEvent (walk d true i) (edgeAtZero x e))=
      ENNReal.ofReal (flux C x e) := by
  rw [sampled_even_mark C P law seed d central i (edgeAtZero_meas _ _)]
  exact native_ingress_edge C P law d (by simpa [opp] using x.property) e.property

include law in
theorem sampled_odd_edge (seed : X) (d : X → Bool) (central i : ℕ)
    (x : Inside d) (e : Inside (opp d)) :
    sampledMark P d central (rerootEvent (toCentral d i) (edgeAtZero x e))=
      ENNReal.ofReal (flux C x e) := by
  rw [sampled_odd_mark C P law seed d central i (edgeAtZero_meas _ _)]
  exact native_ingress_edge C P law (opp d) (by simp [opp,x.property]) e.property

include law in
theorem sampled_front_state (seed : X) (d : X → Bool) (central : ℕ) (e : Inside d) :
    sampledMark P d central (stateAtZero (e:X))=ENNReal.ofReal (entering C d e) := by
  unfold sampledMark
  rw [←native_outer_central_transport C P law seed d central (show MeasurableSet (stateAtZero
    (e:X)) from regPin_meas 0 (e:X))]
  exact native_ingress_state C P law d e

end
end U12B191
