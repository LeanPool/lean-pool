/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B188.HeldPushforward

/-! Exact real count-Palm movement to any chronological phase.
The marked path is the same native line at its actual ingress,
not a fresh independent draw for that phase. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Pull a path event back along rerooting at a clock-selected time. -/
def rerootEvent (F : Points X → ℝ) (B : Set (RegularPath X)) : Set (RegularPath X) :=
  (fun f=>timeShift (F (0,f)) f) ⁻¹' B

omit [DecidableEq X] in
omit [Fintype X] in
theorem rerootEvent_meas [Finite X] {F : Points X → ℝ} (mF : Measurable F)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) : MeasurableSet (rerootEvent F B) := by
  classical
  let := Fintype.ofFinite X
  exact
    mB.preimage (shift_flow_meas.comp ((mF.comp measurable_prodMk_left).prodMk measurable_id))

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem anchored_reroot [Finite X] {F : Points X → ℝ} (cov : EquivariantPoint F)
    (B : Set (RegularPath X)) :
    anchored (rerootEvent F B)=pullMark F (anchored B) := by
  let : Fintype X := Fintype.ofFinite X
  ext p
  rcases p with ⟨t,f⟩
  change timeShift (F (0,timeShift t f)) (timeShift t f)∈B↔timeShift (F (t,f)) f∈B
  rw [timeShift_add,←cov t 0 f,add_zero]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem collapse_reroot [Finite X] {d e : X → Bool} {F G : Points X → ℝ} {f : RegularPath X}
    (h : MatchLine d e F G f) (cov : EquivariantPoint F)
    (B : Set (RegularPath X)) (b : ℝ) :
    nativeCount e b (pullMark G (anchored (rerootEvent F B))) f=nativeCount e b (anchored B) f := by
  let : Fintype X := Fintype.ofFinite X
  rw [anchored_reroot cov]
  unfold nativeCount
  congr 2
  ext t
  constructor
  · rintro ⟨w,ing,mark⟩
    refine ⟨w,ing,?_⟩
    change timeShift (F (G (t,f),f)) f∈B at mark
    rwa [(h.backward t ing).2] at mark
  · rintro ⟨w,ing,mark⟩
    refine ⟨w,ing,?_⟩
    change timeShift (F (G (t,f),f)) f∈B
    rwa [(h.backward t ing).2]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
omit [IsProbabilityMeasure P] in
theorem native_phase_transport (seed : X) (d e : X → Bool) {F G : Points X → ℝ}
    (mF : Measurable F) (mG : Measurable G) (cov : EquivariantPoint F)
    (matchAE : ∀ᵐ f ∂P, MatchLine d e F G f) {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (anchored (rerootEvent F B)) f ∂P)=
      ∫⁻ f,nativeCount e 0 (anchored B) f ∂P := by
  rw [native_mark_transport C P law seed d e mF mG cov matchAE (rerootEvent_meas mF mB)]
  exact lintegral_congr_ae (matchAE.mono (fun _ h=>collapse_reroot h cov B 0))

include law in
theorem native_even_phase (seed : X) (d : X → Bool) (i : ℕ) {B : Set (RegularPath X)} (mB :
    MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (anchored (rerootEvent (walk d true i) B)) f ∂P)=
      ∫⁻ f,nativeCount d 0 (anchored B) f ∂P := by
  have aq : ∀ᵐ f ∂P,Bilateral d f :=
    eventually_all.mpr (fun s=>native_recurrent C P law seed d s)
  exact native_phase_transport C P law seed d d (walk_meas d true i) (walk_meas d false i)
    (walk_eqv d true i) (aq.mono (fun _ h=>walk_pair d i h)) mB

include law in
theorem native_odd_phase (seed : X) (d : X → Bool) (i : ℕ) {B : Set (RegularPath X)} (mB :
    MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (anchored (rerootEvent (toCentral d i) B)) f ∂P)=
      ∫⁻ f,nativeCount (opp d) 0 (anchored B) f ∂P :=
  native_phase_transport C P law seed d (opp d) (toCentral_meas d i) (toOuter_meas d i)
    (toCentral_eqv d i) (physical_reroot_ae C P law seed d i) mB

include law in
/-- A true phase mark read from the physical outer-rooted block
in the original central-count sample. -/
theorem native_central_phase (seed : X) (d e : X → Bool) (central : ℕ) {F G : Points X → ℝ}
    (mF : Measurable F) (mG : Measurable G) (cov : EquivariantPoint F)
    (matchAE : ∀ᵐ f ∂P, MatchLine d e F G f) {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount (opp d) 0 (pullMark (toOuter d central) (anchored (rerootEvent F B))) f ∂P)=
      ∫⁻ f,nativeCount e 0 (anchored B) f ∂P := by
  rw [←native_outer_central_transport C P law seed d central (rerootEvent_meas mF mB)]
  exact native_phase_transport C P law seed d e mF mG cov matchAE mB

end
end U12B191
