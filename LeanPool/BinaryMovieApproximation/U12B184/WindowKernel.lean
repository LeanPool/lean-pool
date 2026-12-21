/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.FirstSample

/-! Local microscopic pinned split on every measurable time test
and the entire native future, not just finite readouts. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

/-- Rays whose first jump has the specified destination and a waiting time in the test set
before the horizon. -/
def waitWindow (x e : X) (h : ℝ) (E : Set ℝ) : Set (PositiveRay X) :=
  {m | (firstRec x m).1∈E∩Ioo 0 h ∧ (firstRec x m).2.1=e}

theorem waitWindow_meas (x e : X) (h : ℝ) {E : Set ℝ} (mE : MeasurableSet E) :
    MeasurableSet (waitWindow x e h E) :=
  ((mE.inter measurableSet_Ioo).preimage (firstRec_meas x).fst).inter
    (measurableSet_eq_fun (firstRec_meas x).snd.fst measurable_const)

/-- Residual-ray law obtained by restricting the pinned future to first jumps in the specified
window. -/
def windowLaw (x e : X) (h : ℝ) (E : Set ℝ) : Measure (PositiveRay X) :=
  ((pinnedFuture C P x).restrict (waitWindow x e h E)).map (fun m=>(firstRec x m).2.2)

omit [IsProbabilityMeasure P] in
theorem windowLaw_apply (x e : X) (h : ℝ) (E : Set ℝ)
    {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    windowLaw C P x e h E B =
      pinnedFuture C P x (firstRec x ⁻¹' ((E∩Ioo 0 h) ×ˢ ({e} ×ˢ B))) := by
  have f := (firstRec_meas x).snd.snd
  rw [windowLaw,Measure.map_apply f mB,Measure.restrict_apply (mB.preimage f)]
  congr 1
  ext m
  change ((firstRec x m).2.2∈B ∧ ((firstRec x m).1∈E∩Ioo 0 h ∧ (firstRec x m).2.1=e)) ↔
    (firstRec x m).1∈E∩Ioo 0 h ∧ (firstRec x m).2.1=e ∧ (firstRec x m).2.2∈B
  tauto

include law in
theorem pinned_first_window (x e : X) (h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L)
    {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    pinned C P 0 x (firstFuture h L x e E B)=
      (∫⁻ s in E∩Ioo 0 h,ENNReal.ofReal (nativeRace C x e s))*futureMass C P L e B := by
  let T := h+L+1
  have hT : 0<T := by dsimp [T];linarith
  have room : h+L<T := by dsimp [T];linarith
  have v := pinned_future_flux C P law hT room hL x e mE mB
  have mtest := futureTest_meas T h L x e mE mB
  rw [Measure.map_apply (movie_meas T) mtest] at v
  rw [pinned_agree C P 0 x (firstFuture_meas h L hh hL x e mE mB)
    (mtest.preimage (movie_meas T)) (fun f pin=>by
      rw [movie_future_literal f hT hL room x e E B]
      exact and_iff_left pin),v]

include law in
theorem exact_window_ray (x e : X) (h : ℝ) (hh : 0 < h) {E : Set ℝ} (mE : MeasurableSet E) :
    windowLaw C P x e h E =
      (∫⁻ s in E∩Ioo 0 h,ENNReal.ofReal (nativeRace C x e s)) • pinnedFuture C P e := by
  let _ : IsProbabilityMeasure (pinnedFuture C P x) := pinnedFuture_probability C P law x
  let _ : IsFiniteMeasure (windowLaw C P x e h E) := by
    unfold windowLaw
    infer_instance
  apply atom_ext
  intro J v
  obtain ⟨L,hL,B,mB,eq⟩:=bound_atom J v
  have mb : MeasurableSet (crop L ⁻¹' B) := mB.preimage (crop_meas L)
  rw [←eq,windowLaw_apply C P x e h E mb,_root_.smul_apply,smul_eq_mul,pinnedFuture,
    Measure.map_apply wholeMovie_meas ((firstRec_meas x) ((mE.inter measurableSet_Ioo).prod
      ((measurableSet_singleton e).prod mb)))]
  have eqP : (pinnedFuture C P e) (crop L ⁻¹' B)=futureMass C P L e B := by
    rw [pinnedFuture,Measure.map_apply wholeMovie_meas mb,futureMass]
    rfl
  rw [eqP,pinned_agree C P 0 x ((firstRec_meas x) ((mE.inter measurableSet_Ioo).prod
      ((measurableSet_singleton e).prod mb)) |>.preimage wholeMovie_meas)
    (firstFuture_meas h L hh hL x e mE mB) (fun f pin=>by
      change firstRec x (wholeMovie f)∈(E∩Ioo 0 h) ×ˢ ({e} ×ˢ (crop L ⁻¹' B)) ↔ _
      rw [firstRec_literal_window x e f pin h E]
      rfl)]
  exact pinned_first_window C P law x e h L hh hL mE mB

end
end U12B184
