/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.FirstFuture

/-! First-cell joint marked intensity factors by the exact pinned
native continuation in the actual successor, on bounded full rays. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

omit [DecidableEq X] in
omit [Fintype X] in
theorem movie_meas [Finite X] (T : ℝ) : Measurable (movie (X := by
  classical
  letI := Fintype.ofFinite X
  exact
    X) T) :=
      (ray_meas _).comp (observeReg_meas _)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem constant_not_futureTest (T h L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X)) :
    (fun _ : Icc 0 T=>x)∉futureTest T h L x e E B := by
  intro v
  have k : flagRay T x (fun _=>x)=(fun _=>(false,x)) := by funext u;simp [flagRay,flagged,atMicro]
  exact uncaught T x e (E∩Ioo 0 h) (by simpa only [mem_preimage,k] using v.1)

include law in
theorem pinned_future_flux {T h L : ℝ} (hT : 0 < T) (room : h + L < T) (hL : 0 ≤ L) (x e : X)
    {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    (pinned C P 0 x).map (movie T) (futureTest T h L x e E B) =
      (∫⁻ s in E ∩ Ioo 0 h, ENNReal.ofReal (nativeRace C x e s)) * futureMass C P L e B := by
  let H := futureTest T h L x e E B
  have mH : MeasurableSet H := futureTest_meas T h L x e mE mB
  let A := E ∩ Ioo 0 h
  have mA : MeasurableSet A := mE.inter measurableSet_Ioo
  have sub : A ⊆ Ioo 0 T := fun s hs => ⟨hs.2.1, by linarith [hs.2.2]⟩
  have v :=
    congrArg (fun M : Measure (Icc 0 T → X) => M H)
      (actual_microscopic_ray C P law 0 T hT.le x)
  change
    (pinned C P 0 x).map (movie T) H =
      (ENNReal.ofReal (Real.exp (-exits C x * (T - 0))) •
            Measure.dirac (fun _ : Icc 0 T => x) +
          ∑ j, markedBranch C (atMicro x) P id x 0 T (seed x) j)
        H at v
  rw [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply' _ mH,
    Set.indicator_of_notMem (constant_not_futureTest T h L x e E B), smul_zero, zero_add,
    branches_value C (atMicro x) P id x 0 T (seed x) mH] at v
  rw [v, fluxInt, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [sub_zero, race_exit_density]
  have val (s : ℝ) (ss : s ∈ Ioo 0 T) :
    (∑ j,
        ENNReal.ofReal (nativeRace C x j s) *
          pinned C P s j ((fun f => spliceMovie T x s f) ⁻¹' H)) =
      A.indicator (fun t => ENNReal.ofReal (nativeRace C x e t) * futureMass C P L e B) s := by
    rw [Finset.sum_eq_single e]
    · by_cases neq : e = x
      · subst e
        by_cases se : s ∈ A
        · rw [Set.indicator_of_mem se]; simp [nativeRace, C.loop]
        · rw [Set.indicator_of_notMem se]; simp [nativeRace, C.loop]
      · rw [pinned_future_test C P law ss room neq mE mB]
        by_cases se : s ∈ A
        · rw [Set.indicator_of_mem se,
            ite_eq_left (show s ∈ E ∩ Ioo 0 h ∧ e = e from ⟨se, rfl⟩)]
        · rw [Set.indicator_of_notMem se,
            ite_eq_right (show ¬(s ∈ E ∩ Ioo 0 h ∧ e = e) from fun z => se z.1), mul_zero]
    · intro j _ ne
      by_cases jx : j = x
      · subst j
        simp [nativeRace, C.loop]
      · rw [pinned_future_test C P law ss room jx mE mB]
        simp [ne]
    · simp
  change
    (∫⁻ s in Ioo 0 T,
        ∑ j,
          ENNReal.ofReal (nativeRace C x j s) *
            pinned C P s j ((fun f => spliceMovie T x s f) ⁻¹' H)) =
      _
  calc
    _ =
        (∫⁻ s in Ioo 0 T,
          A.indicator (fun t => ENNReal.ofReal (nativeRace C x e t) * futureMass C P L e B)
            s) := by
      apply lintegral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioo).mono (fun s ss => val s ss)
    _ = _ := by
      rw [lintegral_indicator mA, Measure.restrict_restrict mA, inter_eq_left.mpr sub,
        lintegral_mul_const _ (micro_race_cont C x e).measurable.ennreal_ofReal]

include law in
/-- Actual first future-ray mark factors with the exact first-jump
time/edge law, not just its small-time derivative. -/
theorem native_first_future_mass (h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (x e : X)
    {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    P (firstFuture h L x e E B)=P (firstMarked h x e E)*futureMass C P L e B := by
  let T := h+L+1
  have hT : 0<T := by dsimp [T];linarith
  have room : h+L<T := by dsimp [T];linarith
  have firstEq : firstFuture h L x e E B=movie T ⁻¹' futureTest T h L x e E B∩regPin 0 x :=
    Set.ext (fun f=>movie_future_literal f hT hL room x e E B)
  have mH := futureTest_meas T h L x e mE mB
  have v := pinned_future_flux C P law hT room hL x e mE mB
  rw [Measure.map_apply (movie_meas T) mH,pinned,_root_.smul_apply,smul_eq_mul,
    Measure.restrict_apply (mH.preimage (movie_meas T)),←firstEq] at v
  rw [native_marked_first_mass C P law h hh.le x e mE,mul_assoc,←v,←mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (C.positive x)).ne' ENNReal.ofReal_ne_top,one_mul]

end
end U12B179
