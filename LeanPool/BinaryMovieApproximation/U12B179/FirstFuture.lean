/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.RayReader

/-! Exact first-cell joint time and postjump future-ray mark of the
native microscopic path. Only the pinned splice law is used, not a
new strong Markov assumption on a stopping-time sigma-algebra. -/

@[expose] public section
namespace U12B179
open A62U12.Ideal A62U12.Path U12B172 U12B176 MeasureTheory Set
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Time of the first visible departure from the designated state in the finite movie. -/
def movieTick (T : ℝ) (x : X) (m : Icc 0 T → X) : ℝ :=
  firstTick T x (flagRay T x m)

open scoped Classical in
/-- Finite movies passing both a marked first-jump time test and a subsequent window-event test. -/
def futureTest (T h L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X)) :=
  (flagRay T x ⁻¹' caught T x e (E∩Ioo 0 h)) ∩
    ((fun m=>readFuture T L x (movieTick T x m,m)) ⁻¹' B)

open scoped Classical in
theorem futureTest_meas (T h L : ℝ) (x e : X) {E : Set ℝ} (mE : MeasurableSet E)
    {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) : MeasurableSet (futureTest T h L x e E B) :=
  ((caught_meas _ _ _ (mE.inter measurableSet_Ioo)).preimage (flagRay_meas T x)).inter
    (mB.preimage ((readFuture_meas T L x).comp
      (((firstTick_meas T x).comp (flagRay_meas T x)).prodMk measurable_id)))

open scoped Classical in
/-- Paths with the requested first jump and a qualifying post-jump window. -/
def firstFuture (h L : ℝ) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X)) : Set (RegularPath X) :=
  {f | ∃ t∈E, First f 0 h x e t ∧ afterRay L t f∈B}

open scoped Classical in
omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem flag_movie (T : ℝ) (x : X) (f : RegularPath X) :
    flagRay T x (movie T f)=emitted (atMicro x) T (seed x) f := rfl

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem movie_future_literal (f : RegularPath X) {T h L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (room : h + L < T) (x e : X) (E : Set ℝ) (B : Set (Icc 0 L → X)) :
    (f ∈ firstFuture h L x e E B) ↔ f ∈ movie T ⁻¹' futureTest T h L x e E B ∩ regPin 0 x := by
  constructor
  · rintro ⟨t, tE, ft, b⟩
    have tT : t < T := by linarith [ft.1.2]
    have g := first_restrict ft le_rfl ft.1.1 tT
    obtain ⟨tk, ⟨⟨lt', _, germ⟩, pin⟩⟩ := first_hits_movie f g
    refine ⟨⟨?_, ?_⟩, pin⟩
    · rw [mem_preimage, flag_movie]
      exact ⟨lt', tk.symm ▸ ⟨tE, ft.1⟩, germ⟩
    · change readFuture T L x (movieTick T x (movie T f), movie T f) ∈ B
      rw [movieTick, flag_movie, tk,
        readFuture_movie T L x f ft.1.1.le (by linarith [ft.1.2])]
      exact b
  · rintro ⟨⟨c, b⟩, pin⟩
    have c' : f ∈ firstMarked T x e (E ∩ Ioo 0 h) := by
      rw [mem_preimage, flag_movie] at c
      exact ⟨c, pin⟩
    obtain ⟨t, ⟨tE, th⟩, g⟩ := (firstMarked_literal f hT x e _).mp c'
    refine ⟨t, tE, first_restrict g le_rfl g.1.1 th.2, ?_⟩
    change readFuture T L x (movieTick T x (movie T f), movie T f) ∈ B at b
    rw [movieTick, flag_movie, (first_hits_movie f g).1,
      readFuture_movie T L x f g.1.1.le (by linarith [th.2])] at b
    exact b

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem firstFuture_meas [Finite X] (h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L) (x e : X)
    {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)} (mB : MeasurableSet B) :
    MeasurableSet (firstFuture h L x e E B) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let T := h+L+1
  have hT : 0<T := by dsimp [T];linarith
  have room : h+L<T := by dsimp [T];linarith
  rw [show firstFuture h L x e E B=movie T ⁻¹' futureTest T h L x e E B∩regPin 0 x
    from Set.ext (fun f=>movie_future_literal f hT hL room x e E B)]
  exact ((futureTest_meas T h L x e mE mB).preimage ((ray_meas _).comp (observeReg_meas _))).inter
    (regPin_meas _ _)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem futureTest_splice {T h L s : ℝ} (ss : s ∈ Ioo 0 T) (room : h + L < T) {x j e : X}
    (ne : j ≠ x) (f : RegularPath X) (pin : f.val s = j) (E : Set ℝ) (B : Set (Icc 0 L → X)) :
    spliceMovie T x s f ∈ futureTest T h L x e E B ↔
      (s ∈ E ∩ Ioo 0 h ∧ j = e) ∧ afterRay L s f ∈ B := by
  have dj : atMicro x j = false := by simp [atMicro, ne]
  have cc := caught_splice (atMicro x) T s ss x j e dj f pin (E ∩ Ioo 0 h)
  have st :=
    (caught_splice (atMicro x) T s ss x j j dj f pin { s }).mpr ⟨mem_singleton _, rfl⟩
  have tk : movieTick T x (spliceMovie T x s f) = s := by
    unfold movieTick
    rw [flag_splice]
    exact mem_singleton_iff.mp st.2.1
  change (flagRay T x (spliceMovie T x s f) ∈ caught T x e (E ∩ Ioo 0 h) ∧ _) ↔ _
  rw [flag_splice, cc]
  apply and_congr_right
  intro q
  change readFuture T L x (movieTick T x (spliceMovie T x s f), spliceMovie T x s f) ∈ B ↔ _
  rw [tk, readFuture_splice T L x f ss.1.le (by linarith [q.1.2.2])]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

open scoped Classical in
/-- Probability of a finite future movie event under the state-pinned path law. -/
def futureMass (L : ℝ) (e : X) (B : Set (Icc 0 L → X)) :=
  pinned C P 0 e (movie L ⁻¹' B)

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem pinned_time_shift (s : ℝ) (e : X) :
    (pinned C P s e).map (timeShift s)=pinned C P 0 e := by
  ext A mA
  have v := native_time_shift C P law e s
  rw [Measure.map_apply (timeShift_meas s) mA,pinned,pinned,
    _root_.smul_apply,_root_.smul_apply,Measure.restrict_apply (mA.preimage (timeShift_meas s)),
    Measure.restrict_apply mA]
  congr 1
  rw [show regPin s e=timeShift s ⁻¹' regPin 0 e by ext f;simp [regPin,timeShift,translatePath],
    ←preimage_inter]
  exact v.measure_preimage (mA.inter (regPin_meas _ _)).nullMeasurableSet

open scoped Classical in
omit [DecidableEq X] [IsProbabilityMeasure P] [MeasurableSingletonClass X] in
theorem pinned_agree (s : ℝ) (e : X) {A B : Set (RegularPath X)} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (eq : ∀ f, f.val s = e → (f ∈ A ↔ f ∈ B)) :
    pinned C P s e A = pinned C P s e B := by
  rw [pinned, _root_.smul_apply, _root_.smul_apply, Measure.restrict_apply mA,
    Measure.restrict_apply mB]
  have v : A ∩ regPin s e = B ∩ regPin s e := by
    ext f
    exact ⟨fun ⟨ha, hp⟩ => ⟨(eq f hp).mp ha, hp⟩, fun ⟨hb, hp⟩ => ⟨(eq f hp).mpr hb, hp⟩⟩
  rw [v]

open scoped Classical in
include law in
omit [IsProbabilityMeasure P] in
theorem pinned_future_test {T h L s : ℝ} (ss : s ∈ Ioo 0 T) (room : h + L < T) {x j e : X}
    (ne : j ≠ x) {E : Set ℝ} (mE : MeasurableSet E) {B : Set (Icc 0 L → X)}
    (mB : MeasurableSet B) :
    pinned C P s j ((fun f => spliceMovie T x s f) ⁻¹' futureTest T h L x e E B) =
      if s ∈ E ∩ Ioo 0 h ∧ j = e then futureMass C P L e B else 0 := by
  have mS : MeasurableSet ((fun f => spliceMovie T x s f) ⁻¹' futureTest T h L x e E B) :=
    (futureTest_meas T h L x e mE mB).preimage
      ((ray_meas _).comp
        ((spliceRead_meas id x).comp (measurable_const.prodMk measurable_id)))
  by_cases hit : s ∈ E ∩ Ioo 0 h ∧ j = e
  · rw [ite_eq_left hit]
    have jE := hit.2
    subst j
    let A := movie L ⁻¹' B
    have mA : MeasurableSet A := mB.preimage ((ray_meas _).comp (observeReg_meas _))
    rw [pinned_agree C P s e mS (mA.preimage (timeShift_meas s))
        (fun f pin => by
          exact (futureTest_splice ss room ne f pin E B).trans (and_iff_right hit)),
      ← Measure.map_apply (timeShift_meas s) mA, pinned_time_shift C P law]
    rfl
  · rw [ite_eq_right hit,
      pinned_agree C P s j mS MeasurableSet.empty
        (fun f pin => by
          simp only [mem_preimage, mem_empty_iff_false]
          exact
            (futureTest_splice ss room ne f pin E B).trans
              (iff_false_intro (fun z => hit z.1)))]
    exact measure_empty

end
end U12B179
