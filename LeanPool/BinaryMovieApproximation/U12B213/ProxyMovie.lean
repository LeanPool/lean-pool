/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.PhysicalRead
public import LeanPool.BinaryMovieApproximation.U12B139.ObservedProxy

/-! Exact regular finite-window mark law for the original native
Poissonized rival, using CP28's measured finite playback, not an
assumed bilateral interarrival law. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136 U12B176 A62U12.Path
open A62U12.Ideal (Epochs epochLaw ticks ticks_end ticks_le fullPlay Rival rivalSkeleton)
open scoped Topology ENNReal
noncomputable section





/-- Clamp an observation time between zero and the horizon. -/
def capTime (T t : ℝ) := min T (max 0 t)

theorem cap_inside (T : ℝ) (T0 : 0 ≤ T) (t : ℝ) : capTime T t∈Icc 0 T :=
  ⟨le_min T0 (le_max_left ..),min_le_left ..⟩

theorem cap_inside_id {T t : ℝ} (h : t ∈ Icc 0 T) : capTime T t=t := by
  rw [capTime,max_eq_right h.1,min_eq_right h.2]

/-- Extend the film's restriction to the window constantly at either endpoint. -/
def clipRegular (T : ℝ) (T0 : 0 ≤ T) (f : Film) : Film :=
  ⟨fun t=>f.val (capTime T t),fun t=>by
    by_cases l : t<0
    · have c (s : ℝ) (h : s≤0) : capTime T s=0 := by
        simp [capTime,max_eq_left h,min_eq_right T0]
      exact ⟨⟨0,l,fun s _ hs=>by simp only [c s hs.le,c t l.le]⟩, t-1,by linarith,
        f.val 0,fun s _ hs=>by simp only [c s (hs.trans l).le]⟩
    · have t0 : 0≤t := le_of_not_gt l
      by_cases r : T<t
      · have c (s : ℝ) (h : T≤s) : capTime T s=T :=
          min_eq_left (h.trans (le_max_right _ _))
        exact ⟨⟨t+1,by linarith,fun s ts _=>by simp only [c s (r.le.trans ts),c t r.le]⟩,
          T,r,f.val T,fun s hs _=>by simp only [c s hs.le]⟩
      · have tt : t≤T := le_of_not_gt r
        obtain ⟨⟨b,tb,rb⟩,a,at',v,av⟩:=f.property t
        have rr : ∃ b, t<b ∧ ∀ s,t≤s→s<b→f.val (capTime T s)=f.val (capTime T t) := by
          refine ⟨b,tb,fun s ts sb=>?_⟩
          rw [cap_inside_id ⟨t0,tt⟩]
          apply rb
          · exact le_min tt (ts.trans (le_max_right _ _))
          · exact (min_le_right T _).trans_lt (by rwa [max_eq_right (t0.trans ts)])
        refine ⟨rr,?_⟩
        rcases t0.eq_or_lt with e|p
        · have et : t=0 := e.symm
          refine ⟨-1,by linarith,f.val 0,fun s _ st=>?_⟩
          have s0 : s≤0 := by linarith
          simp [capTime,max_eq_left s0,min_eq_right T0]
        · refine ⟨max a 0,max_lt at' p,v,fun s ls st=>?_⟩
          change f.val (capTime T s)=v
          rw [cap_inside_id ⟨(le_max_right a 0).trans ls.le,st.le.trans tt⟩]
          exact av s ((le_max_left a 0).trans_lt ls) st⟩

theorem clipRegular_measurable (T : ℝ) (T0 : 0 ≤ T) : Measurable (clipRegular T T0) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply (capTime T t)).comp measurable_subtypeVal

/-- Read the Boolean film only at times in the closed observation window. -/
def observeWindow (T : ℝ) (f : Film) : Icc (0:ℝ) T→Bool := fun t=>f.val t

theorem observeWindow_measurable (T : ℝ) : Measurable (observeWindow T) :=
  Measurable.of_eval fun t=>(measurable_pi_apply (t:ℝ)).comp measurable_subtypeVal

/-- Extend a Boolean observation on the closed window by clamping times to its endpoints. -/
def extendWindow (T : ℝ) (T0 : 0 ≤ T) (m : Icc (0 : ℝ) T → Bool) (t : ℝ) : Bool :=
  m ⟨capTime T t,cap_inside T T0 t⟩

theorem extendWindow_measurable (T : ℝ) (T0 : 0 ≤ T) : Measurable (extendWindow T T0) :=
  Measurable.of_eval fun t=>measurable_pi_apply (⟨capTime T t,cap_inside T T0 t⟩ : Icc (0:ℝ) T)

theorem playback_window_extends {T : ℝ} (T0 : 0 ≤ T) (p : GridWord × Epochs)
    (g : strictEpochs T p.2) :
    (playbackLine T p).val=extendWindow T T0 (observeWindow T (playbackLine T p)) := by
  funext t
  change p.1 (ticks T t p.2)=p.1 (ticks T (capTime T t) p.2)
  apply congrArg (fun n : ℕ=>p.1 n)
  by_cases lo : t<0
  · rw [show capTime T t=0 by simp [capTime,max_eq_left lo.le,min_eq_right T0],
      U12B139.ticks_start g]
    exact Nat.eq_zero_of_le_zero ((ticks_mono T p.2 lo.le).trans_eq (U12B139.ticks_start g))
  · by_cases hi : T<t
    · rw [show capTime T t=T from min_eq_left (hi.le.trans (le_max_right _ _)),ticks_end T0]
      exact (ticks_le _ _ _).antisymm ((ticks_end T0 p.2).symm ▸ ticks_mono T p.2 hi.le)
    · rw [cap_inside_id ⟨le_of_not_gt lo,le_of_not_gt hi⟩]

theorem measured_regular_window_eq (P : Measure GridWord)
    (Q : Measure Film) {T h : ℝ} (T0 : 0 < T) :
    let U := P.prod (epochLaw (T/h).toNNReal)
    (U.map (observeWindow T ∘ playbackLine T)=Q.map (observeWindow T)) →
    U.map (playbackLine T)=Q.map (clipRegular T T0.le) := by
  dsimp only
  let U := P.prod (epochLaw (T/h).toNNReal)
  let W := observeWindow T
  intro E
  apply regular_law_ext
  have left : (U.map (playbackLine T)).map Subtype.val=
      (U.map (W ∘ playbackLine T)).map (extendWindow T T0.le) := by
    rw [Measure.map_map measurable_subtypeVal (playbackLine_measurable T),
      Measure.map_map (extendWindow_measurable T _) ((observeWindow_measurable T).comp
        (playbackLine_measurable T))]
    apply Measure.map_congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=epochLaw (T/h).toNNReal)).ae
      (strict_epoch_ae T0 (T/h).toNNReal)] with p pp
    exact playback_window_extends T0.le p pp
  rw [left,E,Measure.map_map (extendWindow_measurable T _) (observeWindow_measurable T),
    Measure.map_map measurable_subtypeVal (clipRegular_measurable T _)]
  rfl

section Native
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Apply the Boolean observation map to the states of a regular path. -/
def colorFilm (d : X → Bool) (f : RegularPath X) : Film :=
  ⟨d ∘ f.val,fun t=>by
    obtain ⟨⟨b,tb,rb⟩,a,at',x,hx⟩:=f.property t
    exact ⟨⟨b,tb,fun s ts sb=>congrArg d (rb s ts sb)⟩,a,at',d x,fun s as' st=>congrArg d
      (hx s as' st)⟩⟩

omit [DecidableEq X] in
omit [Fintype X] in
theorem colorFilm_measurable [Finite X] (d : X → Bool) : Measurable (colorFilm d) := by
  classical
  let := Fintype.ofFinite X
  exact
    (Measurable.of_eval fun t=>(measurable_of_countable d).comp
        ((measurable_pi_apply t).comp measurable_subtypeVal)).subtype_mk

/-- Observe a path through the Boolean gate at integer multiples of the sampling step. -/
def rivalGridWord (d : X → Bool) (h : ℝ) (f : ℝ → X) : GridWord := fun j=>d (f ((j:ℝ)*h))

omit [DecidableEq X] in
omit [Fintype X] in
theorem rivalGridWord_measurable [Finite X] (d : X → Bool) (h : ℝ) : Measurable
    (rivalGridWord d h) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval fun j=>(measurable_of_countable d).comp (measurable_pi_apply ((j:ℝ)*h))

theorem native_proxy_regular_box (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h T : ℝ} (h0 : 0 < h) (T0 : 0 < T)
    (lq : hiddenLaw (rivalSkeleton (U12B105.retimedRival C h h0)) (Q.map Subtype.val)) :
    let U := (P.map (rivalGridWord d h)).prod (epochLaw (T/h).toNNReal)
    U.map (playbackLine T)=(Q.map (colorFilm d)).map (clipRegular T T0.le) := by
  dsimp only
  let G := P.map (rivalGridWord d h)
  let ν := epochLaw (T/h).toNNReal
  let W := Q.map Subtype.val
  let _ : IsProbabilityMeasure G := (Measure.isProbabilityMeasure_map_iff
    (rivalGridWord_measurable d h).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff
    measurable_subtypeVal.aemeasurable).mpr inferInstance
  apply measured_regular_window_eq G (Q.map (colorFilm d)) T0
  let pNat (x : GridWord) (j : ℕ) := x j
  have mN : Measurable pNat := Measurable.of_eval fun j=>measurable_pi_apply (j:ℤ)
  have eq : G.map pNat=P.map (U12B139.nativeTape d h) := by
    rw [Measure.map_map mN (rivalGridWord_measurable _ _)]
    rfl
  have prod := Measure.map_prod_map G ν mN (measurable_id (α:=Epochs))
  rw [Measure.map_id,eq] at prod
  have L : (G.prod ν).map (observeWindow T ∘ playbackLine T)=
      ((P.map (U12B139.nativeTape d h)).prod ν).map (fullPlay T) := by
    rw [prod,Measure.map_map (A62U12.Ideal.fullPlay_meas _) (mN.prodMap measurable_id)]
    rfl
  rw [L,U12B139.observed_native_playback C d P W lp h0 lq T0,
    Measure.map_map (observeWindow_measurable _) (colorFilm_measurable _),
    Measure.map_map (readWindow_meas _ _ _ ) measurable_subtypeVal]
  congr 1
  funext f t
  simp [readWindow,observeWindow,colorFilm]

/-- Exact marked count expectation of the original native finite
proxy on its measured bounded movie, with the physical-time cut. -/
theorem native_proxy_box_expectation (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h) {a b : ℤ} (ab : a < b)
    (lq : hiddenLaw (rivalSkeleton (U12B105.retimedRival C h h0)) (Q.map Subtype.val))
    (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let T := (b:ℝ)-(a:ℝ)
    let Qbox := clipRegular T (sub_nonneg.mpr (by exact_mod_cast ab.le))
    let U := (P.map (rivalGridWord d h)).prod (epochLaw (T/h).toNNReal)
    (∫ p,fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p ∂U)=
      (∫ f,nativeMarks a b l r G f ∂(((Q.map (colorFilm d)).map Qbox).map (timeShift
        (-(a:ℝ))))) := by
  dsimp only
  let T := (b:ℝ)-(a:ℝ)
  let W := P.map (rivalGridWord d h)
  let U := W.prod (epochLaw (T/h).toNNReal)
  have T0 : 0<T := sub_pos.mpr (by exact_mod_cast ab)
  let _ : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff
    (rivalGridWord_measurable d h).aemeasurable).mpr inferInstance
  rw [observed_timed_measure_identity W ab h0 l r mG]
  have E : U.map (playbackLine T)=(Q.map (colorFilm d)).map (clipRegular T T0.le) :=
    native_proxy_regular_box C d P Q lp h0 T0 lq
  have Pm : U.map (anchoredPlayback (a:ℝ) T) =
      ((Q.map (colorFilm d)).map (clipRegular T T0.le)).map (timeShift (-(a:ℝ))) := by
    change U.map (timeShift (-(a:ℝ)) ∘ playbackLine T)=_
    rw [←Measure.map_map (timeShift_meas _) (playbackLine_measurable _),E]
  rw [Pm]

end Native
end
end U12B213
