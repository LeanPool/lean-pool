/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B216.NativeFlux

/-! The measured bounded native proxy chart applies directly to actual
stationary uncut color paths. Constant extension outside the deterministic
window does not change any observed complete packet within it. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory U12B206 U12B209 U12B213 U12B176 A62U12.Path
open A62U12.Ideal (Epochs epochLaw Rival rivalSkeleton)
open scoped Topology ENNReal
noncomputable section





open scoped Classical in
theorem window_jump_local (f g : Film) {a b : ℝ}
    (view : ∀ s ∈ Icc a b, f.val s = g.val s) {t : ℝ} (inside : t ∈ Ioc a b)
    (x e : Bool) : Jump f x e t↔Jump g x e t := by
  have all (u v : Film) (same : ∀ s∈Icc a b,u.val s=v.val s) : Jump u x e t→Jump v x e t := by
    rintro ⟨n,h,l,lt,pre⟩
    refine ⟨n,(same t ⟨inside.1.le,inside.2⟩).symm.trans h,
      max a l,max_lt inside.1 lt,?_⟩
    intro s hs st
    exact (same s ⟨(le_max_left a l).trans hs.le,st.le.trans inside.2⟩).symm.trans
      (pre s ((le_max_right a l).trans_lt hs) st)
  exact ⟨all _ _ view,all _ _ (fun s h=>(view s h).symm)⟩

open scoped Classical in
theorem nativeMarks_window_ext (f g : Film) (a b : ℤ) (l r : ℕ) (G : Set (Fin (l + r) → ℝ))
    (view : ∀ s ∈ Icc (a : ℝ) (b : ℝ), f.val s = g.val s) :
    nativeMarks a b l r G f=nativeMarks a b l r G g := by
  have ts : trueTicks f a b=trueTicks g a b := by
    ext t
    rw [true_ticks_mem,true_ticks_mem]
    refine and_congr_right (fun h=>?_ )
    exact exists_congr fun x=>exists_congr fun e=>window_jump_local f g view h x e
  have s : physicalSort f a b=physicalSort g a b := congrArg
    (fun u : Finset ℝ=>u.sort (·≤·)) ts
  have n : physicalN a b f=physicalN a b g := congrArg List.length s
  have at' (i : ℕ) : physicalAt a b i f=physicalAt a b i g :=
    congrArg (fun u : List ℝ=>u.getD i 0) s
  have after (i : ℕ) : physicalAfter a b i f=physicalAfter a b i g := by
    unfold physicalAfter
    rw [n,at' i]
    split_ifs with hi
    · have t := ((true_ticks_mem g a b _).mp (physical_sorted_mem hi)).1
      exact view _ ⟨t.1.le,t.2⟩
    · rfl
  unfold nativeMarks physicalCenters
  simp only [n,at',after]
  have d (i : ℕ) : physicalBlock a b l r i f=physicalBlock a b l r i g :=
    funext fun j=>at' _
  simp_rw [d]

open scoped Classical in
theorem cap_align_view (f : Film) {a b : ℤ} (ab : a ≤ b) (l r : ℕ) (G : Set (Fin (l + r) → ℝ)) :
    let T := (b:ℝ)-(a:ℝ)
    let T0 : 0≤T := sub_nonneg.mpr (by exact_mod_cast ab)
    nativeMarks a b l r G (timeShift (-(a:ℝ)) (clipRegular T T0 (timeShift (a:ℝ) f)))=
      nativeMarks a b l r G f := by
  dsimp only
  apply nativeMarks_window_ext
  intro t th
  have e : t+ -(a:ℝ)∈Icc (0:ℝ) ((b:ℝ)-(a:ℝ)) := ⟨by linarith [th.1],by linarith [th.2]⟩
  change f.val (capTime _ (t+ -(a:ℝ))+(a:ℝ))=f.val t
  rw [cap_inside_id e,neg_add_cancel_right]

section Native
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
theorem colorLaw_stationary (C : Rival X) (seed : X) (Q : Measure (RegularPath X))
    (law : hiddenLaw (rivalSkeleton C) (Q.map Subtype.val))
    (d : X → Bool) : lineStationary (Q.map (colorFilm d)) := by
  intro t
  have cm : timeShift t ∘ colorFilm d=colorFilm d ∘ timeShift t := by
    funext f
    apply Subtype.ext
    rfl
  refine ⟨timeShift_meas _,?_⟩
  rw [Measure.map_map (timeShift_meas _) (colorFilm_measurable _),cm,
    ←Measure.map_map (colorFilm_measurable _) (timeShift_meas _),
    (native_time_shift C Q law seed t).map_eq]

open scoped Classical in
theorem native_proxy_unclipped_box (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (Q : Measure (RegularPath X)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h) {a b : ℤ} (ab : a < b)
    (lq : hiddenLaw (rivalSkeleton (U12B105.retimedRival C h h0)) (Q.map Subtype.val))
    (seed : X) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let T := (b:ℝ)-(a:ℝ)
    let U := (P.map (rivalGridWord d h)).prod (epochLaw (T/h).toNNReal)
    (∫ p,fullTimed T (-(a:ℝ)) (1-(a:ℝ)) l r G p ∂U)=
      (∫ f,nativeMarks a b l r G f ∂Q.map (colorFilm d)) := by
  dsimp only
  let T := (b:ℝ)-(a:ℝ)
  have T0 : 0≤T := sub_nonneg.mpr (by exact_mod_cast ab.le)
  let V := Q.map (colorFilm d)
  let S := timeShift (a:ℝ) (S:=Bool)
  let W := timeShift (-(a:ℝ)) (S:=Bool)
  let K := clipRegular T T0
  have st := colorLaw_stationary _ seed Q lq d (a:ℝ)
  have H : (∫ f,nativeMarks a b l r G f ∂(V.map K).map W)=
      (∫ f,nativeMarks a b l r G f ∂V) := by
    have m := nativeMarks_measurable a b l r mG
    have kM := clipRegular_measurable T T0
    have wM := timeShift_meas (S:=Bool) (-(a:ℝ))
    have sM := timeShift_meas (S:=Bool) (a:ℝ)
    have e : V.map S=V := st.map_eq
    calc
      _=∫ f,nativeMarks a b l r G f ∂((V.map S).map K).map W := by rw [e]
      _=_ := by
        rw [Measure.map_map (show Measurable W from wM) (show Measurable K from kM),
          Measure.map_map (show Measurable (W ∘ K) from wM.comp kM) (show Measurable S from sM),
          integral_map ((wM.comp kM).comp sM).aemeasurable m.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall (fun f=>cap_align_view f ab.le l r G))
  exact (native_proxy_box_expectation C d P Q lp h0 ab lq l r mG).trans H

end Native
end
end U12B216
