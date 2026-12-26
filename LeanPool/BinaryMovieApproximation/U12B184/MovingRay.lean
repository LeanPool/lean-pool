/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.OuterFuture

/-! A measurable moving native future on the complete nonnegative
time ray, exact on regular rays. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Extend a ray to the real line by assigning the supplied state at negative times. -/
def extendHalf (x : X) (m : PositiveRay X) (t : ℝ) : X :=
  if h : t∈Ici 0 then m ⟨t,h⟩ else x

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem extendHalf_meas (x : X) : Measurable (extendHalf x) := by
  apply Measurable.of_eval
  intro t
  unfold extendHalf
  split <;> first | exact measurable_pi_apply _ | exact measurable_const

open scoped Classical in
/-- Read the right-germ state at the specified time, using the supplied state when no germ is
found. -/
def readHalf (x : X) (p : ℝ × PositiveRay X) : X :=
  if h : ∃ e,rightGerm (extendHalf x p.2) p.1 e then Classical.choose h else x

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem readHalf_correct {x e : X} {p : ℝ × PositiveRay X}
    (h : rightGerm (extendHalf x p.2) p.1 e) : readHalf x p=e := by
  unfold readHalf
  split
  · exact right_unique (Classical.choose_spec ‹∃ _,_›) h
  · exact (‹¬∃ _,_› ⟨e,h⟩).elim

open scoped Classical in
omit [DecidableEq X] in
theorem readHalf_meas (x : X) : Measurable (readHalf x) := by
  apply measurable_to_countable'
  intro e
  let G (a : X) := {p : ℝ × PositiveRay X | rightGerm (extendHalf x p.2) p.1 a}
  have mG (a : X) : MeasurableSet (G a) :=
    germ_at_meas ((extendHalf_meas x).comp measurable_snd) measurable_fst a
  have eq : readHalf x ⁻¹' { e } = G e ∪ (⋃ a, G a)ᶜ ∩ {p | x = e} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_iUnion, mem_ofPred_eq, G]
    by_cases h : ∃ a, rightGerm (extendHalf x p.2) p.1 a
    · obtain ⟨a, ha⟩ := h
      rw [show readHalf x p = a from readHalf_correct ha]
      constructor
      · intro q; exact Or.inl (q ▸ ha)
      · rintro (q | ⟨n, _⟩)
        · exact right_unique ha q
        · exact (n ⟨a, ha⟩).elim
    · simp [readHalf, h, show ¬rightGerm (extendHalf x p.2) p.1 e from fun he => h ⟨e, he⟩]
  exact eq ▸ (mG e).union ((MeasurableSet.iUnion mG).compl.inter (MeasurableSet.const _))

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem readHalf_native (x : X) (f : RegularPath X) {t : ℝ} (t0 : 0 ≤ t) :
    readHalf x (t,wholeMovie f)=f.val t := by
  apply readHalf_correct
  obtain ⟨b,tb,stay⟩:=(f.property t).1
  obtain ⟨r,tr,rb⟩:=exists_rat_btwn tb
  refine ⟨r,tr,fun q tq qr=>?_⟩
  have qb := (show (q:ℝ)<(r:ℝ) by exact_mod_cast qr).trans rb
  have q0 : (q:ℝ)∈Ici 0 := t0.trans tq.le
  simpa [extendHalf,wholeMovie,ray,observeReg,q0] using stay q tq.le qb

open scoped Classical in
/-- Reroot a ray at a real offset by reading its right-germ state at each subsequent time. -/
def moveRay (x : X) (p : ℝ × PositiveRay X) : PositiveRay X :=
  fun u=>readHalf x (p.1+u.val,p.2)

open scoped Classical in
omit [DecidableEq X] in
theorem moveRay_meas (x : X) : Measurable (moveRay x) :=
  Measurable.of_eval (fun u=>(readHalf_meas x).comp
    ((measurable_fst.add_const u.val).prodMk measurable_snd))

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem moveRay_native (x : X) (f : RegularPath X) {t : ℝ} (t0 : 0 ≤ t) :
    moveRay x (t,wholeMovie f)=wholeAfter t f := by
  funext u
  change readHalf x (t+u.val,wholeMovie f)=f.val (u.val+t)
  rw [readHalf_native x f (add_nonneg t0 u.property),add_comm]

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem crop_meas (T : ℝ) : Measurable (crop (X:=X) T) :=
  Measurable.of_eval (fun u=>measurable_pi_apply (X:=fun _ : Ici (0:ℝ)=>X) ⟨u.val,u.property.1⟩)

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem crop_native (T : ℝ) (f : RegularPath X) :
    crop T (wholeMovie f)=movie T f := rfl

open scoped Classical in
/-- Evaluate a positive ray at time zero. -/
def stateZero (m : PositiveRay X) : X := m ⟨0,by simp⟩

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem stateZero_meas : Measurable (stateZero (X:=X)) :=
  measurable_pi_apply (X:=fun _ : Ici (0:ℝ)=>X) ⟨0,by simp⟩

end
end U12B184
