/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.Recurrence

/-! The true neighboring entrance in either direction is attained
from local finiteness and is measurable by the rational detectors. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- An entrance in the chosen direction with no strictly intervening entrance. -/
def nearest (d : X → Bool) (fw : Bool) (f : RegularPath X) (t s : ℝ) :=
  ingress d f s ∧ moves fw t s ∧ ∀ u, ingress d f u → moves fw t u → ¬moves fw u s

open scoped Classical in
omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nearest_unique {d : X → Bool} {fw : Bool} {f : RegularPath X} {t s u : ℝ}
    (p : nearest d fw f t s) (q : nearest d fw f t u) : s=u := by
  by_contra ne
  obtain lt|gt:=lt_or_gt_of_ne ne
  · cases fw
    · exact p.2.2 u q.1 q.2.1 lt
    · exact q.2.2 s p.1 p.2.1 lt
  · cases fw
    · exact q.2.2 s p.1 p.2.1 gt
    · exact p.2.2 u q.1 q.2.1 gt

open scoped Classical in
omit [DecidableEq X] [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nearest_exists [Finite X] (d : X → Bool) (fw : Bool) (f : RegularPath X) (t : ℝ)
    (h : ahead d fw f t) : ∃ s,nearest d fw f t s := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨b,p,side⟩:=h
  cases fw
  · let A : Set ℝ := {s | s∈Ico b t ∧ ingress d f s}
    have fin : A.Finite := (ingress_finite d f b t).subset (fun _ h=>⟨Ico_subset_Icc_self h.1,h.2⟩)
    obtain ⟨s,sa,max⟩:=fin.exists_maximal ⟨b,⟨le_rfl,side⟩,p⟩
    refine ⟨s,sa.2,sa.1.2,?_⟩
    intro u h ut su
    have a : u∈A := ⟨⟨sa.1.1.trans su.le,ut⟩,h⟩
    exact su.not_ge (max a su.le)
  · let A : Set ℝ := {s | s∈Ioc t b ∧ ingress d f s}
    have fin : A.Finite := (ingress_finite d f t b).subset (fun _ h=>⟨Ioc_subset_Icc_self h.1,h.2⟩)
    obtain ⟨s,sa,min⟩:=fin.exists_minimal ⟨b,⟨side,le_rfl⟩,p⟩
    refine ⟨s,sa.2,sa.1.1,?_⟩
    intro u h tu us
    have a : u∈A := ⟨⟨tu,us.le.trans sa.1.2⟩,h⟩
    exact us.not_ge (min a us.le)

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nearest_shift [Finite X] (d : X → Bool) (fw : Bool) (f : RegularPath X) (a t s : ℝ) :
    nearest d fw (timeShift a f) t s↔nearest d fw f (a+t) (a+s) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  constructor
  · rintro ⟨in',side,not'⟩
    refine ⟨(ingress_shift d f a s).mp in',(moves_shift fw a t s).mpr side,?_⟩
    intro u v w z
    have eq : a+(u-a)=u := by ring
    exact not' (u-a) ((ingress_shift d f a _).mpr (eq.symm ▸ v))
      ((moves_shift fw a t _).mp (eq.symm ▸ w))
      ((moves_shift fw a _ s).mp (eq.symm ▸ z))
  · rintro ⟨in',side,not'⟩
    exact ⟨(ingress_shift d f a s).mpr in',(moves_shift fw a t s).mp side,
      fun u v w z=>not' (a+u) ((ingress_shift d f a u).mp v)
        ((moves_shift fw a t u).mpr w) ((moves_shift fw a u s).mpr z)⟩

open scoped Classical in
/-- Choose the nearest entrance in the requested direction, or stay put if none exists. -/
def hop (d : X → Bool) (fw : Bool) (p : ℝ × RegularPath X) : ℝ :=
  if h : ahead d fw p.2 p.1 then (nearest_exists d fw p.2 p.1 h).choose else p.1

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem hop_nearest (d : X → Bool) (fw : Bool) (f : RegularPath X) (t : ℝ) (h : ahead d fw f t) :
    nearest d fw f t (hop d fw (t,f)) := by
  unfold hop
  rw [dite_eq_left h]
  exact (nearest_exists d fw f t h).choose_spec

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem hop_eq (d : X → Bool) (fw : Bool) (f : RegularPath X) {t s : ℝ}
    (h : nearest d fw f t s) : hop d fw (t,f)=s := by
  classical
  exact
    nearest_unique (hop_nearest d fw f t ⟨s,h.1,h.2.1⟩) h

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem hop_shift (d : X → Bool) (fw : Bool) (f : RegularPath X) (a t : ℝ) :
    hop d fw (a+t,f)=a+hop d fw (t,timeShift a f) := by
  classical
  by_cases h : ahead d fw (timeShift a f) t
  · exact hop_eq d fw f ((nearest_shift d fw f a _ _).mp (hop_nearest d fw _ _ h))
  · have h' := mt (ahead_shift d fw f a t).mpr h
    unfold hop
    rw [dite_eq_right h,dite_eq_right h']

open scoped Classical in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem hop_test (d : X → Bool) (fw : Bool) (r : ℝ) :
    {p : ℝ×RegularPath X | moves fw (hop d fw p) r} =
      {p | ∃ s,ingress d p.2 s ∧ moves fw p.1 s ∧ moves fw s r} ∪
      ({p | ahead d fw p.2 p.1}ᶜ ∩ {p | moves fw p.1 r}) := by
  classical
  ext p
  rcases p with ⟨t,f⟩
  change moves fw (hop d fw (t,f)) r↔
    (∃ s,ingress d f s ∧ moves fw t s ∧ moves fw s r) ∨ (¬ahead d fw f t)∧moves fw t r
  by_cases h : ahead d fw f t
  · have g := hop_nearest d fw f t h
    refine ⟨fun q=>Or.inl ⟨_,g.1,g.2.1,q⟩,?_⟩
    rintro (⟨s,e,b,c⟩|⟨not',_⟩)
    · have v := g.2.2 s e b
      cases fw
      · exact c.trans_le (le_of_not_gt v)
      · exact (le_of_not_gt v).trans_lt c
    · exact (not' h).elim
  · unfold hop
    rw [dite_eq_right h]
    exact ⟨fun q=>Or.inr ⟨h,q⟩,fun z=>z.elim (fun ⟨s,e,w,_⟩=>(h ⟨s,e,w⟩).elim) And.right⟩

open scoped Classical in
omit [DecidableEq X] in
theorem hop_test_meas (d : X → Bool) (fw : Bool) (r : ℝ) :
    MeasurableSet {p : ℝ×RegularPath X | moves fw (hop d fw p) r} := by
  classical
  rw [hop_test]
  have h : MeasurableSet {z : ℝ×(ℝ×RegularPath X) | moves fw z.2.1 z.1 ∧ moves fw z.1 r} := by
    cases fw
    · exact (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt measurable_const measurable_fst)
    · exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
  have g : MeasurableSet {p : ℝ×RegularPath X | moves fw p.1 r} := by
    cases fw
    · exact measurableSet_lt measurable_const measurable_fst
    · exact measurableSet_lt measurable_fst measurable_const
  exact (ingress_exists_meas d measurable_snd h).union ((ahead_joint_meas d fw).compl.inter g)

open scoped Classical in
omit [DecidableEq X] in
theorem hop_meas (d : X → Bool) (fw : Bool) : Measurable (hop d fw) := by
  classical
  cases fw
  · exact measurable_of_Ioi (fun r=>hop_test_meas d false r)
  · exact measurable_of_Iio (fun r=>hop_test_meas d true r)

end
end U12B182
