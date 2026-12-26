/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.MovingRay

/-! The literal first microscopic jump on the unbounded native ray:
finite horizons exhaust a countable guard but do not approximate its
time or its future. -/

@[expose] public section
namespace U12B184
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 MeasureTheory Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Positive observation horizon used in the search for the first visible jump. -/
def horizon (n : ℕ) : ℝ := (n:ℝ)+1

open scoped Classical in
theorem horizon_pos (n : ℕ) : 0<horizon n := by unfold horizon; positivity

open scoped Classical in
/-- A crop of the ray to this horizon detects a first jump from the specified initial state. -/
def seen (x : X) (n : ℕ) (m : PositiveRay X) : Prop :=
  ∃ e, flagRay (horizon n) x (crop (horizon n) m)∈caught (horizon n) x e univ

open scoped Classical in
omit [Fintype X] in
theorem seen_meas [Finite X] (x : X) (n : ℕ) : MeasurableSet {m | seen x n m} := by
  let : Fintype X := Fintype.ofFinite X
  unfold seen
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (fun e=> (caught_meas _ _ e MeasurableSet.univ).preimage
    ((flagRay_meas _ x).comp (crop_meas _)))

open scoped Classical in
/-- Some finite positive observation horizon detects a jump from the initial state. -/
def hasJump (x : X) (m : PositiveRay X) : Prop := ∃ n,seen x n m

open scoped Classical in
omit [Fintype X] in
theorem hasJump_meas [Finite X] (x : X) : MeasurableSet {m | hasJump x m} := by
  let : Fintype X := Fintype.ofFinite X
  unfold hasJump
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (seen_meas x)

open scoped Classical in
/-- Least observation index detecting a jump, with zero as the fallback if none is seen. -/
def headIndex (x : X) (m : PositiveRay X) : ℕ :=
  if h : hasJump x m then Nat.find h else 0

open scoped Classical in
omit [Fintype X] in
theorem headIndex_meas [Finite X] (x : X) : Measurable (headIndex x) := by
  let : Fintype X := Fintype.ofFinite X
  apply measurable_to_countable'
  intro n
  have eq :
    headIndex x ⁻¹' { n } =
      ({m | seen x n m} ∩ (⋂ j : ℕ, {m | j < n → ¬seen x j m})) ∪
        ({m | hasJump x m}ᶜ ∩ {_m | (0 : ℕ) = n}) := by
    ext m
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_iInter, mem_ofPred_eq]
    by_cases h : hasJump x m
    · rw [headIndex, dite_eq_left h]
      have existsSeen : ∃ j : ℕ, seen x j m := h
      have firstSeen : Nat.find existsSeen = n ↔ seen x n m ∧ ∀ j < n, ¬seen x j m :=
        Nat.find_eq_iff existsSeen
      exact firstSeen.trans (by simp [h])
    · rw [headIndex, dite_eq_right h]
      have n' : ¬seen x n m := fun q => h ⟨n, q⟩
      simp [n', h]
  rw [eq]
  exact
    ((seen_meas x n).inter
          (MeasurableSet.iInter
            (fun j => by
              by_cases h : j < n
              · simpa only [h, true_implies, ← Set.compl_ofPred] using (seen_meas x j).compl
              · simp [h]))).union
      ((hasJump_meas x).compl.inter (MeasurableSet.const _))

open scoped Classical in
/-- Read the movie clock at the positive horizon selected by the index. -/
def capTick (x : X) (q : ℕ × PositiveRay X) : ℝ :=
  movieTick (horizon q.1) x (crop (horizon q.1) q.2)

open scoped Classical in
omit [Fintype X] in
theorem capTick_meas [Finite X] (x : X) : Measurable (capTick x) := by
  let : Fintype X := Fintype.ofFinite X
  apply measurable_from_prod_countable_right
  intro n
  exact ((firstTick_meas (horizon n) x).comp (flagRay_meas (horizon n) x)).comp (crop_meas
    (horizon n))

open scoped Classical in
/-- First detected waiting time, or zero if every finite crop misses a jump. -/
def waitGap (x : X) (m : PositiveRay X) : ℝ :=
  if hasJump x m then capTick x (headIndex x m,m) else 0


open scoped Classical in
omit [Fintype X] in
theorem waitGap_meas [Finite X] (x : X) : Measurable (waitGap x) := by
  let : Fintype X := Fintype.ofFinite X
  have z : Measurable (fun m : PositiveRay X=>capTick x (headIndex x m,m)) :=
    (capTick_meas x).comp ((headIndex_meas x).prodMk measurable_id)
  unfold waitGap
  exact Measurable.ite (hasJump_meas x) z measurable_const

open scoped Classical in
/-- Extract the waiting time, state read at that time, and movie rerooted there. -/
def firstRec (x : X) (m : PositiveRay X) : ℝ × (X × PositiveRay X) :=
  (waitGap x m,(readHalf x (waitGap x m,m),moveRay x (waitGap x m,m)))

open scoped Classical in
theorem firstRec_meas (x : X) : Measurable (firstRec x) :=
  (waitGap_meas x).prodMk
    (((readHalf_meas x).comp ((waitGap_meas x).prodMk measurable_id)).prodMk
      ((moveRay_meas x).comp ((waitGap_meas x).prodMk measurable_id)))

open scoped Classical in
omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem seen_native [Finite X] (x : X) (n : ℕ) (f : RegularPath X) (pin : f.val 0 = x) :
    seen x n (wholeMovie f) ↔ ∃ t e,First f 0 (horizon n) x e t := by
  let : Fintype X := Fintype.ofFinite X
  unfold seen
  rw [crop_native,flag_movie]
  constructor
  · rintro ⟨e,h⟩
    have a : f∈firstDirected (horizon n) x e := ⟨h,pin⟩
    obtain ⟨t,g⟩:=(movie_first_literal f _ (horizon_pos n) x e).mp a
    exact ⟨t,e,g⟩
  · rintro ⟨t,e,g⟩
    exact ⟨e,(first_hits_movie f g).2.1⟩

open scoped Classical in
omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem gap_native [Finite X] (x : X) (f : RegularPath X) {T t : ℝ} {e : X}
    (g : First f 0 T x e t) : waitGap x (wholeMovie f)=t := by
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨n,nt⟩:=exists_nat_gt t
  have th : t<horizon n := by unfold horizon;linarith
  have has : hasJump x (wholeMovie f) :=
    ⟨n,(seen_native x n f g.2.1).mpr ⟨t,e,first_restrict g le_rfl g.1.1 th⟩⟩
  have seen' : seen x (headIndex x (wholeMovie f)) (wholeMovie f) := by
    rw [headIndex,dite_eq_left has]
    exact Nat.find_spec has
  obtain ⟨s,j,hs⟩:=(seen_native x _ f g.2.1).mp seen'
  have teq : t=s := by
    rcases lt_trichotomy t s with lt|eq|gt
    · exact (g.2.2.1 ((hs.2.2.2.2 t g.1.1 lt).symm.trans g.2.2.2.1)).elim
    · exact eq
    · exact (hs.2.2.1 ((g.2.2.2.2 s hs.1.1 gt).symm.trans hs.2.2.2.1)).elim
  unfold waitGap
  rw [ite_eq_left has,capTick,crop_native,movieTick,flag_movie,(first_hits_movie f hs).1,teq]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem firstRec_native (x : X) (f : RegularPath X) {T t : ℝ} {e : X} (g : First f 0 T x e t) :
    firstRec x (wholeMovie f)=(t,(e,wholeAfter t f)) := by
  unfold firstRec
  rw [gap_native x f g,readHalf_native x f g.1.1.le,moveRay_native x f g.1.1.le,g.2.2.2.1]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem firstRec_literal_window (x e : X) (f : RegularPath X) (pin : f.val 0 = x)
    (h : ℝ) (E : Set ℝ) (B : Set (PositiveRay X)) :
    firstRec x (wholeMovie f)∈(E∩Ioo 0 h) ×ˢ ({e} ×ˢ B) ↔
      ∃ t∈E,First f 0 h x e t ∧ wholeAfter t f∈B := by
  constructor
  · intro in'
    have pos : 0<waitGap x (wholeMovie f) := in'.1.2.1
    have has : hasJump x (wholeMovie f) := by
      by_contra not'
      rw [waitGap,ite_eq_right not'] at pos
      exact (lt_irrefl _ pos)
    obtain ⟨s,j,hs⟩:=(seen_native x (Nat.find has) f pin).mp (Nat.find_spec has)
    rw [firstRec_native x f hs] at in'
    have je := mem_singleton_iff.mp in'.2.1
    change j=e at je
    subst j
    exact ⟨s,in'.1.1,first_restrict hs le_rfl hs.1.1 in'.1.2.2,in'.2.2⟩
  · rintro ⟨t,te,g,j⟩
    rw [firstRec_native x f g]
    exact ⟨⟨te,g.1⟩,mem_singleton e,j⟩

end
end U12B184
