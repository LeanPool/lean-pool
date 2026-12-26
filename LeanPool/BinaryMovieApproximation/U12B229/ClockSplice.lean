/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B229.WeightedMetric
public import Mathlib.Topology.Order.MonotoneContinuity

/-! Real order-isomorphism splices. On the middle interval there
is no approximation of the original clock. -/

@[expose] public section
namespace U12B229
open Set U12B206
open scoped Topology
noncomputable section



open scoped Classical in
/-- Clamp a real point to the closed interval, returning a point of its subtype. -/
def clampPoint {u v : ℝ} (uv : u ≤ v) (x : ℝ) : Icc u v :=
  ⟨max u (min x v),le_max_left ..,max_le uv (min_le_right ..)⟩

open scoped Classical in
theorem clampPoint_inside {u v x : ℝ} (uv : u ≤ v) (h : x ∈ Icc u v) :
    clampPoint uv x=⟨x,h⟩ := by
  apply Subtype.ext
  simp [clampPoint,min_eq_left h.2,max_eq_right h.1]

open scoped Classical in
theorem clampPoint_left {u v x : ℝ} (uv : u ≤ v) (h : x ≤ u) :
    clampPoint uv x=⟨u,left_mem_Icc.mpr uv⟩ := by
  apply Subtype.ext
  simp [clampPoint,min_eq_left (h.trans uv),max_eq_left h]

open scoped Classical in
theorem clampPoint_right {u v x : ℝ} (uv : u ≤ v) (h : v ≤ x) :
    clampPoint uv x=⟨v,right_mem_Icc.mpr uv⟩ := by
  apply Subtype.ext
  simp [clampPoint,min_eq_right h,max_eq_right uv]

open scoped Classical in
/-- Extend an interval function by linear tails with the specified left and right slopes. -/
def splice {u v : ℝ} (uv : u ≤ v) (F : Icc u v → ℝ) (L R x : ℝ) : ℝ :=
  F (clampPoint uv x) + L*(min x u-u) + R*(max x v-v)

open scoped Classical in
theorem splice_left {u v : ℝ} (uv : u ≤ v) (F : Icc u v → ℝ) (L R : ℝ) {x : ℝ} (h : x ≤ u) :
    splice uv F L R x = F ⟨u,left_mem_Icc.mpr uv⟩ + L*(x-u) := by
  simp [splice,clampPoint_left uv h,min_eq_left h,max_eq_right (h.trans uv)]

open scoped Classical in
theorem splice_right {u v : ℝ} (uv : u ≤ v) (F : Icc u v → ℝ) (L R : ℝ) {x : ℝ} (h : v ≤ x) :
    splice uv F L R x = F ⟨v,right_mem_Icc.mpr uv⟩ + R*(x-v) := by
  simp [splice,clampPoint_right uv h,min_eq_right (uv.trans h),max_eq_left h]

open scoped Classical in
theorem splice_inside {u v : ℝ} (uv : u ≤ v) (F : Icc u v → ℝ) (L R : ℝ) {x : ℝ}
    (h : x ∈ Icc u v) : splice uv F L R x=F ⟨x,h⟩ := by
  simp [splice,clampPoint_inside uv h,min_eq_right h.1,max_eq_right h.2]

open scoped Classical in
theorem splice_continuous {u v : ℝ} (uv : u ≤ v) {F : Icc u v → ℝ} (h : Continuous F) (L R : ℝ) :
    Continuous (splice uv F L R) := by
  have cp : Continuous (clampPoint uv) := (continuous_const.max
    (continuous_id.min continuous_const)).subtype_mk _
  exact ((h.comp cp).add (continuous_const.mul
    ((continuous_id.min continuous_const).sub continuous_const))).add
    (continuous_const.mul ((continuous_id.max continuous_const).sub continuous_const))

open scoped Classical in
theorem splice_strict {u v : ℝ} (uv : u ≤ v) {F : Icc u v → ℝ} (h : StrictMono F) {L R : ℝ}
    (Lp : 0 < L) (Rp : 0 < R) : StrictMono (splice uv F L R) := by
  intro x y xy
  have c : F (clampPoint uv x)≤F (clampPoint uv y) := h.monotone
    (show max u (min x v)≤max u (min y v) from max_le_max_left _ (min_le_min_right _ xy.le))
  have l : L*(min x u-u)≤L*(min y u-u) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_min_right _ xy.le) _) Lp.le
  have r : R*(max x v-v)≤R*(max y v-v) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (max_le_max_right _ xy.le) _) Rp.le
  unfold splice
  by_cases xu : x<u
  · have d : min x u<min y u := by rw [min_eq_left xu.le];exact lt_min xy xu
    have p := mul_lt_mul_of_pos_left (sub_lt_sub_right d u) Lp
    linarith
  · by_cases vy : v<y
    · have d : max x v<max y v := by rw [max_eq_left vy.le];exact max_lt xy vy
      have p := mul_lt_mul_of_pos_left (sub_lt_sub_right d v) Rp
      linarith
    · have h₁ : x∈Icc u v := ⟨le_of_not_gt xu,xy.le.trans (le_of_not_gt vy)⟩
      have h₂ : y∈Icc u v := ⟨h₁.1.trans xy.le,le_of_not_gt vy⟩
      have p : F (clampPoint uv x)<F (clampPoint uv y) := by
        rw [clampPoint_inside uv h₁,clampPoint_inside uv h₂]
        exact h xy
      linarith

open scoped Classical in
theorem restrictClock {q : ℝ → ℝ} (qm : StrictMono q) (qc : Continuous q) {a b : ℝ}
    (ab : a ≤ b) (a0 : q a = a) (b0 : q b = b) :
    ∃ c : Icc a b ≃o Icc a b, ∀ t : Icc a b,(c t:ℝ)=q t := by
  let F (t : Icc a b) : Icc a b :=
    ⟨q t,(a0.ge.trans (qm.monotone t.property.1)),(qm.monotone t.property.2).trans b0.le⟩
  have m : StrictMono F := fun _ _ h=>qm h
  have s : Function.Surjective F := by
    intro y
    have h : y.val∈Icc (q a) (q b) := by simpa only [a0,b0] using y.property
    obtain ⟨t,ht,e⟩:=intermediate_value_Icc ab qc.continuousOn h
    exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  exact ⟨StrictMono.orderIsoOfSurjective F m s,fun _=>rfl⟩

open scoped Classical in
theorem extendClock {a b : ℝ} (ab : a ≤ b) (c : Icc a b ≃o Icc a b) :
    ∃ C : ℝ ≃o ℝ, (∀ (t : Icc a b), C t=c t) ∧ (∀ t ∉ Icc a b, C t=t) := by
  let F (t : Icc a b) : ℝ := c t
  have ca : F ⟨a,left_mem_Icc.mpr ab⟩=a := by
    obtain ⟨t,e⟩ := c.surjective ⟨a,left_mem_Icc.mpr ab⟩
    have le : (⟨a,left_mem_Icc.mpr ab⟩ : Icc a b)≤t := t.property.1
    exact le_antisymm ((c.monotone le : (c ⟨a,left_mem_Icc.mpr ab⟩ : ℝ)≤c t).trans
      (congrArg Subtype.val e).le) (c ⟨a,left_mem_Icc.mpr ab⟩).property.1
  have cb : F ⟨b,right_mem_Icc.mpr ab⟩=b := by
    obtain ⟨t,e⟩ := c.surjective ⟨b,right_mem_Icc.mpr ab⟩
    have le : t≤(⟨b,right_mem_Icc.mpr ab⟩ : Icc a b) := t.property.2
    exact le_antisymm (c ⟨b,right_mem_Icc.mpr ab⟩).property.2 ((congrArg Subtype.val e).ge.trans
      (c.monotone le : (c t : ℝ)≤c ⟨b,right_mem_Icc.mpr ab⟩))
  let C := splice ab F 1 1
  have m : StrictMono C := splice_strict ab c.strictMono zero_lt_one zero_lt_one
  have cz (t : ℝ) (no : t∉Icc a b) : C t=t := by
    by_cases x : t≤a
    · rw [show C t=F ⟨a,left_mem_Icc.mpr ab⟩+1*(t-a) from splice_left ab F 1 1 x,ca]
      ring
    · have y : b≤t := le_of_lt (by by_contra! ne;exact no ⟨le_of_not_ge x,ne⟩)
      rw [show C t=F ⟨b,right_mem_Icc.mpr ab⟩+1*(t-b) from splice_right ab F 1 1 y,cb]
      ring
  have s : Function.Surjective C := by
    intro t
    by_cases ht : t∈Icc a b
    · obtain ⟨u,h⟩:=c.surjective ⟨t,ht⟩
      exact ⟨u,(splice_inside ab F 1 1 u.property).trans (congrArg Subtype.val h)⟩
    · exact ⟨t,cz t ht⟩
  exact ⟨StrictMono.orderIsoOfSurjective C m s,fun t=>splice_inside ab F 1 1 t.property,cz⟩

end
end U12B229
