/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.SlicePay

/-! Exact reindexing of the global chronological edge score. The
last crossing is a true final exit, not an interior transition. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B169 U12B172 U12B176 U12B179 U12B182 U12B184
open U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
theorem prefix_partition (a : ℕ → ℕ) (a0 : a 0 = 0) (ha : StrictMono a) (w : ℕ → ℝ) (j : ℕ) :
    (∑ i∈Finset.range (a j),w i)=∑ k∈Finset.range j,
      ((∑ i∈Finset.range (a (k+1)-a k-1),w (a k+i))+w (a (k+1)-1)) := by
  induction j with
  | zero => simp [a0]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have l : a j<a (j+1) := ha (Nat.lt_succ_self j)
    let k := a (j+1)-a j-1
    have e : a (j+1)=a j+(k+1) := by dsimp [k];omega
    calc
      _=(∑ i∈Finset.range (a j+(k+1)),w i) := by rw [←e]
      _=(∑ i∈Finset.range (a j),w i)+∑ i∈Finset.range (k+1),w (a j+i) :=
        Finset.sum_range_add _ _ _
      _=_ := by
        rw [Finset.sum_range_succ,ih,show a j+k=a (j+1)-1 by omega]

open scoped Classical in
theorem pair_sum (w : ℕ → ℝ) (j : ℕ) :
    (∑ i∈Finset.range (2*j),w i)=∑ i∈Finset.range j,(w (2*i)+w (2*i+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih]
    ring

open scoped Classical in
theorem whole_split (a : ℕ → ℕ) (a0 : a 0 = 0) (ha : StrictMono a) (w : ℕ → ℝ)
    (j n : ℕ) (end' : a (2 * j + 1) = n + 1) :
    let H (k : ℕ) := ∑ i∈Finset.range (a (k+1)-a k-1),w (a k+i)
    (∑ i∈Finset.range n,w i)=
      ((∑ i∈Finset.range (j+1),H (2*i))+(∑ i∈Finset.range j,H (2*i+1)))+
      ∑ i∈Finset.range j,(w (a (2*i+1)-1)+w (a (2*(i+1))-1)) := by
  let H (k : ℕ) := ∑ i∈Finset.range (a (k+1)-a k-1),w (a k+i)
  have h := prefix_partition a a0 ha w (2*j+1)
  change (∑ i∈Finset.range (a (2*j+1)),w i)=
    ∑ k∈Finset.range (2*j+1),(H k+w (a (k+1)-1)) at h
  rw [end',Finset.sum_range_succ,Finset.sum_range_succ,end',Nat.add_sub_cancel,pair_sum] at h
  change (∑ i∈Finset.range n,w i)=
    ((∑ i∈Finset.range (j+1),H (2*i))+(∑ i∈Finset.range j,H (2*i+1)))+
    ∑ i∈Finset.range j,(w (a (2*i+1)-1)+w (a (2*(i+1))-1))
  rw [Finset.sum_range_succ]
  have ea (i : ℕ) : 2*i+1+1=2*(i+1) := by omega
  simp only [←add_assoc] at h ⊢
  simp_rw [ea] at h
  simp only [Finset.sum_add_distrib] at h ⊢
  linear_combination h

open scoped Classical in
/-- Affinity of a jump into the indicated side at zero, summed over possible crossing edges. -/
def zeroCross (C : Rival X) (c : X → Bool) (f : RegularPath X) : ℝ :=
  ∑ x : Inside (opp c),∑ e : Inside c,
    (edgeAtZero (x:X) (e:X)).indicator (fun _=>affinityQ C x e) f

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem zero_cross_literal (C : Rival X) (c : X → Bool) {f : RegularPath X} {x e : X}
    (hx : c x = false) (he : c e = true) (g : Jump f x e 0) : zeroCross C c f=affinityQ C x e := by
  let a : Inside (opp c) := ⟨x,by simp [opp,hx]⟩
  let b : Inside c := ⟨e,he⟩
  unfold zeroCross
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact Set.indicator_of_mem (show f∈edgeAtZero (a:X) (b:X) from g) _
    · intro q _ ne
      apply Set.indicator_of_notMem
      intro j
      exact ne (Subtype.ext (jump_labels_unique j g).2)
    · simp
  · intro q _ ne
    apply Finset.sum_eq_zero
    intro r _
    apply Set.indicator_of_notMem
    intro j
    exact ne (Subtype.ext (jump_labels_unique j g).1)
  · simp

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_cross_pay (C : Rival X) (d c : X → Bool) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (h : ∀ j, ∃ n, j ≤ switches d (wholeMovie f) n)
    {j : ℕ} (jp : 0 < j)
    (left : c (atState (cut d (wholeMovie f) h j - 1) (wholeMovie f)) = false)
    (right : c (atState (cut d (wholeMovie f) h j) (wholeMovie f)) = true) :
    zeroCross C c (timeShift (clockTime (wholeMovie f) (cut d (wholeMovie f) h j)) f)=
      microPay C (wholeMovie f) (cut d (wholeMovie f) h j-1) := by
  let m := wholeMovie f
  let k := cut d m h j
  have kp : 0<k := by
    have s := cut_strict d m h jp
    rw [cut_zero] at s
    exact s
  let i := k-1
  have a : k=i+1 := by omega
  let t := clockTime m k
  have jump : Jump f (atState i m) (atState k m) t := by
    have g := first_is_jump (step_native_clock f hr i)
    change Jump f (atState i m) (atState k m) (clockTime m k)
    rw [a,atState_native f hr i,atState_native f hr (i+1)]
    exact g
  have shiftJump : Jump (timeShift t f) (atState i m) (atState k m) 0 := by
    apply jump_shift.mpr
    simpa using jump
  change zeroCross C c (timeShift t f)=microPay C m i
  rw [zero_cross_literal C c left right shiftJump,microPay,←a]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switch_color_of_rank (d : X → Bool) (m : PositiveRay X) (start : d (atState 0 m) = true)
    (i j : ℕ) (s : switches d m i = j) : d (atState i m)=decide (j%2=0) := by
  have p := switch_parity d m start i
  rw [s] at p
  cases h : d (atState i m) <;> simp [h] at p ⊢ <;> omega

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rank_cut_prev (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {j : ℕ} (jp : 0 < j) : switches d m (cut d m h j-1)=j-1 := by
  have p := cut_strict d m h jp
  rw [cut_zero] at p
  have eq : cut d m h ((j-1)+1)=(cut d m h j-1)+1 := by
    rw [show (j-1)+1=j by omega]
    omega
  exact cut_prev d m h eq

open scoped Classical in
/-- Sum the incoming affinities on both sides over the indicated number of alternating phase
pairs. -/
def crossPhases (C : Rival X) (d : X → Bool) (j : ℕ) (f : RegularPath X) :=
  ∑ i∈Finset.range j,(zeroCross C (opp d) (phaseAction (toCentral d i) f)+
    zeroCross C d (phaseAction (U12B182.walk d true (i+1)) f))

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem complete_score_partition (C : Rival X) (seed : X) (d : X → Bool) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (bd : Bilateral d f) (be : Bilateral (opp d) f)
    (r : ingress d f 0) {k n : ℕ} (st : wholeMovie f ∈ observedStop d k n univ) :
    edgeScore C (readPrefix (n+1) (wholeMovie f)).1=
      signedPhases C seed d (2*k-1) f+crossPhases C d (2*k-1) f := by
  let m := wholeMovie f
  let h := physical_flip_reaches d f bd r hr
  let a := cut d m h
  let j := 2*k-1
  let H (i : ℕ) := ∑ u∈Finset.range (visitEdges d m h i),microPay C m (a i+u)
  let w := microPay C m
  have start := atState_zero_color d f r
  have color (i : ℕ) : d (atState (a i) m)=decide (i%2=0) :=
    switch_color_of_rank d m start _ i (cut_at d m h i)
  have prev (i : ℕ) (hi : 0 < i) : d (atState (a i-1) m)=decide ((i-1)%2=0) :=
    switch_color_of_rank d m start _ _ (rank_cut_prev d m h hi)
  have even (i : ℕ) : signedVisit C seed d (phaseAction (U12B182.walk d true i) f)=H (2*i) := by
    unfold phaseAction
    rw [←even_cut_native d f hr bd r h i]
    apply actual_slice_reward C seed d d f hr h _ (.inl rfl)
    change d (atState (a (2*i)) m)=true
    simp [color]
  have odd (i : ℕ) : signedVisit C seed (opp d) (phaseAction (toCentral d i) f)=H (2*i+1) := by
    unfold phaseAction
    rw [←odd_cut_native d f hr bd be r h i]
    apply actual_slice_reward C seed d (opp d) f hr h _ (.inr rfl)
    change (opp d) (atState (a (2*i+1)) m)=true
    simp [opp,color]
  have crossA (i : ℕ) : zeroCross C (opp d) (phaseAction (toCentral d i) f)=w (a (2*i+1)-1) := by
    unfold phaseAction
    rw [←odd_cut_native d f hr bd be r h i]
    apply cut_cross_pay C d (opp d) f hr h (show 0<2*i+1 by omega)
    · change (opp d) (atState (a (2*i+1)-1) m)=false
      simp [opp,prev,show 2*i+1-1=2*i by omega]
    · change (opp d) (atState (a (2*i+1)) m)=true
      simp [opp,color]
  have crossB (i : ℕ) : zeroCross C d (phaseAction (U12B182.walk d true (i+1)) f)=w (a
    (2*(i+1))-1) := by
    unfold phaseAction
    rw [←even_cut_native d f hr bd r h (i+1)]
    apply cut_cross_pay C d d f hr h (show 0<2*(i+1) by omega)
    · change d (atState (a (2*(i+1))-1) m)=false
      simp [prev,show 2*(i+1)-1=2*i+1 by omega]
    · change d (atState (a (2*(i+1))) m)=true
      simp [color]
  rw [prefix_score,signedPhases,crossPhases]
  simp_rw [even,odd,crossA,crossB]
  exact whole_split a (cut_zero d m h) (cut_strict d m h) w j n (cuts_end_at_stop d m h st)

end
end U12B194
