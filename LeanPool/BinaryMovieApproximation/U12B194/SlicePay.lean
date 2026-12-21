/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.ActualCuts

/-! A completed visit at a physical cut is exactly the corresponding
finite contiguous microscopic prefix slice, not a new sampled visit. -/

@[expose] public section
namespace U12B194
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B169 U12B172 U12B176 U12B179 U12B182 U12B184
open U12B188 U12B191
open A62U12.Path hiding flux density
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem rest_add (m : PositiveRay X) (s n : ℕ) :
    restRay (s+n) m=restRay n (restRay s m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,restRay_next,restRay_next,ih]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem state_add (m : PositiveRay X) (s n : ℕ) :
    atState (s+n) m=atState n (restRay s m) := by
  unfold U12B188.atState
  rw [rest_add]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switch_add (d : X → Bool) (m : PositiveRay X) (s n : ℕ) :
    switches d m (s+n)=switches d m s+switches d (restRay s m) n := by
  induction n with
  | zero => simp [switches]
  | succ n ih =>
    rw [Nat.add_succ,switches_succ,switches_succ,ih]
    have eq : flipCount d m (s+n)=flipCount d (restRay s m) n := by
      unfold flipCount
      rw [show s+n+1=s+(n+1) by omega,state_add m s n,state_add m s (n+1)]
    rw [eq,Nat.add_assoc]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switch_swap (d : X → Bool) (m : PositiveRay X) (n : ℕ) :
    switches (opp d) m n=switches d m n := by
  unfold switches
  apply Finset.sum_congr rfl
  intro i _
  unfold flipCount
  cases h : d (atState i m) <;> cases g : d (atState (i+1) m) <;> simp [opp,h,g]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem cut_plateau (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n)
    {j i : ℕ} (hleft : cut d m h j ≤ i) (hright : i < cut d m h (j + 1)) :
    switches d m i=j := by
  have a := switches_mono d m hleft
  have b := cut_before d m h hright
  rw [cut_at] at a
  omega

open scoped Classical in
/-- Count microscopic edges strictly between two consecutive switch cuts. -/
def visitEdges (d : X → Bool) (m : PositiveRay X) (h : ∀ j, ∃ n, j ≤ switches d m n) (j : ℕ) :=
  cut d m h (j+1)-cut d m h j-1

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem slice_stop (d c : X → Bool) (m : PositiveRay X)
    (h : ∀ j, ∃ n, j ≤ switches d m n) (j : ℕ) (pal : c = d ∨ c = opp d)
    (start : c (atState (cut d m h j) m) = true) :
    restRay (cut d m h j) m∈observedStop c 0 (visitEdges d m h j) univ := by
  let s := cut d m h j
  let t := cut d m h (j+1)
  let n := visitEdges d m h j
  let w := restRay s m
  have st : s<t := cut_strict d m h (Nat.lt_succ_self j)
  have z : s+n+1=t := by dsimp [n,visitEdges,s,t]; omega
  have p (i : ℕ) : switches c m i=switches d m i := by
    rcases pal with rfl|rfl
    · rfl
    · exact switch_swap d m i
  have a := switch_add c m s n
  have b := switch_add c m s (n+1)
  have before : switches d m (s+n)=j := cut_plateau d m h (Nat.le_add_right ..) (by omega)
  have after : switches d m (s+(n+1))=j+1 := by
    rw [←Nat.add_assoc,z,cut_at]
  have sr : switches d m s=j := cut_at ..
  rw [p (s+n),p s,before,sr] at a
  rw [p (s+(n+1)),p s,after,sr] at b
  have a0 : switches c w n=0 := by change j=j+switches c w n at a;omega
  have a1 : switches c w (n+1)=1 := by change j+1=j+switches c w (n+1) at b;omega
  have w0 : c (atState 0 w)=true := by simpa [w,←state_add] using start
  have b0 := switch_parity c w w0 n
  have b1 := switch_parity c w w0 (n+1)
  rw [a0] at b0
  rw [a1] at b1
  have l : c (atState n w)=true := by cases v : c (atState n w) <;> simp [v] at b0 ⊢
  have r : c (atState (n+1) w)=false := by cases v : c (atState (n+1) w) <;> simp [v] at b1 ⊢
  exact (stop_iff_rank c 0 n w).mpr ⟨by simpa using a0,l,r⟩

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem inside_slice (c : X → Bool) {m : PositiveRay X} {n : ℕ}
    (start : c (atState 0 m) = true) (p : m ∈ observedStop c 0 n univ) :
    ∀ i : Fin (n+1),c ((readPrefix (n+1) m).1 i).1=true := by
  have h := (stop_iff_rank c 0 n m).mp p
  have zero : switches c m n=0 := by simpa using h.1
  have acc : (readPrefix (n+1) m).1∈accepted c 0 := by
    change phases c (readPrefix (n+1) m).1=2*(2*0-1)
    rw [switches_phase,zero]
  intro i
  rw [chosen_monochrome c acc i,prefix_coord]
  exact start

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem internal_obs_literal (C : Rival X) (c : X → Bool) {n : ℕ} (z : Trace X n)
    (inC : ∀ i, c (z i).1 = true) : internalObs C c ⟨n,z⟩=edgeScore C z := by
  let F (a b : Inside c) (i : Fin n) : ℝ :=
    (if (z i.castSucc).1=(a:X) ∧ (z i.succ).1=(b:X) then 1 else 0)*affinityQ C a b
  have rr (a b : Inside c) : (heldCount (a:X) (b:X) ⟨n,z⟩:ℝ)*affinityQ C a b=
      ∑ i,F a b i := by
    unfold heldCount labelCount F
    rw [Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _=>by split <;> simp)
  calc
    _=∑ a : Inside c,∑ b : Inside c,∑ i,F a b i := by simp only [internalObs,rr]
    _=∑ a : Inside c,∑ i,∑ b : Inside c,F a b i := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _=∑ i,∑ a : Inside c,∑ b : Inside c,F a b i := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      let a : Inside c := ⟨(z i.castSucc).1,inC _⟩
      let b : Inside c := ⟨(z i.succ).1,inC _⟩
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [F,a,b]
        · intro b' _ ne
          have e : (z i.succ).1≠(b':X) := fun ee=>ne (Subtype.ext ee.symm)
          simp [F,e]
        · simp
      · intro a' _ ne
        have e : (z i.castSucc).1≠(a':X) := fun ee=>ne (Subtype.ext ee.symm)
        simp [F,e]
      · simp

open scoped Classical in
/-- Affinity of the directed state transition at one microscopic step along the ray. -/
def microPay (C : Rival X) (m : PositiveRay X) (i : ℕ) := affinityQ C (atState i m) (atState
    (i+1) m)

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem prefix_score (C : Rival X) (m : PositiveRay X) (n : ℕ) :
    edgeScore C (readPrefix (n+1) m).1=∑ i∈Finset.range n,microPay C m i := by
  rw [edgeScore,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [prefix_coord,prefix_coord]
  rfl

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem actual_slice_reward (C : Rival X) (seed : X) (d c : X → Bool) (f : RegularPath X)
    (hr : fullReady (wholeMovie f)) (h : ∀ j, ∃ n, j ≤ switches d (wholeMovie f) n)
    (j : ℕ) (pal : c = d ∨ c = opp d) (start : c (atState (cut d (wholeMovie f) h j)
      (wholeMovie f)) = true) :
    signedVisit C seed c (timeShift (clockTime (wholeMovie f) (cut d (wholeMovie f) h j)) f)=
      ∑ i∈Finset.range (visitEdges d (wholeMovie f) h j),
        microPay C (wholeMovie f) (cut d (wholeMovie f) h j+i) := by
  let m := wholeMovie f
  let s := cut d m h j
  let n := visitEdges d m h j
  let w := restRay s m
  have stop : w∈observedStop c 0 n univ := slice_stop d c m h j pal start
  have rt : wholeMovie (timeShift (clockTime m s) f)=w := (restRay_native f hr s).symm
  have c0 : c (atState 0 w)=true := by simpa [w,←state_add] using start
  unfold signedVisit
  rw [rt,tagged_at seed c 0 n w stop,internal_obs_literal C c _
    (inside_slice c c0 stop),prefix_score]
  apply Finset.sum_congr rfl
  intro i _
  change affinityQ C (atState i w) (atState (i+1) w)=affinityQ C (atState (s+i) m) (atState
    (s+i+1) m)
  rw [show s+i+1=s+(i+1) by omega,state_add m s i,state_add m s (i+1)]

end
end U12B194
