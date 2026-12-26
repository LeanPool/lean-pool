/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B188.PrefixClock

/-! Literal terminal color rank, disjoint physical lengths, and
finite completion on a recurrent crossing-active actual line. -/

@[expose] public section
namespace U12B188
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Zero or one according as the next microscopic step preserves or changes the gate label. -/
def flipCount (d : X → Bool) (m : PositiveRay X) (i : ℕ) : ℕ :=
  if d (atState i m)=d (atState (i+1) m) then 0 else 1

/-- Count gate-label changes among the first `n` microscopic steps. -/
def switches (d : X → Bool) (m : PositiveRay X) (n : ℕ) : ℕ :=
  ∑ i∈Finset.range n,flipCount d m i

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem switches_succ (d : X → Bool) (m : PositiveRay X) (n : ℕ) :
    switches d m (n+1)=switches d m n+flipCount d m n := Finset.sum_range_succ _ _

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switches_mono (d : X → Bool) (m : PositiveRay X) : Monotone (switches d m) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [switches_succ]
  omega

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switches_phase (d : X → Bool) (m : PositiveRay X) (n : ℕ) :
    U12B169.phases d (readPrefix (n+1) m).1=switches d m n := by
  unfold U12B169.phases switches
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [prefix_coord (n+1),prefix_coord (n+1)]
  rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem flip_le (d : X → Bool) (m : PositiveRay X) (n : ℕ) : flipCount d m n≤1 := by
  unfold flipCount
  split <;> omega

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem switch_parity (d : X → Bool) (m : PositiveRay X) (start : d (atState 0 m) = true) (n : ℕ) :
    (switches d m n+(d (atState n m)).toNat)%2=1 := by
  induction n with
  | zero => simp [switches,start]
  | succ n ih =>
    rw [switches_succ]
    cases a : d (atState n m) <;> cases b : d (atState (n+1) m) <;>
      simp [a,b,flipCount] at ih ⊢ <;> omega

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem stop_iff_rank (d : X → Bool) (k n : ℕ) (m : PositiveRay X) :
    m∈observedStop d k n univ ↔ switches d m n=2*(2*k-1) ∧
      d (atState n m)=true ∧ d (atState (n+1) m)=false := by
  change (U12B169.phases d (readPrefix (n+1) m).1=2*(2*k-1) ∧
    finalExit d (readPrefix (n+1) m)) ∧ (readPrefix (n+1) m).1∈univ ↔ _
  rw [switches_phase]
  simp only [mem_univ,and_true,finalExit,prefix_coord,Fin.val_last,atState,restRay]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem stop_hit_succ (d : X → Bool) {k n : ℕ} (m : PositiveRay X)
    (h : m ∈ observedStop d k n univ) :
    switches d m n=2*(2*k-1) ∧ switches d m (n+1)=2*(2*k-1)+1 := by
  obtain ⟨p,q,r⟩:=(stop_iff_rank d k n m).mp h
  exact ⟨p,by rw [switches_succ,p];simp [flipCount,q,r]⟩

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem stop_disjoint (d : X → Bool) (k : ℕ) :
    Pairwise (Disjoint on (fun n : ℕ=>observedStop d k n (univ : Set (Trace X n)))) := by
  have cut {a b : ℕ} (lt : a<b) : Disjoint (observedStop d k a univ) (observedStop d k b univ) := by
    apply disjoint_left.mpr
    intro m first second
    have p := (stop_hit_succ d m first).2
    have q := (stop_hit_succ d m second).1
    have h := switches_mono d m (show a+1≤b from lt)
    rw [p,q] at h
    omega
  intro a b ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact cut lt
  · exact (cut gt).symm

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem recurrent_after [Finite X] (d : X → Bool) (f : RegularPath X)
    (rec : Bilateral d f) (p0 : ingress d f 0) {a : ℝ} (a0 : 0 ≤ a) :
    ∃ t,a<t ∧ ingress d f t := by
  classical
  let : Fintype X := Fintype.ofFinite X
  by_contra h
  push Not at h
  let A := {t | t∈Icc 0 a ∧ ingress d f t}
  obtain ⟨s,win,max⟩:=(ingress_finite d f 0 a).exists_maximal ⟨0,⟨le_rfl,a0⟩,p0⟩
  obtain ⟨t,pt,st⟩:=rec true s win.2
  have st' : s<t := st
  have tm : t∈A := ⟨⟨win.1.1.trans st'.le,le_of_not_gt (fun at_=>h t at_ pt)⟩,pt⟩
  exact st'.not_ge (max tm st'.le)

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem physical_flip_grows (d : X → Bool) (f : RegularPath X)
    (rec : Bilateral d f) (p0 : ingress d f 0) (h : fullReady (wholeMovie f)) (n : ℕ) :
    ∃ j,switches d (wholeMovie f) n<switches d (wholeMovie f) j := by
  let m := wholeMovie f
  let c := clockTime m
  have strict := clock_strict m h
  have n0 : 0≤c n := strict.monotone (Nat.zero_le n)
  obtain ⟨t,nt,x,e,xd,ed,g⟩:=recurrent_after d f rec p0 n0
  obtain ⟨j,tj⟩:=actual_jump_seen f h (n0.trans_lt nt) g
  have ord : n≤j := by
    rw [tj] at nt
    have v : c n<c (j+1) := nt
    have z := strict.lt_iff_lt.mp v
    omega
  have lift : Jump f (f.val (c j)) (f.val (c (j+1))) (c (j+1)) :=
    first_is_jump (step_native_clock f h j)
  have labels := jump_labels_unique (tj ▸ g) lift
  have flip : flipCount d m j=1 := by
    unfold flipCount
    rw [atState_native f h j,atState_native f h (j+1),←labels.1,←labels.2,xd,ed]
    decide
  refine ⟨j+1,(switches_mono d m ord).trans_lt ?_⟩
  change switches d m j<switches d m (j+1)
  rw [switches_succ,flip]
  omega

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem physical_flip_reaches (d : X → Bool) (f : RegularPath X) (rec : Bilateral d f)
    (p0 : ingress d f 0) (h : fullReady (wholeMovie f)) (k : ℕ) :
    ∃ j,k≤switches d (wholeMovie f) j := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i,ki⟩:=ih
    obtain ⟨j,ij⟩:=physical_flip_grows d f rec p0 h i
    exact ⟨j,by omega⟩

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- A valid outer-rooted native path reaches the true terminal
crossing in a finite microscopic stratum. -/
theorem physical_stopping_exists (d : X → Bool) (f : RegularPath X)
    (rec : Bilateral d f) (p0 : ingress d f 0) (h : fullReady (wholeMovie f))
    (k : ℕ) (_hk : 0 < k) :
    ∃ n,wholeMovie f∈observedStop d k n univ := by
  let m := wholeMovie f
  let K := 2*(2*k-1)+1
  have Kp : 0<K := by dsimp [K];omega
  have R := physical_flip_reaches d f rec p0 h K
  let j := Nat.find R
  have large : K≤switches d m j := Nat.find_spec R
  have j0 : j≠0 := by intro jz;rw [jz] at large;simpa [switches] using (Nat.not_le_of_gt Kp) large
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero j0
  have low : switches d m n<K := by
    by_contra! q
    have b : j≤n := Nat.find_min' R q
    rw [eq] at b
    omega
  have hi : K≤switches d m (n+1) := by rw [eq] at large;exact large
  have s := switches_succ d m n
  have le := flip_le d m n
  have r : switches d m n=2*(2*k-1) := by dsimp [K] at hi low;omega
  have r' : switches d m (n+1)=2*(2*k-1)+1 := by dsimp [K] at hi low;omega
  have start : d (atState 0 m)=true := ingress_right d p0
  have p := switch_parity d m start n
  have q := switch_parity d m start (n+1)
  rw [r] at p
  rw [r'] at q
  refine ⟨n,(stop_iff_rank d k n m).mpr ⟨r,?_,?_⟩⟩
  · cases a : d (atState n m) <;> simp [a] at p ⊢
  · cases a : d (atState (n+1) m) <;> simp [a] at q ⊢
    omega

end
end U12B188
