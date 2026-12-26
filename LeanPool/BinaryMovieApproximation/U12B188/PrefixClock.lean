/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B184.ChronologicalDensity

/-! Compatible literal microscopic prefixes and exhaustive physical
jump clocks on the actual native movie. -/

@[expose] public section
namespace U12B188
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The residual movie after reading `n` held state–duration pairs. -/
def restRay (n : ℕ) (m : PositiveRay X) := (readPrefix n m).2

/-- Duration returned by the first-jump reader on the residual movie after `n` reads. -/
def nextGap (n : ℕ) (m : PositiveRay X) := (step (restRay n m)).1

/-- Initial state of the residual movie after `n` reads. -/
def atState (n : ℕ) (m : PositiveRay X) := stateZero (restRay n m)

/-- Every finite prefix of the movie can be read with strictly positive waiting times. -/
def fullReady (m : PositiveRay X) : Prop := ∀ n,ready n m

theorem fullReady_meas : MeasurableSet {m : PositiveRay X | fullReady m} := by
  unfold fullReady
  simp only [ofPred_forall]
  exact MeasurableSet.iInter ready_meas

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem restRay_first (n : ℕ) (m : PositiveRay X) :
    restRay (n+1) m=restRay n (step m).2.2 := rfl

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem restRay_next (n : ℕ) (m : PositiveRay X) :
    restRay (n+1) m=(step (restRay n m)).2.2 := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [restRay_first (n+1),ih,restRay_first]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem prefix_coord (n : ℕ) (m : PositiveRay X) (i : Fin n) :
    (readPrefix n m).1 i=(atState i.val m,nextGap i.val m) := by
  induction n generalizing m with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih (step m).2.2 j

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem gap_pos_of_ready (n : ℕ) (m : PositiveRay X) (h : ready (n + 1) m) :
    0<nextGap n m := by
  induction n generalizing m with
  | zero => exact h.1
  | succ n ih => exact ih (step m).2.2 h.2

/-- Physical time accumulated by the first `n` successive holding intervals. -/
def clockTime (m : PositiveRay X) : ℕ→ℝ
  | 0 => 0
  | n+1 => clockTime m n+nextGap n m

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem clock_strict (m : PositiveRay X) (h : fullReady m) : StrictMono (clockTime m) :=
  strictMono_nat_of_lt_succ (fun n=>lt_add_of_pos_right _ (gap_pos_of_ready n m (h (n+1))))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem restRay_native (f : RegularPath X) (h : fullReady (wholeMovie f)) (n : ℕ) :
    restRay n (wholeMovie f)=wholeAfter (clockTime (wholeMovie f) n) f := by
  induction n with
  | zero => simp only [restRay,readPrefix,clockTime,wholeAfter,timeShift_zero]
  | succ n ih =>
    let a := clockTime (wholeMovie f) n
    have p : 0<(step (wholeMovie (timeShift a f))).1 := by
      change 0<(step (wholeAfter a f)).1
      rw [←ih]
      exact gap_pos_of_ready n _ (h (n+1))
    obtain ⟨t,e,_,v⟩:=step_native_of_pos (timeShift a f) p
    have g : nextGap n (wholeMovie f)=t := by
      unfold nextGap
      rw [ih]
      exact congrArg Prod.fst v
    rw [restRay_next,ih,clockTime,g]
    change (step (wholeMovie (timeShift a f))).2.2=wholeAfter (a+t) f
    rw [v]
    exact wholeAfter_shift a t f

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem atState_native (f : RegularPath X) (h : fullReady (wholeMovie f)) (n : ℕ) :
    atState n (wholeMovie f)=f.val (clockTime (wholeMovie f) n) := by
  unfold atState
  rw [restRay_native f h n]
  change f.val (0+clockTime (wholeMovie f) n)=_
  rw [zero_add]

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem step_native_clock (f : RegularPath X) (h : fullReady (wholeMovie f)) (n : ℕ) :
    let a := clockTime (wholeMovie f) n
    let b := clockTime (wholeMovie f) (n+1)
    First f a (b+1) (f.val a) (f.val b) b := by
  let a := clockTime (wholeMovie f) n
  have hrest : restRay n (wholeMovie f)=wholeMovie (timeShift a f) := restRay_native f h n
  have p : 0<(step (wholeMovie (timeShift a f))).1 := by
    rw [←hrest]
    exact gap_pos_of_ready n _ (h (n+1))
  obtain ⟨t,e,g,v⟩:=step_native_of_pos (timeShift a f) p
  have eq : nextGap n (wholeMovie f)=t := by unfold nextGap;rw [hrest];exact congrArg Prod.fst v
  have r := first_shift.mp g
  have ea : f.val (0+a)=f.val a := by rw [zero_add]
  have eb : f.val (a+t)=e := by
    simpa [timeShift,translatePath,add_comm] using g.2.2.2.1
  change First f a (clockTime (wholeMovie f) (n+1)+1) (f.val a) _ _
  rw [clockTime,eq]
  change First f a (a+t+1) (f.val a) (f.val (a+t)) (a+t)
  rw [eb,add_assoc]
  simpa [timeShift,translatePath] using r

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem all_jump_finite [Finite X] (f : RegularPath X) (a b : ℝ) :
    {t | t∈Icc a b ∧ ∃ x e,Jump f x e t}.Finite := by
  classical
  let : Fintype X := Fintype.ofFinite X
  apply (finite_iUnion (fun e : X=>ingress_finite (fun s=>decide (s=e)) f a b)).subset
  rintro t ⟨ti,x,e,g⟩
  exact mem_iUnion.mpr ⟨e,ti,x,e,by simp [g.1],by simp,g⟩

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem clocks_unbounded (f : RegularPath X) (h : fullReady (wholeMovie f)) (M : ℝ) :
    ∃ n,M<clockTime (wholeMovie f) n := by
  by_contra ne
  push Not at ne
  let c := clockTime (wholeMovie f)
  have strict := clock_strict (wholeMovie f) h
  let A : Set ℝ := {t | t∈Icc 0 M ∧ ∃ x e,Jump f x e t}
  let _ : Finite A := (all_jump_finite f 0 M).to_subtype
  let F (n : ℕ) : A := ⟨c (n+1),⟨(strict (Nat.zero_lt_succ n)).le,ne (n+1)⟩,
    _,_,first_is_jump (step_native_clock f h n)⟩
  have inj : Function.Injective F := fun i j eq=>Nat.succ.inj (strict.injective
    (congrArg Subtype.val eq))
  let _ : Finite ℕ := Finite.of_injective F inj
  exact _root_.not_finite ℕ

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem no_jump_inside_first {f : RegularPath X} {a T s t : ℝ} {x e y z : X}
    (g : First f a T x e t) (as' : a < s) (st : s < t) (p : Jump f y z s) : False := by
  obtain ⟨ne,fe,l,ls,left⟩:=p
  let b := (max l a+s)/2
  have mx := max_lt ls as'
  have ab : a<b := by dsimp [b];linarith [le_max_right l a]
  have lb : l<b := by dsimp [b];linarith [le_max_left l a]
  have bs : b<s := by dsimp [b];linarith
  exact ne ((left b lb bs).symm.trans ((g.2.2.2.2 b ab (bs.trans st)).trans
    ((g.2.2.2.2 s as' st).symm.trans fe)))

omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Every physical microscopic jump strictly after the anchor is
one of the extracted true step times; the moving sampler skips none. -/
theorem actual_jump_seen (f : RegularPath X) (h : fullReady (wholeMovie f)) {t : ℝ}
    (t0 : 0 < t) {x e : X} (jt : Jump f x e t) :
    ∃ n,t=clockTime (wholeMovie f) (n+1) := by
  let c := clockTime (wholeMovie f)
  have has : ∃ n,t≤c n := by
    obtain ⟨n,nt⟩:=clocks_unbounded f h t
    exact ⟨n,nt.le⟩
  let j := Nat.find has
  have hj : t≤c j := Nat.find_spec has
  have j0 : j≠0 := by
    intro z
    rw [z] at hj
    exact t0.not_ge hj
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero j0
  have lt : c n<t := by
    by_contra! q
    have b : j≤n := Nat.find_min' has q
    rw [eq] at b
    omega
  have hi : t≤c (n+1) := by rw [eq] at hj;exact hj
  refine ⟨n,hi.eq_or_lt.resolve_right (fun off=>?_ )⟩
  exact no_jump_inside_first (step_native_clock f h n) lt off jt

end
end U12B188
