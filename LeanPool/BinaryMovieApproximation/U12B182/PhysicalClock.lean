/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B179.EntranceFuture

/-! Globally measurable coordinates of literal directed physical
jumps. Rational bracketing covers every jump pathwise and does not
discard even a true jump on a deterministic dyadic endpoint. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem jump_shift {f : RegularPath X} {a t : ℝ} {x e : X} :
    Jump (timeShift a f) x e t↔Jump f x e (a+t) := by
  change (x≠e ∧ f.val (t+a)=e ∧ ∃ l<t,∀ s,l<s→s<t→f.val (s+a)=x) ↔ _
  simp only [add_comm t a]
  constructor
  · rintro ⟨ne,fe,l,lt,v⟩
    refine ⟨ne,fe,a+l,by linarith,fun s ls st=>?_⟩
    simpa using v (s-a) (by linarith) (by linarith)
  · rintro ⟨ne,fe,l,lt,v⟩
    exact ⟨ne,fe,l-a,by linarith,fun s ls st=>v (s+a) (by linarith) (by linarith)⟩

/-- Absolute time of the first detected departure from the specified microstate on an interval. -/
def clock (a b : ℝ) (x : X) (f : RegularPath X) : ℝ :=
  a+movieTick (b-a) x (movie (b-a) (timeShift a f))

omit [Fintype X] in
theorem clock_meas [Finite X] (a b : ℝ) (x : X) : Measurable (clock a b x) := by
  classical
  let := Fintype.ofFinite X
  exact
    measurable_const.add (((firstTick_meas (b-a) x).comp (flagRay_meas _ _)).comp
        ((movie_meas _).comp (timeShift_meas a)))

/-- Paths whose first detected jump in the nonempty interval has the specified directed
endpoints. -/
def fired (a b : ℝ) (x e : X) :=
  if a<b then timeShift a ⁻¹' firstDirected (b-a) x e else (∅ : Set (RegularPath X))

omit [Fintype X] in
theorem fired_meas [Finite X] (a b : ℝ) (x e : X) : MeasurableSet (fired a b x e) := by
  let : Fintype X := Fintype.ofFinite X
  unfold fired
  split
  · exact (firstDirected_measurable _ _ _).preimage (timeShift_meas _)
  · exact MeasurableSet.empty

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem clock_picks [Finite X] {a b t : ℝ} {x e : X} {f : RegularPath X}
    (h : First f a b x e t) : clock a b x f=t := by
  let : Fintype X := Fintype.ofFinite X
  have g : First (timeShift a f) 0 (b-a) x e (t-a) :=
    first_shift.mpr (by simpa using h)
  unfold clock movieTick
  rw [flag_movie,(first_hits_movie (timeShift a f) g).1]
  ring

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem fired_literal [Finite X] {a b : ℝ} {x e : X} {f : RegularPath X} :
    f∈fired a b x e ↔ First f a b x e (clock a b x f) := by
  let : Fintype X := Fintype.ofFinite X
  by_cases ab : a<b
  · rw [fired,ite_eq_left ab,mem_preimage,movie_first_literal _ _ (sub_pos.mpr ab)]
    constructor
    · rintro ⟨u,hu⟩
      have h : First f a b x e (a+u) := by simpa using first_shift.mp hu
      rwa [clock_picks h]
    · intro h
      refine ⟨clock a b x f-a,first_shift.mpr ?_⟩
      simpa using h
  · rw [fired,ite_eq_right ab]
    exact ⟨fun q=>q.elim,fun h=>(ab (h.1.1.trans h.1.2)).elim⟩

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem jump_clock_iff [Finite X] (f : RegularPath X) (x e : X) (t : ℝ) :
    Jump f x e t ↔ ∃ (a b : ℚ),f∈fired a b x e ∧ clock a b x f=t := by
  let : Fintype X := Fintype.ofFinite X
  constructor
  · rintro ⟨ne,fe,l,lt,pre⟩
    obtain ⟨a,la,at'⟩:=exists_rat_btwn lt
    obtain ⟨b,tb,_⟩:=exists_rat_btwn (show t<t+1 by linarith)
    have h : First f (a:ℝ) (b:ℝ) x e t :=
      ⟨⟨at',tb⟩,pre _ la at',ne,fe,fun s sa st=>pre s (la.trans sa) st⟩
    exact ⟨a,b,fired_literal.mpr ((clock_picks h).symm ▸ h),clock_picks h⟩
  · rintro ⟨a,b,g,v⟩
    rw [←v]
    exact first_is_jump (fired_literal.mp g)

omit [DecidableEq X] [Fintype X] in
theorem jump_joint_meas [Finite X] (x e : X) :
    MeasurableSet {z : ℝ×RegularPath X | Jump z.2 x e z.1} := by
  classical
  let := Fintype.ofFinite X
  simp_rw [jump_clock_iff]
  simp only [ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion (fun a=>MeasurableSet.iUnion (fun b=>
    ((fired_meas (a:ℝ) (b:ℝ) x e).preimage measurable_snd).inter
      (measurableSet_eq_fun ((clock_meas _ _ x).comp measurable_snd) measurable_fst)))

/-- A hidden jump at the given time changes the observed label from false to true. -/
def ingress (d : X → Bool) (f : RegularPath X) (t : ℝ) : Prop :=
  ∃ x e, d x=false ∧ d e=true ∧ Jump f x e t

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_shift [Finite X] (d : X → Bool) (f : RegularPath X) (a t : ℝ) :
    ingress d (timeShift a f) t↔ingress d f (a+t) := by
  let : Fintype X := Fintype.ofFinite X
  simp only [ingress,jump_shift]

omit [Fintype X] in
omit [DecidableEq X] in
theorem ingress_joint_meas [Finite X] (d : X → Bool) :
    MeasurableSet {z : ℝ×RegularPath X | ingress d z.2 z.1} := by
  classical
  let : Fintype X := Fintype.ofFinite X
  unfold ingress
  simp only [ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion (fun x=>MeasurableSet.iUnion (fun e=>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (jump_joint_meas x e))))

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_finite [Finite X] (d : X → Bool) (f : RegularPath X) (a b : ℝ) :
    {t | t∈Icc a b ∧ ingress d f t}.Finite := by
  let : Fintype X := Fintype.ofFinite X
  have fin (x e : X) : {t | t∈Icc a b ∧ Jump f x e t}.Finite := by
    choose l r self iso using jump_locally_isolated f x e
    obtain ⟨F,hF⟩:=isCompact_Icc (a:=a) (b:=b) |>.elim_finite_subcover (fun t=>Ioo (l t) (r t))
      (fun _=>isOpen_Ioo) (fun t _=>mem_iUnion.mpr ⟨t,self t⟩)
    refine F.finite_toSet.subset ?_
    intro t ht
    obtain ⟨s,hs⟩:=mem_iUnion.mp (hF ht.1)
    obtain ⟨hf,hm⟩:=mem_iUnion.mp hs
    exact (iso s t hm ht.2).symm ▸ hf
  apply (finite_iUnion (fun x : X=>finite_iUnion (fun e : X=>fin x e))).subset
  rintro t ⟨ht,x,e,_,_,g⟩
  exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨e,ht,g⟩⟩

end
end U12B182
