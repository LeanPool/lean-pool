/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.ColorOrder

/-! Literal physical rerooting from an outer A entrance to its kth
subsequent central B entrance, in the original stationary movie. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Apply the first time selector at the point chosen by the second, retaining the path. -/
def composePoint (F G : Points X → ℝ) (p : Points X) := F (G p,p.2)

omit [Fintype X] [DecidableEq X] [MeasurableSingletonClass X] in
theorem composePoint_meas {F G : Points X → ℝ} (mF : Measurable F) (mG : Measurable G) :
    Measurable (composePoint F G) := mF.comp (mG.prodMk measurable_snd)

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem composePoint_eqv {F G : Points X → ℝ} (p : EquivariantPoint F) (q : EquivariantPoint G) :
    EquivariantPoint (composePoint F G) := by
  intro a t f
  unfold composePoint
  change F (G (a+t,f),f)=a+F (G (t,timeShift a f),timeShift a f)
  rw [q a t f,p a]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem pairCompose {d e c : X → Bool} {F G U V : Points X → ℝ} {f : RegularPath X}
    (p : MatchLine d e F G f) (q : MatchLine e c U V f) :
    MatchLine d c (composePoint U F) (composePoint G V) f := by
  constructor
  · intro t ht
    have p' := p.forward t ht
    have q' := q.forward (F (t,f)) p'.1
    refine ⟨q'.1,?_⟩
    unfold composePoint
    rw [q'.2,p'.2]
  · intro s hs
    have q' := q.backward s hs
    have p' := p.backward (V (s,f)) q'.1
    refine ⟨p'.1,?_⟩
    unfold composePoint
    rw [p'.2,q'.2]

/-- Iterate the nearest-entrance operation along the same path in the chosen direction. -/
def walk (d : X → Bool) (fw : Bool) (n : ℕ) (p : Points X) : ℝ :=
  ((fun t=>hop d fw (t,p.2))^[n]) p.1

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_succ_out (d : X → Bool) (fw : Bool) (n : ℕ) :
    walk d fw (n+1)=composePoint (hop d fw) (walk d fw n) := by
  funext p
  exact Function.iterate_succ_apply' _ _ _

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_succ_in (d : X → Bool) (fw : Bool) (n : ℕ) :
    walk d fw (n+1)=composePoint (walk d fw n) (hop d fw) := by
  funext p
  exact Function.iterate_succ_apply _ _ _

omit [DecidableEq X] in
theorem walk_meas (d : X → Bool) (fw : Bool) (n : ℕ) :
    Measurable (walk d fw n) := by
  classical
  induction n with
  | zero => exact measurable_fst
  | succ n hn =>
    rw [walk_succ_out]
    exact composePoint_meas (hop_meas d fw) hn

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_eqv (d : X → Bool) (fw : Bool) (n : ℕ) :
    EquivariantPoint (walk d fw n) := by
  classical
  induction n with
  | zero => intro a t f; rfl
  | succ n hn =>
    rw [walk_succ_out]
    exact composePoint_eqv (fun a t f=>hop_shift d fw f a t) hn

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_pair (d : X → Bool) (n : ℕ) {f : RegularPath X} (h : Bilateral d f) :
    MatchLine d d (walk d true n) (walk d false n) f := by
  classical
  induction n with
  | zero => exact ⟨fun _ ht=>⟨ht,rfl⟩,fun _ ht=>⟨ht,rfl⟩⟩
  | succ n hn =>
    rw [walk_succ_out d true,walk_succ_in d false]
    exact pairCompose hn (native_same_match d f h)

/-- Reach the central marked point by a forward hop followed by the designated number of
opposite-color hops. -/
def toCentral (d : X → Bool) (n : ℕ) :=
  composePoint (walk (opp d) true n) (hop (opp d) true)

/-- Return to the outer marked point by backward opposite-color hops followed by a backward
entrance hop. -/
def toOuter (d : X → Bool) (n : ℕ) :=
  composePoint (hop d false) (walk (opp d) false n)

omit [DecidableEq X] in
theorem toCentral_meas (d : X → Bool) (n : ℕ) : Measurable (toCentral d n) := by
  classical
  exact
    composePoint_meas (walk_meas (opp d) true n) (hop_meas _ true)

omit [DecidableEq X] in
theorem toOuter_meas (d : X → Bool) (n : ℕ) : Measurable (toOuter d n) := by
  classical
  exact
    composePoint_meas (hop_meas _ false) (walk_meas (opp d) false n)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem toCentral_eqv (d : X → Bool) (n : ℕ) : EquivariantPoint (toCentral d n) := by
  classical
  exact
    composePoint_eqv (walk_eqv (opp d) true n) (fun a t f=>hop_shift (opp d) true f a t)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem toOuter_eqv (d : X → Bool) (n : ℕ) : EquivariantPoint (toOuter d n) := by
  classical
  exact
    composePoint_eqv (fun a t f=>hop_shift d false f a t) (walk_eqv (opp d) false n)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem physical_reroot_match (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (old : Bilateral d f) (new : Bilateral (opp d) f) :
    MatchLine d (opp d) (toCentral d n) (toOuter d n) f := by
  classical
  exact
    pairCompose (native_opp_match d f old new) (walk_pair (opp d) n new)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_literal (d : X → Bool) (n : ℕ) (f : RegularPath X) (rec : Bilateral d f) {t : ℝ}
    (pt : ingress d f t) :
    ingress d f (walk d true n (t,f)) ∧
      (n>0 → t<walk d true n (t,f)) := by
  classical
  induction n with
  | zero => exact ⟨pt,fun q=>by omega⟩
  | succ n ih =>
    rw [walk_succ_out]
    have g := hop_nearest d true f _ (rec true _ ih.1)
    refine ⟨g.1,fun _=>?_⟩
    have s : walk d true n (t,f)<hop d true (walk d true n (t,f),f) := g.2.1
    by_cases nzero : n=0
    · subst n
      exact s
    · exact (ih.2 (Nat.pos_of_ne_zero nzero)).trans s

/-- All entrances in the left-open, right-closed interval between the given times. -/
def intervalIngress (d : X → Bool) (f : RegularPath X) (a b : ℝ) : Set ℝ :=
  {t | t∈Ioc a b ∧ ingress d f t}

omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [Fintype X] in
theorem intervalIngress_finite (d : X → Bool) (f : RegularPath X) (a b : ℝ) [Finite X] :
    (intervalIngress d f a b).Finite := by
  classical
  let := Fintype.ofFinite X
  exact
    (ingress_finite d f a b).subset (fun _ p=>⟨Ioc_subset_Icc_self p.1,p.2⟩)

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem interval_add_hop [Finite X] {d : X → Bool} {f : RegularPath X} {a b c : ℝ}
    (ab : a ≤ b) (h : nearest d true f b c) :
    (intervalIngress d f a c).ncard=(intervalIngress d f a b).ncard+1 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have bc : b<c := h.2.1
  have eq : intervalIngress d f a c=insert c (intervalIngress d f a b) := by
    ext t
    constructor
    · intro p
      by_cases tc : t=c
      · exact mem_insert_iff.mpr (Or.inl tc)
      · have tb : t≤b := le_of_not_gt (fun bt=>h.2.2 t p.2 bt (p.1.2.lt_of_ne tc))
        exact mem_insert_of_mem _ ⟨⟨p.1.1,tb⟩,p.2⟩
    · intro p
      rcases mem_insert_iff.mp p with rfl|p
      · exact ⟨⟨ab.trans_lt bc,le_rfl⟩,h.1⟩
      · exact ⟨⟨p.1.1,p.1.2.trans bc.le⟩,p.2⟩
  have hc : c ∉ intervalIngress d f a b := fun p => bc.not_ge p.1.2
  rw [eq,ncard_insert_of_notMem hc (intervalIngress_finite d f a b)]

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem walk_interval_count (d : X → Bool) (n : ℕ) (f : RegularPath X) (rec : Bilateral d f)
    {a b : ℝ} (ab : a ≤ b) (pb : ingress d f b) :
    (intervalIngress d f a (walk d true n (b,f))).ncard=(intervalIngress d f a b).ncard+n := by
  classical
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have in' := walk_literal d n f rec pb
    have bd : b≤walk d true n (b,f) := by
      rcases n.eq_zero_or_pos with z|p
      · subst n; exact le_rfl
      · exact (in'.2 p).le
    have h := hop_nearest d true f _ (rec true _ in'.1)
    rw [walk_succ_out]
    change (intervalIngress d f a (hop d true (walk d true n (b,f),f))).ncard=_
    rw [interval_add_hop (ab.trans bd) h,ih]
    omega

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
/-- Exact rank of the reindexed central ingress in the original path,
not the rank of a grid or hypothetical Markov skeleton. -/
theorem central_exact_rank (d : X → Bool) (n : ℕ) (f : RegularPath X)
    (source : Bilateral d f) (dest : Bilateral (opp d) f) {t : ℝ} (pt : ingress d f t) :
    (intervalIngress (opp d) f t (toCentral d n (t,f))).ncard=n+1 := by
  classical
  obtain ⟨u,pu,tu⟩:=source true t pt
  obtain ⟨v,win,pv⟩:=opposite_between d tu pt pu
  have h := hop_nearest (opp d) true f t ⟨v,pv,win.1⟩
  have ns : intervalIngress (opp d) f t t=∅ := by
    ext s
    exact ⟨fun p=>(p.1.1.not_ge p.1.2).elim,fun p=>p.elim⟩
  change (intervalIngress (opp d) f t (walk (opp d) true n (hop (opp d) true (t,f),f))).ncard=_
  rw [walk_interval_count (opp d) n f dest h.2.1.le h.1,interval_add_hop le_rfl h,ns,ncard_empty]
  omega

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem physical_reroot_ae (seed : X) (d : X → Bool) (n : ℕ) :
    ∀ᵐ f ∂P,MatchLine d (opp d) (toCentral d n) (toOuter d n) f := by
  have p : ∀ᵐ f ∂P,Bilateral d f :=
    eventually_all.mpr (fun fw=>native_recurrent C P law seed d fw)
  have q : ∀ᵐ f ∂P,Bilateral (opp d) f :=
    eventually_all.mpr (fun fw=>native_recurrent C P law seed (opp d) fw)
  exact (p.and q).mono (fun f h=>physical_reroot_match d n f h.1 h.2)

include law in
/-- Actual outer-to-central Campbell rerooting. Here n=0 matches the
next opposite ingress, and n≥0 matches the (n+1)st such ingress.
The same actual anchored path is used on both sides. -/
theorem native_outer_central_transport (seed : X) (d : X → Bool) (n : ℕ)
    {B : Set (RegularPath X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (anchored B) f ∂P)=
      ∫⁻ f,nativeCount (opp d) 0 (pullMark (toOuter d n) (anchored B)) f ∂P :=
  native_mark_transport C P law seed d (opp d) (toCentral_meas d n) (toOuter_meas d n)
    (toCentral_eqv d n) (physical_reroot_ae C P law seed d n) mB

end
end U12B182
