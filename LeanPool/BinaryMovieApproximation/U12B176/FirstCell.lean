/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.CountChart

/-! The first directed jump reported by the original native movie is
the literal first jump of the actual right-continuous microscopic
path inside the cell. Nothing is inferred from sampled endpoint labels. -/

@[expose] public section
namespace U12B176
open A62U12.Ideal A62U12.Path U12B172 Set MeasureTheory
open scoped ENNReal
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- The path is at `e` at time `t` and constantly at a different state `x` immediately before
it. -/
def Jump (f : RegularPath X) (x e : X) (t : ℝ) : Prop :=
  x≠e ∧ f.val t=e ∧ ∃ l<t,∀ s,l<s→s<t→f.val s=x

open scoped Classical in
/-- The first change after `a` and before `b` is from `x` to `e` at time `t`. -/
def First (f : RegularPath X) (a b : ℝ) (x e : X) (t : ℝ) : Prop :=
  (a<t ∧ t<b) ∧ f.val a=x ∧ x≠e ∧ f.val t=e ∧ ∀ s,a<s→s<t→f.val s=x

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_is_jump {f : RegularPath X} {a b : ℝ} {x e : X} {t : ℝ}
    (h : First f a b x e t) : Jump f x e t :=
  ⟨h.2.2.1,h.2.2.2.1,a,h.1.1,h.2.2.2.2⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_unique {f : RegularPath X} {a b : ℝ} {x e : X} {t s : ℝ}
    (h : First f a b x e t) (k : First f a b x e s) : t=s := by
  rcases lt_trichotomy t s with q|q|q
  · exact (h.2.2.1 ((k.2.2.2.2 t h.1.1 q).symm.trans h.2.2.2.1)).elim
  · exact q
  · exact (k.2.2.1 ((h.2.2.2.2 s k.1.1 q).symm.trans k.2.2.2.1)).elim

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_restrict {f : RegularPath X} {a b u v t : ℝ} {x e : X}
    (h : First f a b x e t) (au : a ≤ u) (ut : u < t) (tv : t < v) :
    First f u v x e t := by
  have ax : f.val u=x := by
    rcases au.eq_or_lt with rfl|h'
    · exact h.2.1
    · exact h.2.2.2.2 u h' ut
  exact ⟨⟨ut,tv⟩,ax,h.2.2.1,h.2.2.2.1,fun s hs st=>h.2.2.2.2 s (au.trans_lt hs) st⟩

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_shift {f : RegularPath X} {a h t : ℝ} {x e : X} :
    First (timeShift a f) 0 h x e t↔First f a (a+h) x e (a+t) := by
  unfold First
  change ((0<t ∧ t<h) ∧ f.val (0+a)=x ∧ x≠e ∧ f.val (t+a)=e ∧
    ∀ s,0<s→s<t→f.val (s+a)=x)↔_
  simp only [zero_add,add_comm t a]
  constructor
  · rintro ⟨⟨h0,h1⟩,q,ne,r,pre⟩
    refine ⟨⟨by linarith,by linarith⟩,q,ne,r,?_⟩
    intro s as' st
    simpa using pre (s-a) (by linarith) (by linarith)
  · rintro ⟨⟨h0,h1⟩,q,ne,r,pre⟩
    exact ⟨⟨by linarith,by linarith⟩,q,ne,r,fun s hs st=>pre (s+a) (by linarith) (by linarith)⟩

open scoped Classical in
omit [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
omit [DecidableEq X] in
theorem first_exists_mismatch {f : RegularPath X} {a b : ℝ} {x : X} (ax : f.val a = x)
    (h : ∃ s ∈ Ioo a b, f.val s ≠ x) : ∃ t e,First f a b x e t := by
  classical
  let S := {s : ℝ | s∈Ioo a b ∧ f.val s≠x}
  have ne : S.Nonempty := h
  have lb : BddBelow S := ⟨a,fun s hs=>hs.1.1.le⟩
  let t := sInf S
  obtain ⟨c,ac,hc⟩ := (f.property a).1
  have ce : c≤t := le_csInf ne fun s hs=>le_of_not_gt (fun q=>hs.2 ((hc s hs.1.1.le q).trans ax))
  have at' : a<t := ac.trans_le ce
  obtain ⟨u,hu⟩ := h
  have tb : t<b := (csInf_le lb hu).trans_lt hu.1.2
  obtain ⟨v,tv,hv⟩ := (f.property t).1
  have hx : f.val t≠x := by
    intro p
    obtain ⟨s,hs,sv⟩ := exists_lt_of_csInf_lt ne tv
    exact hs.2 ((hv s (csInf_le lb hs) sv).trans p)
  have pre (s : ℝ) (as' : a<s) (st : s<t) : f.val s=x := by
    by_contra z
    exact st.not_ge (csInf_le lb (show s∈S from ⟨⟨as',st.trans tb⟩,z⟩))
  exact ⟨t,f.val t,⟨at',tb⟩,ax,Ne.symm hx,rfl,pre⟩

open scoped Classical in
omit [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem first_hits_movie (f : RegularPath X) {T t : ℝ} {x e : X}
    (h : First f 0 T x e t) :
    firstTick T x (emitted (atMicro x) T (seed x) f)=t ∧ f∈firstDirected T x e := by
  let m:=emitted (atMicro x) T (seed x) f
  have hs : 0<t := h.1.1
  have st : t<T := h.1.2
  obtain ⟨b,tb,hb⟩ := (f.property t).1
  have before (q : ℝ) (q0 : 0<q) (qt : q<t) : wholeView T x m q=(false,x) := by
    simp [wholeView,m,emitted,ray,observeReg,flagged,atMicro,seed,h.2.2.2.2 q q0 qt,q0.le,(qt.trans
      st).le]
  have after (q : ℝ) (qt : t<q) (qb : q<min T b) : wholeView T x m q=(true,e) := by
    have le : q≤T := (lt_min_iff.mp qb).1.le
    have z := (hb q qt.le (lt_min_iff.mp qb).2).trans h.2.2.2.1
    simp [wholeView,m,emitted,ray,observeReg,flagged,atMicro,seed,z,h.2.2.1.symm,(hs.trans
      qt).le,le]
  have tick : firstTick T x m=t := by
    unfold firstTick
    rw [sought_one]
    have eq := seek_step (m:=fun q=>(wholeView T x m q).1) (R:=T) (a:=0) (d:=t) (e:=min T
      b) (b:=true)
      (hs.trans st).le le_rfl hs (lt_min st tb)
      (fun q hq ht=>by simp [before q hq ht]) (fun q hq ht=>by simp [after q hq ht])
    simpa [min_eq_right (hs.trans st).le,min_eq_right st.le] using eq
  have germ : rightGerm (wholeView T x m) t (true,e) := by
    obtain ⟨z,tz,zb⟩ := exists_rat_btwn (lt_min st tb)
    exact ⟨z,tz,fun q tq qz=>after q tq ((by exact_mod_cast qz : (q:ℝ)<z).trans zb)⟩
  refine ⟨tick,?_,h.2.1⟩
  change firstTick T x m<T ∧ firstTick T x m∈univ ∧ _
  rw [tick]
  exact ⟨st,mem_univ _,germ⟩

open scoped Classical in
omit [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem movie_first_literal (f : RegularPath X) (T : ℝ) (hT : 0 < T) (x e : X) :
    f∈firstDirected T x e↔∃ t,First f 0 T x e t := by
  constructor
  · rintro ⟨hit,ax⟩
    let m:=emitted (atMicro x) T (seed x) f
    let s:=firstTick T x m
    change s<T ∧ s∈univ ∧ rightGerm (wholeView T x m) s (true,e) at hit
    have s0 : 0≤s := by
      unfold s firstTick
      rw [sought_one]
      exact seek_floor _ _ hT.le _ _
    obtain ⟨b,sb,hg⟩ := hit.2.2
    obtain ⟨q,sq,qt⟩ := exists_rat_btwn (lt_min hit.1 sb)
    have hqt := (lt_min_iff.mp qt).1
    have q0 := s0.trans_lt sq
    have val := hg q sq (by exact_mod_cast (lt_min_iff.mp qt).2)
    have mis : f.val (q:ℝ)≠x := by
      intro z
      simp [wholeView,m,emitted,ray,observeReg,flagged,atMicro,seed,q0.le,hqt.le,z] at val
    obtain ⟨u,j,hu⟩ := first_exists_mismatch (show f.val 0=x from ax) ⟨q,⟨q0,hqt⟩,mis⟩
    obtain ⟨tk,he⟩ := first_hits_movie f hu
    have hv : rightGerm (wholeView T x m) s (true,j) := he.1.2.2
    have eq : e=j := congrArg Prod.snd (right_unique hit.2.2 hv)
    exact ⟨u,eq.symm ▸ hu⟩
  · rintro ⟨t,ht⟩
    exact (first_hits_movie f ht).2

end
end U12B176
