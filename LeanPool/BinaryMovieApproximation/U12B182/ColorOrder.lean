/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B182.Transport

/-! Actual crossings alternate on each regular two-color movie;
stationary recurrence gives both inverse native nearest crossings. -/

@[expose] public section
namespace U12B182
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 Set MeasureTheory Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Apply a Boolean coloring to a regular hidden path, preserving regularity. -/
def colorFilm (d : X → Bool) (f : RegularPath X) : RegularPath Bool := by
  refine ⟨fun t=>d (f.val t),?_⟩
  intro t
  obtain ⟨⟨b,tb,r⟩,a,at',x,l⟩:=f.property t
  exact ⟨⟨b,tb,fun s hs bs=>congrArg d (r s hs bs)⟩,
    a,at',d x,fun s as' st=>congrArg d (l s as' st)⟩

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem color_ingress (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    Jump (colorFilm d f) false true t ↔ ingress d f t := by
  constructor
  · rintro ⟨_,out,l,lt,pre⟩
    obtain ⟨_,a,at',x,silent⟩:=f.property t
    let v := (max l a+t)/2
    have z := max_lt lt at'
    have vt : v<t := by dsimp [v];linarith
    have lv : l<v := by have j:=le_max_left l a;dsimp [v];linarith
    have av : a<v := by have j:=le_max_right l a;dsimp [v];linarith
    have dx : d x=false := by rw [←silent v av vt]; exact pre v lv vt
    have out' : d (f.val t)=true := out
    refine ⟨x,f.val t,dx,out',?_⟩
    refine ⟨fun eq=>?_ ,rfl,a,at',silent⟩
    rw [eq,out'] at dx
    contradiction
  · rintro ⟨x,e,hx,he,_,fe,l,lt,q⟩
    refine ⟨by decide,?_ ,l,lt,?_⟩
    · exact (congrArg d fe).trans he
    · exact fun s ls st=>(congrArg d (q s ls st)).trans hx

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_of_color_change [Finite X] (d : X → Bool) (f : RegularPath X) {a b : ℝ} (ab : a < b)
    (ha : d (f.val a) = false) (hb : d (f.val b) = true) :
    ∃ s∈Ioc a b,ingress d f s := by
  let : Fintype X := Fintype.ofFinite X
  let g := colorFilm d f
  have notSame : g.val b≠false := by change d (f.val b)≠false;rw [hb];decide
  obtain ⟨s,e,first⟩:=first_exists_mismatch (f:=g) (b:=b+1) ha
    ⟨b,⟨ab,by linarith⟩,notSame⟩
  have le : s≤b := le_of_not_gt (fun h=>notSame (first.2.2.2.2 b ab h))
  have eT : e=true := by
    cases e
    · exact (first.2.2.1 rfl).elim
    · rfl
  subst e
  exact ⟨s,⟨first.1.1,le⟩,(color_ingress d f s).mp (first_is_jump first)⟩

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_right (d : X → Bool) {f : RegularPath X} {t : ℝ} (h : ingress d f t) :
    d (f.val t)=true := ((color_ingress d f t).mpr h).2.1

omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem ingress_left (d : X → Bool) {f : RegularPath X} {t : ℝ} (h : ingress d f t) :
    ∃ a<t,∀ s,a<s→s<t→d (f.val s)=false :=
  ((color_ingress d f t).mpr h).2.2

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem opp_involution (d : X → Bool) : opp (opp d)=d := by funext t;simp [opp]

omit [Fintype X] in
omit [DecidableEq X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem opposite_between [Finite X] (d : X → Bool) {f : RegularPath X} {a b : ℝ} (ab : a < b)
    (pa : ingress d f a) (pb : ingress d f b) :
    ∃ t∈Ioo a b,ingress (opp d) f t := by
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨l,lb,prior⟩:=ingress_left d pb
  let u := (max a l+b)/2
  have mx := max_lt ab lb
  have au : a<u := by have h:=le_max_left a l; dsimp [u];linarith
  have lu : l<u := by have h:=le_max_right a l; dsimp [u];linarith
  have ub : u<b := by dsimp [u];linarith
  obtain ⟨t,win,g⟩:=ingress_of_color_change (opp d) f au (by simp [opp,ingress_right d pa])
    (by simp [opp,prior u lu ub])
  exact ⟨t,⟨win.1,win.2.trans_lt ub⟩,g⟩

/-- Every entrance has a further entrance in both the forward and backward directions. -/
def Bilateral (d : X → Bool) (f : RegularPath X) :=
  ∀ fw t,ingress d f t→ahead d fw f t

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nearest_same_inverse {d : X → Bool} {f : RegularPath X} {t s : ℝ}
    (h : nearest d true f t s) (pt : ingress d f t) :
    nearest d false f s t :=
  ⟨pt,h.2.1,fun u p us tu=>h.2.2 u p tu us⟩

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem nearest_same_reverse {d : X → Bool} {f : RegularPath X} {t s : ℝ}
    (h : nearest d false f t s) (pt : ingress d f t) :
    nearest d true f s t :=
  ⟨pt,h.2.1,fun u p su ut=>h.2.2 u p ut su⟩

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nearest_opp_inverse [Finite X] {d : X → Bool} {f : RegularPath X} {t s : ℝ}
    (h : nearest (opp d) true f t s) (pt : ingress d f t) :
    nearest d false f s t := by
  classical
  let : Fintype X := Fintype.ofFinite X
  refine ⟨pt,h.2.1,?_⟩
  intro u pu us tu
  obtain ⟨v,win,pv⟩:=opposite_between d tu pt pu
  exact h.2.2 v pv win.1 (win.2.trans us)

omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem nearest_opp_reverse [Finite X] {d : X → Bool} {f : RegularPath X} {t s : ℝ}
    (h : nearest d false f s t) (ps : ingress (opp d) f s) :
    nearest (opp d) true f t s := by
  classical
  let : Fintype X := Fintype.ofFinite X
  refine ⟨ps,h.2.1,?_⟩
  intro u pu tu us
  obtain ⟨v,win,pv⟩:=opposite_between (opp d) us pu ps
  exact h.2.2 v (by simpa [opp_involution] using pv) win.2 (tu.trans win.1)

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem native_opp_match (d : X → Bool) (f : RegularPath X) (p : Bilateral d f)
    (q : Bilateral (opp d) f) : MatchLine d (opp d) (hop (opp d) true) (hop d false) f := by
  classical
  constructor
  · intro t pt
    obtain ⟨u,pu,tu⟩:=p true t pt
    obtain ⟨v,win,pv⟩:=opposite_between d tu pt pu
    have k := hop_nearest (opp d) true f t ⟨v,pv,win.1⟩
    exact ⟨k.1,hop_eq d false f (nearest_opp_inverse k pt)⟩
  · intro s ps
    obtain ⟨u,pu,us⟩:=q false s ps
    obtain ⟨v,win,pv⟩:=opposite_between (opp d) us pu ps
    have k := hop_nearest d false f s ⟨v,by simpa [opp_involution] using pv,win.2⟩
    exact ⟨k.1,hop_eq (opp d) true f (nearest_opp_reverse k ps)⟩

omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem native_same_match (d : X → Bool) (f : RegularPath X) (p : Bilateral d f) :
    MatchLine d d (hop d true) (hop d false) f := by
  classical
  constructor
  · intro t h
    have k := hop_nearest d true f t (p true t h)
    exact ⟨k.1,hop_eq d false f (nearest_same_inverse k h)⟩
  · intro t h
    have k := hop_nearest d false f t (p false t h)
    exact ⟨k.1,hop_eq d true f (nearest_same_reverse k h)⟩

end
end U12B182
