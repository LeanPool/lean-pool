/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B229.ClockSplice

/-! Exact shrinking local windows are neither fixed-endpoint
observational cylinders nor an artificially stronger metric. -/

@[expose] public section
namespace U12B229
open Set Filter A62U12.Path U12B176 U12B206
open scoped Topology
noncomputable section




open scoped Classical in
/-- Films matching the reference film on the interval after an order-preserving time change
everywhere smaller than the tolerance. -/
def windowMatch (f : Film) (a b ε : ℝ) : Set Film :=
  {g | ∃ c : Icc a b ≃o Icc a b,∀ s : Icc a b, |(c s:ℝ)-(s:ℝ)|<ε ∧ g.val (c s)=f.val s}

open scoped Classical in
theorem clock_small_on_window {f : Film} {A B η : ℝ} (AB : A ≤ B) (ηp : 0 < η) :
    ∃ δ>0,∀ g c,clockSize f g c<δ→
      ∀ t∈Icc A B, |c t-t|<η ∧ g.val (c t)=f.val t := by
  let F (x : ℝ) := min (weight x/2) (min (χ (x+η)-χ x) (χ x-χ (x-η)))
  have Fc : Continuous F := by
    unfold F weight
    fun_prop
  obtain ⟨z,zm,zmin⟩:=isCompact_Icc.exists_isMinOn ⟨A,left_mem_Icc.mpr AB⟩ Fc.continuousOn
  refine ⟨F z,lt_min (div_pos (weight_pos z) (by norm_num)) (lt_min ?_ ?_),?_⟩
  · exact sub_pos.mpr (Real.arctan_strictMono (by linarith))
  · exact sub_pos.mpr (Real.arctan_strictMono (by linarith))
  · intro g c hc t tm
    have zm' : F z≤F t := zmin tm
    have L : F z≤χ t-χ (t-η) := zm'.trans ((min_le_right ..).trans (min_le_right ..))
    have R : F z≤χ (t+η)-χ t := zm'.trans ((min_le_right ..).trans (min_le_left ..))
    have W : 2*F z≤weight t := by have := zm'.trans (min_le_left (weight t/2) _); linarith
    have C := (le_max_left |χ (c t)-χ t| |shade g (c t)-shade f t|).trans_lt
      ((le_clockSize f g c t).trans_lt hc)
    refine ⟨abs_lt.mpr ⟨?_,?_⟩,distance_clock_color hc W⟩
    · have q : t-η<c t := Real.arctan_strictMono.lt_iff_lt.mp (by linarith [(abs_lt.mp C).1])
      linarith
    · have q : c t<t+η := Real.arctan_strictMono.lt_iff_lt.mp (by linarith [(abs_lt.mp C).2])
      linarith

open scoped Classical in
theorem endpoint_collars (f : Film) {a b ε : ℝ} (ab : a < b) (ep : 0 < ε)
    (ha : f ∉ breakAt a) (hb : f ∉ breakAt b) :
    ∃ η>0, 2*η<ε ∧ 2*η<b-a ∧
      (∀ x∈Icc (a-η) (a+η),f.val x=f.val a) ∧
      (∀ x∈Icc (b-η) (b+η),f.val x=f.val b) := by
  obtain ⟨l,u,⟨la,au⟩,fa⟩:=const_at_without_break f a ha
  obtain ⟨v,w,⟨vb,bw⟩,fb⟩:=const_at_without_break f b hb
  let o := min (min (a-l) (u-a)) (min (b-v) (w-b))
  let η := min (min (ε/4) ((b-a)/4)) (o/2)
  have op : 0<o := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have dp : 0<η := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have A : η≤ε/4 := (min_le_left ..).trans (min_le_left ..)
  have B : η≤(b-a)/4 := (min_le_left ..).trans (min_le_right ..)
  have H : η≤o/2 := min_le_right ..
  have dl : o≤a-l := (min_le_left ..).trans (min_le_left ..)
  have du : o≤u-a := (min_le_left ..).trans (min_le_right ..)
  have dv : o≤b-v := (min_le_right ..).trans (min_le_left ..)
  have dw : o≤w-b := (min_le_right ..).trans (min_le_right ..)
  refine ⟨η,dp,by linarith,by linarith,fun x hx=>fa x ⟨?_,?_⟩,fun x hx=>fb x ⟨?_,?_⟩⟩ <;>
    obtain ⟨p,q⟩:=hx <;> linarith

open scoped Classical in
theorem metric_to_window {f : Film} {a b ε : ℝ} (ab : a < b) (ep : 0 < ε)
    (ha : f ∉ breakAt a) (hb : f ∉ breakAt b) :
    ∃ δ>0,∀ g,nativeDist f g<δ→g∈windowMatch f a b ε := by
  obtain ⟨η,ηp,ηe,ηs,fa,fb⟩:=endpoint_collars f ab ep ha hb
  let u:=a+η
  let v:=b-η
  have au : a<u := by dsimp [u];linarith
  have uv : u<v := by dsimp [u,v];linarith
  have vb : v<b := by dsimp [v];linarith
  have H : a-η≤b+η := by linarith
  obtain ⟨δ,δp,small⟩:=clock_small_on_window (f:=f) H ηp
  refine ⟨δ,δp,fun g h=>?_⟩
  obtain ⟨c,hc⟩:=exists_good_clock h
  have Hc := small g c hc
  have au' : a<c u := by
    obtain ⟨hh,_⟩:=Hc u ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩
    dsimp [u] at hh
    linarith [(abs_lt.mp hh).1]
  have vb' : c v<b := by
    obtain ⟨hh,_⟩:=Hc v ⟨by dsimp [v];linarith,by dsimp [v];linarith⟩
    dsimp [v] at hh
    linarith [(abs_lt.mp hh).2]
  have ca : c (a-η)<a := by
    have h := (abs_lt.mp (Hc (a-η) ⟨le_rfl,H⟩).1).2
    linarith
  have cb : b<c (b+η) := by
    have h := (abs_lt.mp (Hc (b+η) ⟨H,le_rfl⟩).1).1
    linarith
  let F (s : Icc u v) : ℝ := c s
  let L := (c u-a)/(u-a)
  let R := (b-c v)/(b-v)
  let q := splice uv.le F L R
  have Lp : 0<L := div_pos (sub_pos.mpr au') (sub_pos.mpr au)
  have Rp : 0<R := div_pos (sub_pos.mpr vb') (sub_pos.mpr vb)
  have qm : StrictMono q := splice_strict uv.le (fun _ _ h=>c.strictMono h) Lp Rp
  have qC : Continuous q := splice_continuous uv.le (c.continuous.comp continuous_subtypeVal) L R
  have qa : q a=a := by
    rw [show q a=c u+L*(a-u) from splice_left uv.le F L R au.le]
    dsimp [L]
    field_simp [sub_ne_zero.mpr au.ne']
    ring
  have qb : q b=b := by
    rw [show q b=c v+R*(b-v) from splice_right uv.le F L R vb.le]
    dsimp [R]
    field_simp [sub_ne_zero.mpr vb.ne']
    ring
  obtain ⟨d,hd⟩:=restrictClock qm qC ab.le qa qb
  have qu : q u=c u := splice_inside uv.le F L R ⟨le_rfl,uv.le⟩
  have qv : q v=c v := splice_inside uv.le F L R ⟨uv.le,le_rfl⟩
  refine ⟨d,fun s=>?_⟩
  rw [hd s]
  by_cases su : (s:ℝ)≤u
  · have l : a≤q s := qa.ge.trans (qm.monotone s.property.1)
    have w : q s≤c u := (qm.monotone su).trans qu.le
    have act : c.symm (q s)∈Icc (a-η) (a+η) :=
      ⟨(c.le_symm_apply).mpr (ca.le.trans l),(c.symm_apply_le).mpr w⟩
    have act' : c.symm (q s)∈Icc (a-η) (b+η) := ⟨act.1,act.2.trans (by linarith)⟩
    have hx := (Hc (c.symm (q s)) act').2
    rw [c.apply_symm_apply] at hx
    refine ⟨abs_lt.mpr ⟨?_,?_⟩,
      (hx.trans (fa _ act)).trans (fa s ⟨by linarith [s.property.1],su⟩).symm⟩
    · dsimp [u] at su
      linarith
    · have Hcu := (abs_lt.mp (Hc u ⟨by dsimp [u];linarith,by dsimp [u];linarith⟩).1).2
      dsimp [u] at Hcu
      linarith [s.property.1]
  · by_cases vs : v≤(s:ℝ)
    · have w : c v≤q s := qv.ge.trans (qm.monotone vs)
      have l : q s≤b := (qm.monotone s.property.2).trans qb.le
      have act : c.symm (q s)∈Icc (b-η) (b+η) :=
        ⟨(c.le_symm_apply).mpr w,(c.symm_apply_le).mpr (l.trans cb.le)⟩
      have act' : c.symm (q s)∈Icc (a-η) (b+η) := ⟨(by linarith : a-η≤b-η).trans act.1,act.2⟩
      have hx := (Hc (c.symm (q s)) act').2
      rw [c.apply_symm_apply] at hx
      refine ⟨abs_lt.mpr ⟨?_,?_⟩,
        (hx.trans (fb _ act)).trans (fb s ⟨vs,by linarith [s.property.2]⟩).symm⟩
      · have Hcv := (abs_lt.mp (Hc v ⟨by dsimp [v];linarith,by dsimp [v];linarith⟩).1).1
        dsimp [v] at Hcv
        linarith [s.property.2]
      · dsimp [v] at vs
        linarith
    · have M : (s:ℝ)∈Icc u v := ⟨le_of_not_ge su,le_of_not_ge vs⟩
      rw [show q s=c s from splice_inside uv.le F L R M]
      obtain ⟨d,A⟩:=Hc s ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
      exact ⟨d.trans (by linarith),A⟩

end
end U12B229
