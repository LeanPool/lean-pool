/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B206.TargetRate
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The local J1 time-change mechanism for finite words: continuity
requires only the target's continuity at the observed fixed instants.
Their boundary sets have zero probability for every stationary target,
without any expected jump count for this first limit. -/

@[expose] public section
namespace U12B206
open Set Filter MeasureTheory A62U12.Path U12B176
open scoped Topology ENNReal
noncomputable section



open scoped Classical in
/-- Films with a jump at the specified real time, in either direction. -/
def breakAt (t : ℝ) : Set Film := {f | ∃ x e,Jump f x e t}

open scoped Classical in
theorem const_at_without_break (f : Film) (t : ℝ) (no : f ∉ breakAt t) :
    ∃ a b,t∈Ioo a b ∧ ∀ s∈Ioo a b,f.val s=f.val t := by
  obtain ⟨⟨b,tb,hb⟩,a,at',x,hx⟩:=f.property t
  have eq : x=f.val t := by
    by_contra h
    exact no ⟨x,f.val t,h,rfl,a,at',hx⟩
  refine ⟨a,b,⟨at',tb⟩,?_⟩
  intro s hs
  rcases lt_or_ge s t with st|ts
  · exact (hx s hs.1 st).trans eq
  · exact hb s ts hs.2

open scoped Classical in
theorem constant_neighborhood_no_break (f : Film) {a b s : ℝ} (hs : s ∈ Ioo a b)
    (val : Bool) (hf : ∀ t ∈ Ioo a b, f.val t = val) : f∉breakAt s := by
  rintro ⟨x,e,ne,se,l,ls,left⟩
  let v := (max a l+s)/2
  have ls' : max a l<s := max_lt hs.1 ls
  have ml : max a l<v := by dsimp [v];linarith
  have vs : v<s := by dsimp [v];linarith
  have ee : e=val := se.symm.trans (hf s hs)
  exact ne (((left v ((le_max_right ..).trans_lt ml) vs).symm.trans
    (hf v ⟨(le_max_left ..).trans_lt ml,vs.trans hs.2⟩)).trans ee.symm)

open scoped Classical in
theorem break_evaluations (t : ℝ) (f : Film) :
    f∈breakAt t ↔ ∀ᶠ n in atTop,f.val (approaching t n)≠f.val t := by
  obtain ⟨_,l,lt,x,left⟩ := f.property t
  have ev := (approaching_lim t).eventually (Ioi_mem_nhds lt)
  constructor
  · rintro ⟨y,e,ne,fe,a,at',pre⟩
    filter_upwards [(approaching_lim t).eventually (Ioi_mem_nhds at')] with n hn
    rwa [pre _ hn (approaching_lt _ _),fe]
  · intro h
    have nn : x≠f.val t := by
      obtain ⟨n,hn,he⟩ := (ev.and h).exists
      simpa only [left _ hn (approaching_lt _ _)] using he
    exact ⟨x,f.val t,nn,rfl,l,lt,left⟩

open scoped Classical in
theorem break_measurable (t : ℝ) : MeasurableSet (breakAt t) := by
  let E (n : ℕ) := {f : Film | f.val (approaching t n)≠f.val t}
  have eq : breakAt t=⋃ N : ℕ,⋂ n : ℕ, ⋂ (_ : N≤n),E n := by
    ext f
    rw [break_evaluations,eventually_atTop]
    simp [E]
  rw [eq]
  refine MeasurableSet.iUnion (fun _=>MeasurableSet.iInter (fun n=>MeasurableSet.iInter
    (fun _=>?_)))
  exact (measurableSet_eq_fun ((measurable_pi_apply (approaching t n)).comp measurable_subtypeVal)
    ((measurable_pi_apply t).comp measurable_subtypeVal)).compl

open scoped Classical in
theorem break_shift (a t : ℝ) :
    (timeShift a)⁻¹' breakAt t=breakAt (t+a) := by
  ext f
  constructor
  · rintro ⟨x,e,ne,fe,l,lt,pre⟩
    exact ⟨x,e,ne,fe,l+a,by linarith,fun s hs st=>by
      have p:=pre (s-a) (by linarith) (by linarith)
      change f.val (s-a+a)=x at p
      simpa only [sub_add_cancel] using p⟩
  · rintro ⟨x,e,ne,fe,l,lt,pre⟩
    exact ⟨x,e,ne,fe,l-a,by linarith,fun s hs st=>pre (s+a) (by linarith) (by linarith)⟩

open scoped Classical in
/-- No deterministic jump probability just from stationarity and local
finiteness, even when the unconditioned expected count is not given. -/
theorem stationary_no_fixed_break (P : Measure Film) [IsFiniteMeasure P]
    (stat : lineStationary P) (t : ℝ) : P (breakAt t)=0 := by
  let ts (n : ℕ) := (1:ℝ)/(n+1)
  let hitN (n : ℕ) := (breakAt (ts n)).indicator (fun _ : Film=>(1:ℝ))
  have point (f : Film) : ∀ᶠ n in atTop,f∉breakAt (ts n) := by
    have tsinj : Function.Injective ts := by
      intro n m h
      dsimp [ts] at h
      rw [one_div,one_div,inv_inj] at h
      exact_mod_cast add_right_cancel h
    have fin := (allJumps_finite f 0 1).preimage tsinj.injOn
    apply (eventually_atTop.mpr ?_)
    obtain ⟨N,hN⟩:=fin.bddAbove
    refine ⟨N+1,fun n hn h=>?_⟩
    obtain ⟨x,e,hj⟩ := h
    have mem : ts n∈allJumps f 0 1 := ⟨⟨by dsimp [ts]; positivity,by
      dsimp [ts]
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)⟩,x,e,hj⟩
    have le : n≤N := hN mem
    omega
  have lim : Tendsto (fun n=>∫ f,hitN n f ∂P) atTop (𝓝 (∫ _ : Film,(0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ))
      (fun n=>(measurable_const.indicator (break_measurable (ts n))).aestronglyMeasurable)
      (integrable_const 1)
    · intro n
      exact Eventually.of_forall fun f=>by by_cases h : f∈breakAt (ts n) <;> simp [h]
    · exact Eventually.of_forall fun f=>Tendsto.congr'
        ((point f).mono (fun n hn=>by simp [hn])) tendsto_const_nhds
  have eq (n : ℕ) : ∫ f,hitN n f ∂P=P.real (breakAt t) := by
    dsimp only [hitN]
    rw [integral_indicator_const (1:ℝ) (break_measurable _),smul_eq_mul,mul_one]
    have e := (stat (ts n-t)).measureReal_preimage (break_measurable t).nullMeasurableSet
    rwa [break_shift,show t+(ts n-t)=ts n by ring] at e
  simp only [eq,integral_zero] at lim
  have z := tendsto_nhds_unique tendsto_const_nhds lim
  by_contra ne
  have pp := ENNReal.toReal_pos ne (measure_ne_top P (breakAt t))
  exact pp.ne' z

open scoped Classical in
/-- The standard exact discrete-color local J1 neighborhood condition:
on a compact window whose endpoints are continuity times of the
center path, an increasing clock matches the colors exactly when
the spatial tolerance is below the discrete color gap. The topology
and this chart condition are given explicitly so no unsupported
identification with product/evaluation topology is made. -/
def LocalClockChart (τ : TopologicalSpace Film) : Prop :=
  let _ : TopologicalSpace Film := τ
  ∀ (f : Film) (a b ε : ℝ), a<b → 0<ε → f∉breakAt a → f∉breakAt b →
    {g : Film | ∃ clock : Icc a b ≃o Icc a b,
      ∀ s : Icc a b, |(clock s:ℝ)-(s:ℝ)|<ε ∧ g.val (clock s)=f.val s}∈𝓝 f

open scoped Classical in
theorem eval_locally_constant {τ : TopologicalSpace Film} (chart : LocalClockChart τ) (f : Film)
    (t : ℝ) (no : f ∉ breakAt t) :
    let _ : TopologicalSpace Film := τ
    ∀ᶠ g in 𝓝 f, g.val t = f.val t := by
  let _ : TopologicalSpace Film := τ
  obtain ⟨a,b,⟨at',tb⟩,hf⟩:=const_at_without_break f t no
  let u := (a+t)/2
  let v := (t+b)/2
  have au : a<u := by dsimp [u];linarith
  have ut : u<t := by dsimp [u];linarith
  have tv : t<v := by dsimp [v];linarith
  have vb : v<b := by dsimp [v];linarith
  have D : ∀ᶠ g in 𝓝 f,∃ clock : Icc u v ≃o Icc u v,
      ∀ s : Icc u v, |(clock s:ℝ)-(s:ℝ)|<1 ∧ g.val (clock s)=f.val s :=
    chart f u v 1 (ut.trans tv) zero_lt_one
      (constant_neighborhood_no_break f ⟨au,ut.trans tb⟩ _ hf)
      (constant_neighborhood_no_break f ⟨at'.trans tv,vb⟩ _ hf)
  refine D.mono ?_
  rintro g ⟨clock,hclock⟩
  let s : Icc u v := clock.symm ⟨t,ut.le,tv.le⟩
  have es : clock s=⟨t,ut.le,tv.le⟩ := clock.apply_symm_apply _
  have m := (hclock s).2
  rw [es] at m
  exact m.trans (hf s ⟨au.trans_le s.property.1,s.property.2.trans_lt vb⟩)

/-- Weak convergence of probability measures in the supplied film topology, not the
default function-space topology. The latter need not furnish a local clock chart. -/
abbrev LocalFilmWeak (τ : TopologicalSpace Film) [@OpensMeasurableSpace Film τ inferInstance]
    (Pₙ : ℕ → ProbabilityMeasure Film) (P : ProbabilityMeasure Film) : Prop :=
  let _ : TopologicalSpace Film := τ
  Tendsto Pₙ atTop (𝓝 P)

open scoped Classical in
theorem grid_words_from_localWeak
    {τ : TopologicalSpace Film} [@OpensMeasurableSpace Film τ inferInstance]
    [@HasOuterApproxClosed Film τ]
    (chart : LocalClockChart τ) (Pₙ : ℕ → ProbabilityMeasure Film) (P : ProbabilityMeasure Film)
    (weak : LocalFilmWeak τ Pₙ P) (st : lineStationary P) (h : ℝ) :
    WordConverges (fun n=>(Pₙ n : Measure Film).map (sample h)) ((P : Measure Film).map
      (sample h)) := by
  let _ : TopologicalSpace Film := τ
  intro A a
  let E : Set Film := {f | ∀ j : A,f.val ((j:ℝ)*h)=a j}
  have raw : MeasurableSet {x : GridWord | ∀ j : A,x j=a j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j=>
      measurableSet_eq_fun (measurable_pi_apply (j:ℤ)) measurable_const)
  have frontier_bound : frontier E⊆⋃ j : A,breakAt ((j:ℝ)*h) := by
    intro f hf
    by_contra no
    have all (j : A) : f∉breakAt ((j:ℝ)*h) := fun hj=>no (mem_iUnion.mpr ⟨j,hj⟩)
    have hd : ∀ᶠ g in 𝓝 f,∀ j : A,g.val ((j:ℝ)*h)=f.val ((j:ℝ)*h) :=
      Filter.eventually_all.mpr fun j=>eval_locally_constant chart f _ (all j)
    by_cases he : f∈E
    · exact hf.2 (mem_interior_iff_mem_nhds.mpr
        (hd.mono fun g hg j=>(hg j).trans (he j)))
    · have hc : Eᶜ∈𝓝 f := hd.mono fun g hg hge=>he (fun j=>(hg j).symm.trans (hge j))
      have hh : f∈interior Eᶜ := mem_interior_iff_mem_nhds.mpr hc
      rw [interior_compl] at hh
      exact hh hf.1
  have z : (P : Measure Film) (frontier E)=0 :=
    measure_mono_null frontier_bound (measure_iUnion_null fun j=>stationary_no_fixed_break P st _)
  have L := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak z
  have R := (ENNReal.tendsto_toReal (measure_ne_top (P : Measure Film) E)).comp L
  have read (Q : Measure Film) :
      finiteWordLaw (Q.map (sample h)) A a=(Q E).toReal := by
    unfold finiteWordLaw Measure.real
    rw [Measure.map_apply (sample_measurable h) raw]
    rfl
  simpa only [read,Function.comp_def] using R

open scoped Classical in
/-- Fixed-step part of the original robustness proof, on the actual
two-sided sampled laws and their observable oriented crossing rates. -/
theorem fixed_grid_localWeak_transfer
    {τ : TopologicalSpace Film} [@OpensMeasurableSpace Film τ inferInstance]
    [@HasOuterApproxClosed Film τ]
    (chart : LocalClockChart τ) (Pₙ : ℕ → ProbabilityMeasure Film) (P : ProbabilityMeasure Film)
    (weak : LocalFilmWeak τ Pₙ P) (stₙ : ∀ n, lineStationary (Pₙ n)) (st : lineStationary P)
    (h : ℝ) (pos : 0 < ((P : Measure Film).map (sample h)).real ingress) (l r : ℕ) :
    let Wₙ := fun n=>(Pₙ n : Measure Film).map (sample h)
    let W := (P : Measure Film).map (sample h)
    Tendsto (fun n=>(Wₙ n).real ingress/h) atTop (𝓝 (W.real ingress/h)) ∧
    Tendsto (fun n=>∑' v,|palmAtom (Wₙ n) l r v-palmAtom W l r v|) atTop (𝓝 0) := by
  dsimp only
  have wc := grid_words_from_localWeak chart Pₙ P weak st h
  exact ⟨(crossing_from_words _ _ wc).div_const h,
    fixed_grid_palm_l1 _ _ (fun n=>grid_stationary_of_line _ (stₙ n) h)
      (grid_stationary_of_line _ st h) wc pos l r⟩

end
end U12B206
