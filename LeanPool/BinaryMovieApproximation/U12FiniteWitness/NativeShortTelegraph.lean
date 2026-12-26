/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeTapeLimit

/-! The exact original short-window comparison. Censor only durations of the
marked B color, beyond the observation horizon. The containing visit is
handled by ordinary Palm inversion, not by pretending each marked row has
unit mean. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open Set Filter MeasureTheory
open A62U12.Ideal A62U12.Family A62U12.Mark A62U12.Bridge A62U12.Accuracy
  A62U12.Path A62U12.Palm A62U12.Physical A62U12.Window
open scoped ENNReal NNReal Topology

private def censor (W : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  if (t:ℝ) ≤ W then t else (W+1).toNNReal

private theorem censor_meas (W : ℝ) : Measurable (censor W) :=
  measurable_id.ite (measurableSet_le measurable_coe_nnreal_real measurable_const) measurable_const

private theorem censor_late {W : ℝ} (hW : 0 ≤ W) {t : ℝ≥0} (h : W < (t : ℝ)) :
    W<(censor W t:ℝ) := by
  simp only [censor,ite_eq_right (not_le.mpr h),Real.coe_toNNReal _ (by linarith : 0≤W+1)]
  linarith

private theorem clipped_B (k c hc) (W : ℝ) (short : W ≤ lo c) (x : ZMod 2) :
    (dwell k c hc true x).map (censor W)=expLaw.map (censor W) := by
  let : IsProbabilityMeasure (dwell k c hc true x) :=
    A62U12.Ideal.instIsProbabilityMeasureNNRealDwell k c hc true x
  ext E mE
  rw [Measure.map_apply (censor_meas W) mE,Measure.map_apply (censor_meas W) mE]
  let L : Set ℝ≥0 := {t | (t:ℝ)≤W}
  have mL : MeasurableSet L := measurableSet_le measurable_coe_nnreal_real measurable_const
  have eq (s : Set ℝ≥0) (ms : MeasurableSet s) (le : s⊆L) :
      dwell k c hc true x s=expLaw s :=
    neutral_dwell k c hc x ms (fun _ ht=>Or.inl ((le ht).trans short))
  by_cases H : (W+1).toNNReal∈E
  · have q : censor W ⁻¹' E=(L \ E)ᶜ := by
      ext t;by_cases ht : (t:ℝ)≤W <;> simp [censor,ht,L,H]
    rw [q,measure_compl (mL.diff mE) (measure_ne_top _ _),
      measure_compl (mL.diff mE) (measure_ne_top _ _),measure_univ,measure_univ,
      eq _ (mL.diff mE) sdiff_subset]
  · have q : censor W ⁻¹' E=L∩E := by
      ext t;by_cases ht : (t:ℝ)≤W <;> simp [censor,ht,L,H]
    rw [q,eq _ (mL.inter mE) inter_subset_left]

private def clipSite (W : ℝ) (b : Bool) : ℝ≥0→ℝ≥0 :=
  if b then censor W else id
private theorem clipSite_meas (W : ℝ) (b : Bool) : Measurable (clipSite W b) := by
  cases b <;> simp [clipSite,censor_meas,measurable_id]
private def clipArray (W : ℝ) (v : Holds) : Holds := fun i => clipSite W i.1 (v i)
private theorem clipArray_meas (W : ℝ) : Measurable (clipArray W) :=
  Measurable.of_eval (fun i=>(clipSite_meas W i.1).comp (measurable_pi_apply i))

private theorem clipped_crossing_law (k c hc) (W : ℝ) (short : W ≤ lo c) :
    (indexed k c hc).map (clipArray W)=
      (Measure.infinitePi (fun _ : Ix => expLaw)).map (clipArray W) := by
  classical
  change (indexed k c hc).map (clipArray W)= (Measure.infinitePi (fun _ :
    Ix => expLaw)).map (fun v i => clipSite W i.1 (v i))
  rw [Measure.infinitePi_map_pi _ (fun i : Ix => clipSite_meas W i.1)]
  apply Measure.eq_infinitePi
  intro I E mE
  let D (i : Ix) := if i ∈ I then clipSite W i.1 ⁻¹' E i else univ
  have d (i : Ix) (hi : i ∈ I) : D i = clipSite W i.1 ⁻¹' E i := ite_eq_left hi
  have mD i : MeasurableSet (D i) := by
    by_cases hi : i ∈ I
    · rw [d i hi]
      exact (clipSite_meas _ _) (mE i hi)
    · simp [D, hi]
  have pre : clipArray W ⁻¹' ((I:Set Ix).pi E)=(I:Set Ix).pi D := by
    change (I : Set Ix).pi (fun i => clipSite W i.1 ⁻¹' E i) = _
    exact Set.pi_congr rfl (fun i hi => (d i hi).symm)
  rw [Measure.map_apply (clipArray_meas W) (.pi I.countable_toSet mE),pre,
      indexed_rectangle k c hc I D (fun i _=>mD i)]
  let A := I.filter (fun i=>i.1=false)
  let B := I.filter (fun i=>i.1=true)
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    simp [a] at b
  have cov : A∪B=I := by
    ext i;cases h : i.1 <;> simp [A,B,h]
  have bConst (w : Env k) (i : Ix) (hi : i∈B) : siteLaw k c hc w i (D i)=expLaw (D i) := by
    obtain ⟨b,j⟩ := i
    have e : b=true := (Finset.mem_filter.mp hi).2
    subst b
    have mem : (true, j) ∈ I := (Finset.mem_filter.mp hi).1
    simpa only [siteLaw, Measure.map_apply (censor_meas W) (mE (true, j) mem), d _ mem,
      clipSite, ite_true] using
      congrArg (fun m : Measure ℝ≥0 => m (E (true,j))) (clipped_B k c hc W short (mark k w
        (true,j)))
  have e (w : Env k) : (∏ i ∈ I,siteLaw k c hc w i (D i))=
      (∏ i ∈ A,siteLaw k c hc w i (D i))*(∏ i ∈ B,expLaw (D i)) := by
    rw [←cov,Finset.prod_union ab]
    congr 1;exact Finset.prod_congr rfl (bConst w)
  have mA : Measurable (fun w : Env k => ∏ i ∈ A,siteLaw k c hc w i (D i)) := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_of_countable (fun v : Buffer k => dwell k c hc i.1 (readMark k i.1 v)
      (D i))).comp
      (mark_meas k i)
  have onlyA : colorSites true A=∅ := by
    simp only [colorSites,A,Finset.filter_filter]
    have none : I.filter (fun a : Ix => a.1=false ∧ a.1=true)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i h;have e := (Finset.mem_filter.mp h).2;simp [e.1] at e
    rw [none,Finset.image_empty]
  simp_rw [e]
  rw [lintegral_mul_const _ mA,←indexed_rectangle k c hc A D (fun i _=>mD i),
    low_order_rectangle k c hc A (Or.inl onlyA) D mD,←Finset.prod_union ab,cov]
  exact Finset.prod_congr rfl (fun i hi => by
    rw [d i hi, Measure.map_apply (clipSite_meas W i.1) (mE i hi)])

private def clipBlock (W : ℝ) (b : Bool) (n : ℕ) (v : Block n) : Block n :=
  fun i=>clipSite W (on b (i.val:ℤ)) (v i)
private theorem clipBlock_meas (W : ℝ) (b : Bool) (n : ℕ) : Measurable (clipBlock W b n) :=
  Measurable.of_eval (fun i : Fin (n+1)=>(clipSite_meas W _).comp (measurable_pi_apply i))

private theorem clip_story (W : ℝ) (hW : 0 ≤ W) (b : Bool) (n : ℕ) (v : Block n)
    (s : ℝ) (hs : 0 ≤ s) :
    let p := story b n v s
    let q := story b n (clipBlock W b n v) s
    0≤p.1 ∧ 0≤q.1 ∧ (p.1=q.1 ∨ W<p.1 ∧ W<q.1) ∧
    ∀ t≤W, p.2.2 t=q.2.2 t := by
  induction n with
  | zero =>
    exact ⟨hs,hs,Or.inl rfl,fun _ _=>rfl⟩
  | succ n ih =>
    have cp : Fin.init (clipBlock W b (n+1) v)=clipBlock W b n (Fin.init v) := rfl
    let p := story b n (Fin.init v) s
    let q := story b n (clipBlock W b n (Fin.init v)) s
    let col := on b (n+1:ℕ)
    let d : ℝ≥0 := v (Fin.last (n+1))
    let D := clipSite W col d
    obtain ⟨hp,hq,he,ht⟩ := ih (Fin.init v)
    unfold story
    rw [cp]
    change 0≤p.1+(d:ℝ) ∧ 0≤q.1+(D:ℝ) ∧
      (p.1+(d:ℝ)=q.1+(D:ℝ) ∨ W<p.1+(d:ℝ) ∧ W<q.1+(D:ℝ)) ∧
      ∀ t≤W, (if p.1≤t then col else p.2.2 t)=(if q.1≤t then col else q.2.2 t)
    refine ⟨add_nonneg hp d.val_nonneg,add_nonneg hq D.val_nonneg,?_,?_⟩
    · rcases he with eq|⟨wp,wq⟩
      · by_cases de : (d:ℝ)≤W
        · left
          have dd : D=d := by cases h : col <;> simp [D,clipSite,h,censor,de]
          rw [dd,show p.1=q.1 from eq]
        · by_cases h : col=true
          · right
            have wd : W<(D:ℝ) := by
              simpa [D,clipSite,h] using censor_late hW (lt_of_not_ge de)
            exact ⟨(lt_of_not_ge de).trans_le (le_add_of_nonneg_left hp),wd.trans_le
              (le_add_of_nonneg_left hq)⟩
          · left
            have hc : col=false := Bool.eq_false_iff.mpr h
            have dd : D=d := by simp [D,clipSite,hc]
            rw [dd,show p.1=q.1 from eq]
      · right
        exact ⟨wp.trans_le (le_add_of_nonneg_right d.val_nonneg),
          wq.trans_le (le_add_of_nonneg_right D.val_nonneg)⟩
    · intro t tW
      rcases he with eq|⟨wp,wq⟩
      · rw [show p.1=q.1 from eq]
        split
        · rfl
        · exact ht t tW
      · rw [ite_eq_right (not_le.mpr (tW.trans_lt wp)),ite_eq_right (not_le.mpr (tW.trans_lt wq))]
        exact ht t tW

private theorem clip_reward (W : ℝ) (hW : 0 ≤ W) (b : Bool) (n : ℕ)
    (E : Set (Icc 0 W → Bool)) (v : Block n) (s : ℝ) (hs : 0 ≤ s) :
    reward b n W E (v,s)=reward b n W E (clipBlock W b n v,s) := by
  obtain ⟨_,_,he,paint⟩ := clip_story W hW b n v s hs
  have pe : clip W (story b n v s)=clip W (story b n (clipBlock W b n v) s) := by
    funext t;exact paint t t.property.2
  classical
  change (if (story b n v s).1≤W then 0 else if clip W (story b n v s)∈E then 1 else 0)=
    (if (story b n (clipBlock W b n v) s).1≤W then 0
      else if clip W (story b n (clipBlock W b n v) s)∈E then 1 else 0)
  rw [pe]
  rcases he with eq|⟨l,r⟩
  · rw [eq]
  · rw [ite_eq_right (not_le.mpr l),ite_eq_right (not_le.mpr r)]

private theorem story_late (W : ℝ) (b : Bool) (n : ℕ) (v : Block n) (s : ℝ) (hs : W < s) :
    W<(story b n v s).1 ∧ ∀ t≤W, (story b n v s).2.2 t=b := by
  induction n with
  | zero => exact ⟨hs,fun _ _=>rfl⟩
  | succ n ih =>
    let p := story b n (Fin.init v) s
    obtain ⟨hp, ht⟩ := ih (Fin.init v)
    change W<p.1+(v (Fin.last (n+1)):ℝ) ∧
      ∀ t≤W, (if p.1≤t then on b (n+1:ℕ) else p.2.2 t)=b
    refine ⟨hp.trans_le (le_add_of_nonneg_right (v (Fin.last (n+1))).val_nonneg),?_⟩
    intro t h;rw [ite_eq_right (not_le.mpr (h.trans_lt hp))];exact ht t h

private def flatPay (W : ℝ) (b : Bool) (E : Set (Icc 0 W → Bool)) : ℝ≥0∞ :=
  E.indicator 1 (fun _ => b)

private theorem late_reward (W : ℝ) (b : Bool) (n : ℕ) (E : Set (Icc 0 W → Bool))
    (v : Block n) (s : ℝ) (hs : W < s) :
    reward b n W E (v,s)=flatPay W b E := by
  obtain ⟨h,p⟩ := story_late W b n v s hs
  have eq : clip W (story b n v s)=fun _=>b := by
    funext t;exact p t t.property.2
  classical
  change (if (story b n v s).1≤W then 0 else if clip W (story b n v s)∈E then 1 else 0)=
    (if (fun _=>b)∈E then 1 else 0)
  rw [ite_eq_right (not_le.mpr h),eq]

private def hitPay (W : ℝ) (b : Bool) (n : ℕ) (E : Set (Icc 0 W → Bool)) (v : Block n) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 W, (Iio (v 0:ℝ)).indicator (fun s => reward b n W E (v,s)) s

private theorem hitPay_meas (W : ℝ) (b : Bool) (n : ℕ) {E : Set (Icc 0 W → Bool)}
    (mE : MeasurableSet E) : Measurable (hitPay W b n E) := by
  let F := ({p : Block n×ℝ | p.2<(p.1 0:ℝ)}).indicator (reward b n W E)
  have mF : Measurable F := (reward_meas b n W mE).indicator
    (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp
      ((measurable_pi_apply 0).comp measurable_fst)))
  exact mF.lintegral_prod_right'

private theorem hitPay_clip (W : ℝ) (hW : 0 ≤ W) (b : Bool) (n : ℕ)
    (E : Set (Icc 0 W → Bool)) (v : Block n) :
    hitPay W b n E v=hitPay W b n E (clipBlock W b n v) := by
  apply setLIntegral_congr_fun measurableSet_Ioc;intro s hs
  have H : s≤W := hs.2
  have hs0 : 0≤s := hs.1.le
  have roots : (s<(v 0:ℝ)) ↔ s<((clipBlock W b n v) 0:ℝ) := by
    change s<(v 0:ℝ) ↔ s<(clipSite W (on b ((0:Fin (n+1)).val:ℤ)) (v 0):ℝ)
    have b0 : on b ((0:Fin (n+1)).val:ℤ)=b := by change on b 0=b;cases b <;> decide
    rw [b0]
    cases b
    · rfl
    · change s<(v 0:ℝ) ↔ s<(censor W (v 0):ℝ)
      by_cases hv : (v 0:ℝ)≤W
      · simp [censor,hv]
      · exact iff_of_true (H.trans_lt (lt_of_not_ge hv))
          (H.trans_lt (censor_late hW (lt_of_not_ge hv)))
  simp only [Set.indicator,mem_Iio,←roots,clip_reward W hW b n E v s hs0]

private theorem residual_reward_split (W : ℝ) (hW : 0 ≤ W) (b : Bool) (n : ℕ)
    (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) (v : Block n) :
    integrateResidual (reward b n W E) v=hitPay W b n E v+
      ENNReal.ofReal ((v 0:ℝ)-W)*flatPay W b E := by
  let L := (v 0:ℝ)
  let F := fun s => reward b n W E (v,s)
  have disj : Disjoint (Ioc 0 W ∩ Iio L) (Ioo W L) := by
    apply disjoint_left.mpr;intro x hx hy;exact (not_lt_of_ge hx.1.2) hy.1
  have eq : (Ioc 0 W ∩ Iio L) ∪ Ioo W L=Ioo 0 L := by
    ext x
    change ((0<x ∧ x≤W) ∧ x<L) ∨ W<x ∧ x<L ↔ 0<x ∧ x<L
    constructor
    · rintro (⟨⟨h,_⟩,l⟩|⟨h,l⟩)
      · exact ⟨h,l⟩
      · exact ⟨hW.trans_lt h,l⟩
    · rintro ⟨h,l⟩
      rcases le_or_gt x W with u|u
      · exact Or.inl ⟨⟨h,u⟩,l⟩
      · exact Or.inr ⟨u,l⟩
  change (∫⁻ a in Ioo 0 L,F (L-a))=_
  have mp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) L).restrict_preimage
    (measurableSet_Ioo (a:=0) (b:=L))
  have pre : (fun a=>L-a) ⁻¹' Ioo 0 L=Ioo 0 L := by
    ext a;change (0<L-a ∧ L-a<L) ↔ 0<a ∧ a<L
    constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  change MeasurePreserving (fun a=>L-a) (volume.restrict ((fun a=>L-a) ⁻¹' Ioo 0 L))
    (volume.restrict (Ioo 0 L)) at mp
  rw [pre] at mp
  have mF : Measurable F := (reward_meas b n W mE).comp measurable_prodMk_left
  rw [mp.lintegral_comp mF,←eq,lintegral_union measurableSet_Ioo disj]
  congr 1
  · unfold hitPay
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict
      measurableSet_Iio,inter_comm]
  · have late : (∫⁻ s in Ioo W L,F s)=(∫⁻ _ in Ioo W L,flatPay W b E) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs;exact late_reward W b n E v s hs.1
    rw [late,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,mul_comm]

/-- Reference law of independent exponential lengths indexed by all integers. -/
def independentCross : Measure Lengths := Measure.infinitePi (fun _ : ℤ => expLaw)
private instance : IsProbabilityMeasure independentCross := by
  unfold independentCross
  infer_instance

private theorem center_independent (b : Bool) :
    (Measure.infinitePi (fun _ : Ix => expLaw)).map (center b)=independentCross := by
  classical
  unfold independentCross
  apply Measure.eq_infinitePi
  intro I E mE
  let Q : ℤ↪Ix := ⟨slot b,slot_injective b⟩
  let T (i : Ix) := if h : i∈range Q then E h.choose else univ
  have e (j : ℤ) : T (Q j)=E j := by
    unfold T
    rw [dite_eq_left (mem_range_self j)]
    congr 1;apply Q.injective;exact (mem_range_self j).choose_spec
  have pre : center b ⁻¹' ((I:Set ℤ).pi E)=((I.map Q:Set Ix).pi T) := by
    ext v;constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      rw [e];exact h j hj
    · intro h j hj
      exact (e j) ▸ h (Q j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  have mT : ∀ i ∈ I.map Q, MeasurableSet (T i) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    rw [e]
    exact mE j hj
  rw [Measure.map_apply (center_meas b) (.pi I.countable_toSet mE), pre,
    Measure.infinitePi_pi _ mT, Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _=>congrArg expLaw (e i))

private theorem clipped_blocks (k c hc) (W : ℝ) (short : W ≤ lo c) (b : Bool) (n : ℕ) :
    ((atCross k c hc b).map (first n)).map (clipBlock W b n)=
      (independentCross.map (first n)).map (clipBlock W b n) := by
  rw [atCross,←center_independent b]
  have e : clipBlock W b n ∘ (first n ∘ center b)=
      (first n ∘ center b) ∘ clipArray W := rfl
  rw [Measure.map_map (clipBlock_meas W b n) (first_meas n),
    Measure.map_map (clipBlock_meas W b n) (first_meas n),
    Measure.map_map ((clipBlock_meas W b n).comp (first_meas n)) (center_meas b),
    Measure.map_map ((clipBlock_meas W b n).comp (first_meas n)) (center_meas b)]
  change Measure.map (clipBlock W b n ∘ (first n ∘ center b)) (indexed k c hc) =
    Measure.map (clipBlock W b n ∘ (first n ∘ center b)) (Measure.infinitePi (fun _ : Ix => expLaw))
  rw [e]
  rw [←Measure.map_map ((first_meas n).comp (center_meas b)) (clipArray_meas W),
    ←Measure.map_map ((first_meas n).comp (center_meas b)) (clipArray_meas W),
    clipped_crossing_law k c hc W short]

private theorem independent_marginal (i : ℤ) :
    independentCross.map (fun v=>v i)=expLaw := by
  classical
  ext E mE
  rw [Measure.map_apply (measurable_pi_apply i) mE]
  have eq : (fun v : Lengths=>v i) ⁻¹' E=(({i}:Finset ℤ):Set ℤ).pi (fun _=>E) := by
    ext v;simp
  rw [eq]
  rw [independentCross,Measure.infinitePi_pi _ (fun _ _=>mE),Finset.prod_singleton]

private theorem ordinary_payoff (μ : Measure Lengths) (n : ℕ)
    (H : Block n × ℝ → ℝ≥0∞) (mH : Measurable H) :
    (∫⁻ p,H (first n p.1,(p.1 0:ℝ)-p.2) ∂((μ.prod (volume : Measure ℝ)).restrict inside))=
      ∫⁻ v,integrateResidual H v ∂μ.map (first n) := by
  let U := {p : Block n×ℝ | 0<p.2 ∧ p.2<(p.1 0:ℝ)}
  have mU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp
      ((measurable_pi_apply 0).comp measurable_fst)))
  let G := U.indicator (fun p : Block n×ℝ => H (p.1,(p.1 0:ℝ)-p.2))
  have mG : Measurable G := (mH.comp (measurable_fst.prodMk
    ((measurable_coe_nnreal_real.comp
      ((measurable_pi_apply 0).comp measurable_fst)).sub measurable_snd))).indicator mU
  have eg (v : Block n) : (∫⁻ a,G (v,a))=integrateResidual H v := by
    change (∫⁻ a,(Ioo 0 (v 0:ℝ)).indicator (fun z => H (v,(v 0:ℝ)-z)) a)=_
    rw [lintegral_indicator measurableSet_Ioo];rfl
  rw [←lintegral_indicator inside_meas]
  change (∫⁻ p,G (first n p.1,p.2) ∂(μ.prod volume))=_
  rw [lintegral_prod (fun p : Lengths×ℝ=>G (first n p.1,p.2))
    ((mG.comp (((first_meas n).comp measurable_fst).prodMk measurable_snd)).aemeasurable)]
  simp_rw [←eg]
  rw [lintegral_map mG.lintegral_prod_right' (first_meas n)]

private theorem capped_telegraph_match (k c hc) (W : ℝ) (hW : 0 ≤ W) (short : W ≤ lo c)
    (b : Bool) (n : ℕ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    (∫⁻ p,reward b n W E (first n p.1,(p.1 0:ℝ)-p.2) ∂ordinary k c hc b)=
      ∫⁻ p,reward b n W E (first n p.1,(p.1 0:ℝ)-p.2)
      ∂((independentCross.prod (volume : Measure ℝ)).restrict inside) := by
  unfold ordinary
  rw [ordinary_payoff _ n _ (reward_meas b n W mE),ordinary_payoff _ n _ (reward_meas b n W mE)]
  simp_rw [residual_reward_split W hW b n E mE]
  let G (t : ℝ≥0) := ENNReal.ofReal ((t:ℝ)-W)*flatPay W b E
  have mG : Measurable G := by unfold G;fun_prop
  change (∫⁻ v,hitPay W b n E v+G (v 0) ∂(atCross k c hc b).map (first n)) =
    ∫⁻ v,hitPay W b n E v+G (v 0) ∂independentCross.map (first n)
  have mTail : Measurable (fun v : Block n => G (v 0)) := mG.comp (measurable_pi_apply 0)
  rw [lintegral_add_right _ mTail,lintegral_add_right _ mTail]
  congr 1
  · have cp (v : Block n) : hitPay W b n E v=hitPay W b n E (clipBlock W b n v) :=
      hitPay_clip W hW b n E v
    calc
      _ = ∫⁻ v,hitPay W b n E (clipBlock W b n v) ∂(atCross k c hc b).map (first n) :=
        lintegral_congr cp
      _ = ∫⁻ v,hitPay W b n E (clipBlock W b n v) ∂independentCross.map (first n) := by
        rw [←lintegral_map (hitPay_meas _ _ _ mE) (clipBlock_meas W b n),
          ←lintegral_map (hitPay_meas _ _ _ mE) (clipBlock_meas W b
            n),clipped_blocks k c hc W short b n]
      _ = _ := (lintegral_congr cp).symm
  · rw [lintegral_map mTail (first_meas n),lintegral_map mTail (first_meas n)]
    let pi0 : Lengths→ℝ≥0 := fun v=>v 0
    have m0 : Measurable pi0 := measurable_pi_apply (0:ℤ)
    change (∫⁻ v,G (pi0 v) ∂atCross k c hc b)=(∫⁻ v,G (pi0 v) ∂independentCross)
    rw [←lintegral_map (μ:=atCross k c hc b) mG m0,
      ←lintegral_map (μ:=independentCross) mG m0]
    change (∫⁻ t,G t ∂(atCross k c hc b).map (fun v=>v 0))=
      (∫⁻ t,G t ∂independentCross.map (fun v=>v 0))
    rw [crossing_time,independent_marginal]

private theorem reference_good : ∀ᵐ v ∂independentCross,good v := by
  classical
  have positive : ∀ᵐ v ∂independentCross,∀ i : ℤ,0<v i := by
    apply ae_all_iff.mpr
    intro i
    have null : expLaw {0}=0 := by
      apply (withDensity_absolutelyContinuous _ _)
      rw [clockVol,Measure.map_apply (by fun_prop) (measurableSet_singleton _),posVol,
        Measure.restrict_apply (by measurability)]
      have e : Real.toNNReal ⁻¹' {(0:ℝ≥0)} ∩ Ioi 0=∅ := by ext x;simp
      rw [e,measure_empty]
    rw [←independent_marginal i,Measure.map_apply (measurable_pi_apply i)
      (measurableSet_singleton _)] at null
    rw [ae_iff];convert null using 2;ext v;simp
  have long : ∀ᵐ v ∂independentCross,∀ N : ℕ,∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v n := by
    apply ae_all_iff.mpr;intro N;rw [ae_iff]
    let Bad := {v : Lengths | ¬∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v n}
    change independentCross Bad=0
    apply le_antisymm _ bot_le
    have ub (m : ℕ) : independentCross Bad≤((2:ℝ≥0∞)⁻¹)^m := by
      let Q : ℕ↪ℤ := ⟨fun j => (N+j:ℕ),fun i j e => by change ((N+i:ℕ):ℤ)=((N+j:ℕ):ℤ) at e;omega⟩
      let I := (Finset.range m).map Q
      let E := fun _ : ℤ => Iio (1/2:ℝ≥0)
      have sub : Bad⊆(I:Set ℤ).pi E := by
        intro v hv i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
        exact lt_of_not_ge (fun h => hv ⟨N+j, Nat.le_add_right _ _, h⟩)
      refine (measure_mono sub).trans ?_
      rw [independentCross,Measure.infinitePi_pi _ (fun _ _=>measurableSet_Iio)]
      simp only [Finset.prod_const,I,Finset.card_map,Finset.card_range]
      gcongr
      exact short_half
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2:ℝ≥0∞)⁻¹<1)) ub
  let rev : Equiv.Perm ℤ := Equiv.neg ℤ
  have tr : MeasurePreserving turn independentCross independentCross :=
    ⟨turn_meas,reindex_product rev (fun _=>expLaw)⟩
  have back := tr.quasiMeasurePreserving.ae long
  have cf (v : Lengths) (L : ∀ N : ℕ,∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v n) (B : ℝ) :
      ∃ n : ℕ,B<edge v n := by
    by_contra! bounded
    have summ := summable_of_sum_range_le (f:=fun n : ℕ => (v n:ℝ)) (fun n => (v n).val_nonneg)
      (fun n => (bounded n : edge v n≤B))
    obtain ⟨N,hN⟩ := eventually_atTop.mp (summ.tendsto_atTop_zero.eventually_lt_const
      (by norm_num : (0:ℝ)<1/2))
    obtain ⟨n,hn,big⟩ := L N
    exact (not_lt_of_ge (by exact_mod_cast big : (1:ℝ)/2≤v n)) (hN n hn)
  filter_upwards [positive,long,back] with v hp hup hdown
  refine ⟨hp,cf v hup,fun B=>?_⟩
  obtain ⟨n,hn⟩ := cf (turn v) hdown ((v 0:ℝ)-B)
  rw [edge_turn] at hn
  exact ⟨1-(n:ℤ),by linarith⟩

/-- Origin-weighted law obtained by adjoining the Lebesgue offset and restricting to the
containing interval. -/
def referenceOrigin : Measure OriginSpace :=
  (independentCross.prod (volume : Measure ℝ)).restrict inside

private instance : IsProbabilityMeasure referenceOrigin where
  measure_univ := by
    rw [referenceOrigin,Measure.restrict_apply_univ,Measure.prod_apply inside_meas]
    change (∫⁻ v,volume (Ioo 0 (v 0:ℝ)) ∂independentCross)=1
    simp only [Real.volume_Ioo,sub_zero,ENNReal.ofReal_coe_nnreal]
    rw [←lintegral_map (g:=fun v : Lengths=>v 0) (f:=fun t : ℝ≥0=>(t:ℝ≥0∞))
      (by fun_prop) (measurable_pi_apply 0),independent_marginal,exp_mean]

/-- The literal equilibrium two-state unit-rate telegraph measure.
Its independent complete Exp(1) holds are viewed at an ordinary
(length-biased) time, with the two initial phases equally weighted.
The paths are right-continuous alternating visits, not an interpolation
of a grid or a fit to finitely many marginal probabilities. -/
def equilibriumUnitTelegraph : Measure Film :=
  (2:ℝ≥0∞)⁻¹ • (referenceOrigin.map (paintAt true false))+
    (2:ℝ≥0∞)⁻¹ • (referenceOrigin.map (paintAt true true))

private theorem exp_residual_test (F : ℝ → ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ t : ℝ≥0,(t:ℝ≥0∞)*∫⁻ θ,F (residualTime t θ) ∂uniformFraction ∂expLaw)=
      ∫⁻ s,F s ∂A62U12.Stopped.waitLaw 1 := by
  have md : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) := by fun_prop
  let G (t : ℝ≥0) := (t:ℝ≥0∞)*∫⁻ θ,F (residualTime t θ) ∂uniformFraction
  have mR : Measurable (fun p : ℝ≥0×Fraction => residualTime p.1
    p.2) := by unfold residualTime;fun_prop
  have mG : Measurable G := (by fun_prop : Measurable (fun t : ℝ≥0=>(t:ℝ≥0∞))).mul
    (mF.comp mR).lintegral_prod_right'
  change (∫⁻ t,G t ∂expLaw)=_
  have md0 : Measurable (lift age) := md.comp measurable_coe_nnreal_real
  rw [expLaw,lintegral_withDensity_eq_lintegral_mul _ md0 mG]
  change (∫⁻ t : ℝ≥0,ENNReal.ofReal (Real.exp (-(t:ℝ)))*G t ∂clockVol)=_
  unfold G
  rw [residual_disintegration md mF,A62U12.Stopped.waitLaw,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have e := A62U12.Stopped.wait_tail (a:=1) (by norm_num) hs.out.le
  rw [A62U12.Stopped.waitLaw,withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hs.out.le)] at e
  simp only [neg_mul,one_mul] at e
  simp only [Pi.mul_apply,neg_mul,one_mul,e]

/-- At ordinary time the first residual and all successive complete
forward holds of the reference telegraph are independent rate-one
exponentials. Together with the fair initial bit and deterministic
flips this is the literal equilibrium unit-rate two-state clock. -/
theorem equilibrium_telegraph_forward_holds (n : ℕ)
    (H : ℝ × (Fin n → ℝ≥0) → ℝ≥0∞) (mH : Measurable H) :
    (∫⁻ p,H ((p.1 0:ℝ)-p.2,fun i : Fin n=>p.1 (i.val+1:ℕ)) ∂referenceOrigin)=
      ∫⁻ v,∫⁻ s,H (s,v) ∂A62U12.Stopped.waitLaw 1 ∂Measure.pi (fun _ : Fin n=>expLaw) := by
  let J (p : Block n×ℝ) := H (p.2,Fin.tail p.1)
  have mJ : Measurable J := mH.comp (measurable_snd.prodMk
    ((Measurable.of_eval (fun i : Fin n => measurable_pi_apply i.succ)).comp measurable_fst))
  change (∫⁻ p,J (first n p.1,(p.1 0:ℝ)-p.2) ∂referenceOrigin)=_
  rw [referenceOrigin,ordinary_payoff _ n J mJ]
  let emb : Fin (n+1) ↪ ℤ := ⟨fun i=>i.val,fun i j h=>Fin.ext (Int.ofNat.inj h)⟩
  have block : independentCross.map (first n)=Measure.pi (fun _ : Fin (n+1) => expLaw) :=
    product_face emb (fun _=>expLaw)
  rw [block]
  let G (v : Block n) := (v 0:ℝ≥0∞)*∫⁻ θ,J (v,residualTime (v 0) θ) ∂uniformFraction
  have mR : Measurable (fun p : Block n×Fraction => residualTime (p.1 0) p.2) := by
    unfold residualTime;fun_prop
  have mG : Measurable G := (by fun_prop : Measurable (fun v : Block n=>(v 0:ℝ≥0∞))).mul
    (mJ.comp (measurable_fst.prodMk mR)).lintegral_prod_right'
  simp_rw [integral_residual_form J mJ]
  change (∫⁻ v,G v ∂Measure.pi (fun _ : Fin (n+1)=>expLaw))=_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ≥0) (0:Fin (n+1))
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>expLaw) (0:Fin (n+1))).symm
  rw [←mp.lintegral_comp mG,
    lintegral_prod_symm (fun p=>G (e.symm p)) (mG.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro v
  convert exp_residual_test (fun s=>H (s,v)) (mH.comp measurable_prodMk_right) using 2
  ext t
  simp [G,J,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.tail_def]

private theorem reference_capped (b : Bool) (n : ℕ) (W : ℝ)
    (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    (∫⁻ p,reward b n W E (first n p.1,(p.1 0:ℝ)-p.2) ∂referenceOrigin)=
      referenceOrigin (finished n W ∩ physicalEvent b W E) := by
  have m : MeasurableSet (finished n W ∩ physicalEvent b W E) :=
    (finished_meas n W).inter (((restrict_meas W).comp (paint_meas true b)) mE)
  rw [←lintegral_indicator_one₀ m.nullMeasurableSet]
  apply lintegral_congr_ae
  have ins : ∀ᵐ p ∂referenceOrigin,p∈inside := ae_restrict_mem inside_meas
  have gg : ∀ᵐ p ∂referenceOrigin,good p.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae reference_good)
  filter_upwards [ins,gg] with p hi h
  by_cases later : p∈finished n W
  · have hl : W+p.2<edge p.1 (n+1:ℕ) := later
    have e : clip W (story b n (first n p.1)
      ((p.1 0:ℝ)-p.2))=restrictFilm W (paintAt true b p) := by
      ext t;exact story_paints b n h p.2 hi.1.le t t.property.1 (by linarith [t.property.2])
    have late : ¬edge p.1 (n+1:ℕ)-p.2≤W := by linarith
    simp only [reward,story_clock,ite_eq_right late]
    by_cases ev : restrictFilm W (paintAt true b p)∈E <;>
      simp [Set.indicator,physicalEvent,later,e,ev]
  · have le : edge p.1 (n+1:ℕ)-p.2≤W := by
      have ne : ¬W+p.2<edge p.1 (n+1:ℕ) := later
      linarith
    simp only [reward,story_clock,ite_eq_left le];simp [later]

private theorem reference_exhaust (b : Bool) (W : ℝ) (E : Set (Icc 0 W → Bool)) :
    (⨆ n,referenceOrigin (finished n W ∩ physicalEvent b W E))=
      referenceOrigin (physicalEvent b W E) := by
  let A := fun n => finished n W ∩ physicalEvent b W E
  have mono : Monotone A := fun _ _ h => inter_subset_inter_left _ ((finished_mono W) h)
  rw [←mono.measure_iUnion]
  apply measure_congr
  have gg : ∀ᵐ p ∂referenceOrigin,good p.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae reference_good)
  filter_upwards [gg] with p hp
  simp only [A,Set.mem_iUnion,Set.mem_inter_iff]
  constructor
  · rintro ⟨_,_,hh⟩;exact hh
  · intro hh;obtain ⟨n,hn⟩ := hp.2.1 (W+p.2)
    exact ⟨n,hn.trans (edge_strict hp (show (n:ℤ)<(n+1:ℕ) by omega)),hh⟩

/-- On the exact original neutral horizon the full ideal observed
window, as a measure on measurable coordinate movies, is the literal
equilibrium unit-rate telegraph law. -/
theorem native_short_window_telegraph (k c hc) (W : ℝ) (hW : 0 ≤ W) (short : W ≤ lo c) :
    (idealFilm k c hc).map (restrictFilm W)=equilibriumUnitTelegraph.map (restrictFilm W) := by
  ext E mE
  have eq (b : Bool) :
      ordinary k c hc b (physicalEvent b W E)=referenceOrigin (physicalEvent b W E) := by
    rw [←phase_exhaustion k c hc b W E,←reference_exhaust b W E]
    apply iSup_congr
    intro n
    rw [←reward_completed k c hc b n W E mE,←reference_capped b n W E mE]
    exact capped_telegraph_match k c hc W hW short b n E mE
  have fase (b : Bool) : phaseFilm k c hc b (restrictFilm W ⁻¹' E)=
      ordinary k c hc b (physicalEvent b W E) :=
    Measure.map_apply (paint_meas true b) ((restrict_meas W) mE)
  have ref (b : Bool) : referenceOrigin.map (paintAt true b) (restrictFilm W ⁻¹' E)=
      referenceOrigin (physicalEvent b W E) :=
    Measure.map_apply (paint_meas true b) ((restrict_meas W) mE)
  simp only [Measure.map_apply (restrict_meas W) mE,idealFilm,equilibriumUnitTelegraph,
    add_apply,smul_apply,smul_eq_mul,fase,ref,eq]


/-- The very same finite witness sequence from the original prescribed
Palm gate theorem also converges in total variation to the literal
equilibrium telegraph throughout the original neutral horizon. This
does not weaken the separate all-rival robust cost or parity claims. -/
theorem same_native_witness_telegraph (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ T : ℕ → NativeWordTier k c hc,
      ∃ H : ∀ j, Measure (RegularPath (Site (T j).machine)),
        ∃ prob : ∀ j, IsProbabilityMeasure (H j),
          (∀ j,hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one) ((H j).map Subtype.val)) ∧
          (∀ j d,(H j).map (timeShift d)=H j) ∧
          (∀ j,
            (((H j).map Subtype.val).map (fun f t => (T j).color (f t))).map backwards =
            ((H j).map Subtype.val).map (fun f t => (T j).color (f t))) ∧
          (∀ W : ℝ, 0≤W → W≤lo c → Tendsto (fun j =>
            eventTV (equilibriumUnitTelegraph.map (restrictFilm W))
              ((H j).map (readWindow (T j).color 0 W ∘ Subtype.val))) atTop (𝓝 0)) ∧
          let P (j : ℕ) := U12B232.liftCanonical (@nativeTierObservation k c hc
              (T j) (H j) (prob j))
          (∀ j,nativeRobustMinimum (P j) ≤ nativeExactMinimum (P j) ∧ nativeExactMinimum (P j)<⊤) ∧
          (∀ b : ℝ≥0∞, b<⊤ → ∀ᶠ j in atTop, b<nativeRobustMinimum (P j)) ∧
          Tendsto (fun j => nativeTierParityMass (T j) (Ioc c (hi c))) atTop (𝓝 0) ∧
          Tendsto (fun j => nativeTierParityMass (T j) (Ioc (hi c) (hi c+Real.log 2)))
              atTop (𝓝 (Real.exp (-c)/16)) ∧
          (∀ᶠ j in atTop, ¬∃ p : ℝ, 0≤p ∧
            nativeTierParityMass (T j) (Ioc c (hi c)) =
              p*(A62U12.Stopped.waitLaw 1).real (Ioc c (hi c)) ∧
            nativeTierParityMass (T j) (Ioc (hi c) (hi c+Real.log 2)) =
              p*(A62U12.Stopped.waitLaw 1).real (Ioc (hi c) (hi c+Real.log 2))) := by
  obtain ⟨T,H,prob,law,stat,rev,window,finite,robust,x,y,notprod⟩ :=
    same_native_witness_prescribed_gate k c hc
  refine ⟨T,H,prob,law,stat,rev,?_,finite,robust,x,y,notprod⟩
  intro W hW short
  have r : readWindow (id : Bool→Bool) 0 W=restrictFilm W := by
    funext f t;simp [readWindow,restrictFilm]
  have t := window 0 W hW
  rw [r,native_short_window_telegraph k c hc W hW short] at t
  exact t

end U12FiniteWitness
