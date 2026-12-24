/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeShortTelegraph
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! Ergodicity of the original correlated suspension, not of a
replacement iid clock. Pair shifts have disjoint latent lattice
supports on sufficiently separated finite tested blocks. The
ordinary-origin argument handles events invariant modulo null sets
separately for every real translation. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory
open A62U12.Ideal A62U12.Family
open scoped ENNReal NNReal Topology symmDiff

private def pairShift (d : ℤ) (v : Holds) : Holds := fun i=>v (i.1,i.2+d)
private theorem pairShift_meas (d : ℤ) : Measurable (pairShift d) :=
  Measurable.of_eval (fun i=>measurable_pi_apply (i.1,i.2+d))

private theorem pi_cylinder_indep {I : Type*} {X : Type*} [MeasurableSpace X]
    (m : I → Measure X) [∀ i, IsProbabilityMeasure (m i)] (U V : Finset I) (dis : Disjoint U V)
    {S : Set (U → X)} {T : Set (V → X)} (mS : MeasurableSet S) (mT : MeasurableSet T) :
    (Measure.infinitePi m) (cylinder U S ∩ cylinder V T) =
      (Measure.infinitePi m) (cylinder U S) * (Measure.infinitePi m) (cylinder V T) := by
  have hi : iIndepFun (fun (i : I) (v : I→X) => v i) (Measure.infinitePi m) :=
    iIndepFun_infinitePi (X:=fun _ (x : X)=>x) (fun _=>measurable_id)
  have h := hi.indepFun_finset U V dis (fun i=>measurable_pi_apply i)
  exact h.measure_inter_preimage_eq_mul S T mS mT

private def stencil (k : ℕ) (I : Finset Ix) : Finset ℤ :=
  I.biUnion (fun i => Finset.univ.image (fun a : Fin (2*k+1+1) => i.2+a.val-k))
private theorem site_mem_stencil (k : ℕ) {I : Finset Ix} {i : Ix} (hi : i ∈ I) :
    i.2∈stencil k I := by
  apply Finset.mem_biUnion.mpr
  refine ⟨i,hi,Finset.mem_image.mpr ⟨⟨k,by omega⟩,Finset.mem_univ _,?_⟩⟩
  simp

private theorem cylinder_local (k c hc) (I : Finset Ix) {S : Set (I → ℝ≥0)} (mS : MeasurableSet S)
    (w v : Env k) (same : ∀ j ∈ stencil k I, w j = v j) :
    conditional k c hc w (cylinder I S)=conditional k c hc v (cylinder I S) := by
  let F : I↪Ix := ⟨Subtype.val,Subtype.val_injective⟩
  let f (q : Holds) (i : I) := q (F i)
  have mf : Measurable f := Measurable.of_eval (fun i : I=>measurable_pi_apply i.val)
  change (conditional k c hc w) (f ⁻¹' S)=(conditional k c hc v) (f ⁻¹' S)
  rw [←Measure.map_apply mf mS,←Measure.map_apply mf mS]
  change (Measure.map (fun q (i : I)=>q (F i)) (Measure.infinitePi (siteLaw k c hc w))) S =
    (Measure.map (fun q (i : I)=>q (F i)) (Measure.infinitePi (siteLaw k c hc v))) S
  rw [product_face F,product_face F]
  apply congrArg (fun m : Measure (I→ℝ≥0)=>m S)
  congr 1
  funext i
  have marks : buffer k w (i.val.2)=buffer k v (i.val.2) := by
    funext a
    exact same _ (Finset.mem_biUnion.mpr
      ⟨i.val,i.property,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩)
  simp only [F,Function.Embedding.coeFn_mk,siteLaw,mark,marks]

private def extend (k : ℕ) (I : Finset ℤ) (u : I → Word k) : Env k :=
  fun j=>if h : j∈I then u ⟨j,h⟩ else 0
private theorem extend_meas (k : ℕ) (I : Finset ℤ) : Measurable (extend k I) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j∈I
  · simp only [extend,dite_eq_left h];exact (measurable_pi_apply (⟨j,
      h⟩ : I) : Measurable (fun v : I→Word k => v ⟨j,h⟩))
  · simp only [extend,dite_eq_right h];exact measurable_const

private theorem separated_cylinder_indep (k c hc) (U V : Finset Ix)
    (dis : Disjoint (stencil k U) (stencil k V))
    {S : Set (U → ℝ≥0)} {T : Set (V → ℝ≥0)} (mS : MeasurableSet S) (mT : MeasurableSet T) :
    indexed k c hc (cylinder U S ∩ cylinder V T)=
      indexed k c hc (cylinder U S)*indexed k c hc (cylinder V T) := by
  have disUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hU hV
    exact Finset.disjoint_left.mp dis (site_mem_stencil k hU) (site_mem_stencil k hV)
  let F (w : Env k) := conditional k c hc w (cylinder U S)
  let G (w : Env k) := conditional k c hc w (cylinder V T)
  have mF : Measurable F := Measure.measurable_coe mS.cylinder |>.comp (conditional_meas ..)
  have mG : Measurable G := Measure.measurable_coe mT.cylinder |>.comp (conditional_meas ..)
  have hf : iIndepFun (fun (j : ℤ) (w : Env k)=> w j) (iid k) :=
    iIndepFun_infinitePi (X:=fun _ (x : Word k)=>x) (fun _=>measurable_id)
  have ind := hf.indepFun_finset (stencil k U) (stencil k V) dis (fun j=>measurable_pi_apply j)
  have h := ind.comp (mF.comp (extend_meas k _)) (mG.comp (extend_meas k _))
  have fEq : (F ∘ extend k (stencil k U)) ∘ (fun w (j : stencil k U)=>w j)=F := by
    funext w
    apply cylinder_local k c hc U mS
    intro j hj
    simp [extend,hj]
  have gEq : (G ∘ extend k (stencil k V)) ∘ (fun w (j : stencil k V)=>w j)=G := by
    funext w
    apply cylinder_local k c hc V mT
    intro j hj
    simp [extend,hj]
  have indep : IndepFun F G (iid k) := by
    rw [←fEq,←gEq]
    exact h
  simp only [indexed, Measure.bind_apply (mS.cylinder.inter mT.cylinder) (conditional_meas
    ..).aemeasurable,
    Measure.bind_apply mS.cylinder (conditional_meas ..).aemeasurable,
    Measure.bind_apply mT.cylinder (conditional_meas ..).aemeasurable]
  have val (w : Env k) : conditional k c hc w (cylinder U S ∩ cylinder V T)=F w*G w :=
    pi_cylinder_indep (siteLaw k c hc w) U V disUV mS mT
  simp_rw [val]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun mF mG indep

private def shiftIndex (d : ℤ) : Ix↪Ix :=
  ⟨fun i=>(i.1,i.2+d),fun i j h=>by
    change (i.1,i.2+d)=(j.1,j.2+d) at h
    have a := congrArg (fun z : Ix=>z.1) h
    have b := congrArg (fun z : Ix=>z.2) h
    exact Prod.ext a (add_right_cancel b)⟩

private theorem shifted_cylinder (d : ℤ) (U : Finset Ix)
    (S : Set (U → ℝ≥0)) (mS : MeasurableSet S) :
    ∃ T : Set ((U.map (shiftIndex d))→ℝ≥0), MeasurableSet T ∧
      pairShift d ⁻¹' cylinder U S=cylinder (U.map (shiftIndex d)) T := by
  let R (w : U.map (shiftIndex d)→ℝ≥0) (i : U) :=
    w ⟨shiftIndex d i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  have mr : Measurable R := Measurable.of_eval (fun _=>measurable_pi_apply _)
  exact ⟨R ⁻¹' S,mr mS,rfl⟩

private theorem separate_shift (k : ℕ) (U V : Finset Ix) :
    ∃ d : ℤ, Disjoint (stencil k U) (stencil k (V.map (shiftIndex d))) := by
  have ua : (stencil k U : Set ℤ).Finite := Finset.finite_toSet _
  have va : (stencil k V : Set ℤ).Finite := Finset.finite_toSet _
  obtain ⟨hi,hhi⟩ := ua.bddAbove
  obtain ⟨lo,hlo⟩ := va.bddBelow
  let d := hi-lo+1
  refine ⟨d,Finset.disjoint_left.mpr ?_⟩
  intro z hu hv
  obtain ⟨i,hi',hz⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi'
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp hz
  have jj : j.2+(a.val:ℤ)-k ∈ stencil k V := Finset.mem_biUnion.mpr
    ⟨j,hj,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have low := hlo jj
  have high := hhi hu
  change j.2+d+a.val-k=z at he
  dsimp [d] at he
  linarith

private theorem pair_invariant_zero_one (k c hc) {E : Set Holds} (mE : MeasurableSet E)
    (inv : ∀ d : ℤ,pairShift d ⁻¹' E =ᵐ[indexed k c hc] E) :
    indexed k c hc E=0 ∨ indexed k c hc E=1 := by
  classical
  let μ := indexed k c hc
  let C := measurableCylinders (fun _ : Ix => ℝ≥0)
  let p := μ.real E
  have p0 : 0≤p := ENNReal.toReal_nonneg
  have p1 : p≤1 := by
    change (μ E).toReal≤1
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ:=μ)
      (s:=E))
  have alt (ε : ℝ) (ε0 : 0<ε) : |p-p*p|<ε := by
    obtain ⟨D,hD,near⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ:=μ)
      (C:=C) isSetRing_measurableCylinders
      ⟨{univ},countable_singleton _,by
        have h := cylinder_mem_measurableCylinders (α:=fun _ : Ix=>ℝ≥0) (∅ : Finset Ix) (univ : Set
          (↑(∅ : Finset Ix)→ℝ≥0))
          MeasurableSet.univ
        rw [singleton_subset_iff]
        change univ ∈ measurableCylinders (fun _ : Ix=>ℝ≥0)
        rwa [cylinder_univ] at h,by simp⟩
      generateFrom_measurableCylinders.symm mE (ENNReal.ofReal_pos.mpr (by linarith : 0<ε/4))
    obtain ⟨U,S,mS,rfl⟩ := (mem_measurableCylinders D).mp hD
    let D := cylinder (α:=fun _ : Ix => ℝ≥0) U S
    have dm : MeasurableSet D := mS.cylinder
    let q := μ.real D
    have q0 : 0≤q := ENNReal.toReal_nonneg
    have q1 : q≤1 := by
      change (μ D).toReal≤1
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one
        (μ:=μ) (s:=D))
    obtain ⟨d,hsep⟩ := separate_shift k U U
    obtain ⟨T,mT,hT⟩ := shifted_cylinder d U S mS
    let D' := pairShift d ⁻¹' D
    let E' := pairShift d ⁻¹' E
    have d'm : MeasurableSet D' := (pairShift_meas d) dm
    have e'm : MeasurableSet E' := (pairShift_meas d) mE
    have mp : MeasurePreserving (pairShift d) μ μ :=
      ⟨pairShift_meas d,indexed_shift k c hc d⟩
    have pair : μ (D∩D')=μ D*μ D := by
      change μ (cylinder U S ∩ pairShift d ⁻¹' cylinder U S)=_
      rw [hT,separated_cylinder_indep k c hc U _ hsep mS mT,←hT,
        mp.measure_preimage dm.nullMeasurableSet]
    have realPair : μ.real (D∩D')=q*q := by
      change (μ (D∩D')).toReal=(μ D).toReal*(μ D).toReal
      rw [pair,ENNReal.toReal_mul]
    have close : μ.real (D∆E)<ε/4 := by
      change (μ (D∆E)).toReal<ε/4
      simpa only [ENNReal.toReal_ofReal (by linarith : 0≤ε/4)] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr near
    have pr : μ.real (D'∆E')=μ.real (D∆E) := by
      unfold Measure.real
      change (μ (pairShift d ⁻¹' (D∆E))).toReal=_
      rw [mp.measure_preimage (dm.symmDiff mE).nullMeasurableSet]
    have same : μ.real (E∩E')=p := by
      unfold Measure.real p
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [inv d] with x hx
      change (x∈E ∧ x∈E') ↔ x∈E
      change (x∈E') ↔ (x∈E) at hx
      simp [hx]
    have approxInt : |q*q-p|<ε/2 := by
      rw [←realPair,←same]
      apply (abs_measureReal_sub_le_measureReal_symmDiff
        (dm.inter d'm).nullMeasurableSet (mE.inter e'm).nullMeasurableSet).trans_lt
      have sub : (D∩D')∆(E∩E') ⊆ (D∆E)∪(D'∆E') := by
        intro x hx
        simp only [mem_symmDiff,mem_inter_iff,mem_union] at hx ⊢
        tauto
      exact (measureReal_mono sub).trans_lt <| (measureReal_union_le _
        _).trans_lt (by rw [pr];linarith)
    have qp : |q-p|<ε/4 :=
      (abs_measureReal_sub_le_measureReal_symmDiff dm.nullMeasurableSet
        mE.nullMeasurableSet).trans_lt close
    have sq : |q*q-p*p|<ε/2 := by
      rw [show q*q-p*p=(q-p)*(q+p) by ring,abs_mul,abs_of_nonneg (add_nonneg q0 p0)]
      calc
        _ ≤ |q-p| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < _ := by linarith
    exact (abs_sub_le p (q*q) (p*p)).trans_lt (by rw [abs_sub_comm p (q*q)];linarith)
  have exactP : p=p*p := by
    by_contra h
    have h0 : 0 < |p-p*p| := abs_pos.mpr (sub_ne_zero.mpr h)
    exact (lt_irrefl _ (alt _ h0))
  have caseP : p=0 ∨ p=1 := by
    have e : p*(p-1)=0 := by nlinarith
    exact (mul_eq_zero.mp e).imp id (fun h=>by linarith)
  rcases caseP with z | o
  · left
    change μ E=0
    change (μ E).toReal=0 at z
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1
    simpa only [ENNReal.toReal_zero] using z
  · right
    change μ E=1
    change (μ E).toReal=1 at o
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).1
    simpa only [ENNReal.toReal_one] using o

private def invariantSection (b : Bool) (E : Set Film) : Set Lengths :=
  {v | ∀ᵐ a : ℝ ∂volume,paintAt true b (v,a)∈E}

private theorem invariantSection_meas (b : Bool) {E : Set Film} (mE : MeasurableSet E) :
    MeasurableSet (invariantSection b E) := by
  let A := (paintAt true b) ⁻¹' Eᶜ
  have mA : MeasurableSet A := (paint_meas true b) mE.compl
  have e : invariantSection b E =
      {v | (volume : Measure ℝ) ((Prod.mk v) ⁻¹' A)=0} := by
    ext v
    exact ae_iff
  rw [e]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=volume) mA) measurable_const

private theorem translate_age (b : Bool) {E : Set Film} (mE : MeasurableSet E) (v : Lengths)
    (r : ℝ) : (∀ᵐ a : ℝ ∂volume,paintAt true b (v,a+r)∈E) ↔ v∈invariantSection b E := by
  let s := (fun a : ℝ => paintAt true b (v,a)) ⁻¹' E
  have m : MeasurableSet s := ((paint_meas true b).comp measurable_prodMk_left) mE
  have mp := measurePreserving_add_right (volume : Measure ℝ) r
  have eq := ae_map_iff (μ:=(volume : Measure ℝ)) mp.measurable.aemeasurable m
  rw [mp.map_eq] at eq
  exact eq.symm

private theorem section_next (b : Bool) {E : Set Film} (mE : MeasurableSet E) (v : Lengths) :
    next v∈invariantSection (!b) E ↔ v∈invariantSection b E := by
  change (∀ᵐ a : ℝ ∂volume,paintAt true (!b) (next v,a)∈E) ↔ _
  simp_rw [←next_film]
  exact translate_age b mE v (v 0)

private theorem section_invariant (b : Bool) {E : Set Film} (mE : MeasurableSet E)
    (v : Holds) (d : ℤ) :
    center b (pairShift d v)∈invariantSection b E ↔ center b v∈invariantSection b E := by
  have v1 (q : Holds) : center b (pairShift 1 q)=next (next (center b q)) := by
    funext n
    change q ((slot b n).1,(slot b n).2+1)=q (slot b (n+1+1))
    rw [slot_root b (n+1),slot_root (!b) n]
    cases b <;> simp
  have one (q : Holds) :
      center b (pairShift 1 q)∈invariantSection b E ↔ center b q∈invariantSection b E := by
    rw [v1]
    have h := section_next (!b) mE (next (center b q))
    rw [Bool.not_not] at h
    exact h.trans (section_next b mE (center b q))
  have add (i j : ℤ) (q : Holds) :
      pairShift i (pairShift j q)=pairShift (i+j) q := by
    funext v;change q (v.1,v.2+i+j)=q (v.1,v.2+(i+j));rw [add_assoc]
  have zero (q : Holds) : pairShift 0 q=q := by funext i;simp [pairShift]
  have neg (q : Holds) :
      center b (pairShift (-1) q)∈invariantSection b E ↔ center b q∈invariantSection b E := by
    have h := one (pairShift (-1) q)
    rw [add,show (1:ℤ)+(-1)=0 by norm_num,zero] at h
    exact h.symm
  induction d using Int.induction_on with
  | zero => rw [zero]
  | succ n ih =>
    rw [add_comm,←add]
    exact (one _).trans ih
  | pred n ih =>
    rw [show -(n:ℤ)-1=(-1)+(-(n:ℤ)) by ring,←add]
    exact (neg _).trans ih

private theorem phase_absolutelyContinuous (k c hc) (b : Bool) :
    phaseFilm k c hc b ≪ idealFilm k c hc := by
  intro S hs
  simp only [idealFilm,add_apply,smul_apply,smul_eq_mul,add_eq_zero,mul_eq_zero,
    ENNReal.inv_eq_zero,ENNReal.ofNat_ne_top,false_or] at hs
  cases b
  · exact hs.1
  · exact hs.2

private theorem ordinary_section_ae (k c hc) (b : Bool) {E : Set Film} (mE : MeasurableSet E)
    (inv : ∀ d : ℝ,slide d ⁻¹' E=ᵐ[idealFilm k c hc] E) :
    ∀ᵐ p ∂ordinary k c hc b, paintAt true b p∈E ↔ p.1∈invariantSection b E := by
  let μ := ordinary k c hc b
  have mp : MeasurePreserving (paintAt true b) μ (phaseFilm k c hc b) :=
    ⟨paint_meas true b,rfl⟩
  have ae_shift (d : ℝ) :
      ∀ᵐ p ∂μ,paintAt true b (p.1,p.2+d)∈E ↔ paintAt true b p∈E := by
    have inv' : slide d ⁻¹' E=ᵐ[phaseFilm k c hc b] E :=
      (inv d).filter_mono (phase_absolutelyContinuous k c hc b).ae_le
    have h := mp.quasiMeasurePreserving.preimage_ae_eq inv'
    filter_upwards [h] with p hp
    change (slide d (paintAt true b p)∈E) ↔ (paintAt true b p∈E) at hp
    rw [slide_age] at hp
    exact hp
  let S := (fun r : OriginSpace×ℝ=>paintAt true b (r.1.1,r.1.2+r.2)) ⁻¹' E
  let T := (fun r : OriginSpace×ℝ=>paintAt true b r.1) ⁻¹' E
  have mS : MeasurableSet S := ((paint_meas true b).comp (by fun_prop)) mE
  have mT : MeasurableSet T := ((paint_meas true b).comp measurable_fst) mE
  have mH : MeasurableSet {r : OriginSpace×ℝ | paintAt true b (r.1.1,r.1.2+r.2)∈E ↔
      paintAt true b r.1∈E} := by
    have e : {r : OriginSpace×ℝ | paintAt true b (r.1.1,r.1.2+r.2)∈E ↔
          paintAt true b r.1∈E}=(S∆T)ᶜ := by
      ext r
      simp only [mem_ofPred_eq,mem_compl_iff,mem_symmDiff,S,T,mem_preimage]
      tauto
    rw [e];exact (mS.symmDiff mT).compl
  have hx : ∀ᵐ p ∂μ,∀ᵐ d : ℝ ∂volume,
      paintAt true b (p.1,p.2+d)∈E ↔ paintAt true b p∈E :=
    (Measure.ae_ae_comm (μ:=μ) (ν:=volume) mH).mpr (Eventually.of_forall ae_shift)
  filter_upwards [hx] with p hp
  have trans : (∀ᵐ d : ℝ ∂volume, paintAt true b (p.1,p.2+d)∈E) ↔ p.1∈invariantSection b E := by
    simp_rw [add_comm p.2]
    exact translate_age b mE p.1 p.2
  constructor
  · intro h
    exact trans.mp (hp.mono (fun _ e=>e.mpr h))
  · intro h
    obtain ⟨d,hd,yes⟩ := (hp.and (trans.mpr h)).exists
    exact hd.mp yes

private theorem phase_section_zero_one (k c hc) {E : Set Film} (mE : MeasurableSet E) :
    (∀ b,atCross k c hc b (invariantSection b E)=0) ∨
    (∀ b,atCross k c hc b (invariantSection b E)=1) := by
  let A := center false ⁻¹' invariantSection false E
  have mA : MeasurableSet A := (center_meas false) (invariantSection_meas false mE)
  have inv (d : ℤ) : pairShift d ⁻¹' A=ᵐ[indexed k c hc] A := by
    apply Eventually.of_forall
    intro v
    exact section_invariant false mE v d
  have eq : atCross k c hc false (invariantSection false E)=indexed k c hc A :=
    Measure.map_apply (center_meas false) (invariantSection_meas false mE)
  have common : atCross k c hc true (invariantSection true E)=
      atCross k c hc false (invariantSection false E) := by
    have m := crossing_next k c hc false
    have pre : next ⁻¹' invariantSection true E=invariantSection false E :=
      Set.ext (section_next false mE)
    rw [←pre]
    exact (m.measure_preimage (invariantSection_meas true mE).nullMeasurableSet).symm
  rcases pair_invariant_zero_one k c hc mA inv with z | o
  · left;intro b;cases b <;> simp [common,eq,z]
  · right;intro b;cases b <;> simp [common,eq,o]

private theorem correlated_film_zero_one (k c hc) {E : Set Film} (mE : MeasurableSet E)
    (inv : ∀ d : ℝ,slide d ⁻¹' E=ᵐ[idealFilm k c hc] E) :
    idealFilm k c hc E=0 ∨ idealFilm k c hc E=1 := by
  have h (b : Bool) : phaseFilm k c hc b E=
      ordinary k c hc b {p | p.1∈invariantSection b E} := by
    rw [phaseFilm,Measure.map_apply (paint_meas true b) mE]
    exact measure_congr (ordinary_section_ae k c hc b mE inv)
  have lift (b : Bool) (e : atCross k c hc b (invariantSection b E)=0 ∨
      atCross k c hc b (invariantSection b E)=1) :
      ordinary k c hc b {p | p.1∈invariantSection b E} =
        atCross k c hc b (invariantSection b E) := by
    have qmp := (Measure.quasiMeasurePreserving_fst (μ:=atCross k c hc b) (ν:=(volume : Measure ℝ)))
    rcases e with z | o
    · have no : ∀ᵐ v ∂atCross k c hc b, v∉invariantSection b E := by
        rw [ae_iff];simpa using z
      have n : ∀ᵐ p ∂ordinary k c hc b,p.1∉invariantSection b E := ae_restrict_of_ae (qmp.ae no)
      rw [ae_iff] at n
      simpa [z] using n
    · have yes : ∀ᵐ v ∂atCross k c hc b, v∈invariantSection b E :=
        (mem_ae_iff_prob_eq_one (invariantSection_meas b mE)).mpr o
      have m : ∀ᵐ p ∂ordinary k c hc b,p.1∈invariantSection b E := ae_restrict_of_ae (qmp.ae yes)
      rw [o]
      exact (mem_ae_iff_prob_eq_one ((invariantSection_meas b mE).preimage measurable_fst)).mp m
  rcases phase_section_zero_one k c hc mE with z | o
  · left
    simp [idealFilm,add_apply,smul_apply,smul_eq_mul,h,lift _ (Or.inl (z _)),z]
  · right
    simp [idealFilm,add_apply,smul_apply,smul_eq_mul,h,lift _ (Or.inr
      (o _)),o,ENNReal.inv_two_add_inv_two]

/-- The particular correlated limiting film of the original S2
construction is ergodic for its full real-time translation action:
every null-measurable event invariant modulo the film law under each
real shift has probability zero or one. No individual time-map
ergodicity or mixing assertion is made. -/
theorem original_correlated_film_ergodic (k c hc) {E : Set Film}
    (mE : NullMeasurableSet E (idealFilm k c hc))
    (inv : ∀ d : ℝ,slide d ⁻¹' E=ᵐ[idealFilm k c hc] E) :
    idealFilm k c hc E=0 ∨ idealFilm k c hc E=1 := by
  let M := idealFilm k c hc
  let D := toMeasurable M E
  have mD : MeasurableSet D := measurableSet_toMeasurable M E
  have ae : D=ᵐ[M] E := mE.toMeasurable_ae_eq
  have id' (d : ℝ) : slide d ⁻¹' D=ᵐ[M] D := by
    have mp : MeasurePreserving (slide d) M M := ⟨slide_meas d,ideal_stationary k c hc d⟩
    exact (mp.quasiMeasurePreserving.preimage_ae_eq ae).trans ((inv d).trans ae.symm)
  have q := correlated_film_zero_one k c hc mD id'
  rwa [measure_congr ae] at q

end U12FiniteWitness
