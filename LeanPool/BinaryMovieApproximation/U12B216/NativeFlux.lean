/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.ProxyMovie
public import LeanPool.BinaryMovieApproximation.U12B176.Ingress

/-! The actual measured native finite proxy crossing flux is the
stationary observed grid pair mass divided by the step. This also
identifies its true physical crossing count, not only a matrix sum. -/

@[expose] public section
namespace U12B216
open Set Filter MeasureTheory A62U12.Ideal A62U12.Path U12B105 U12B176 U12B206 U12B213
open scoped Topology ENNReal
noncomputable section





variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Total entering rate on the observed side in the retimed rival. -/
def proxyRate (C : Rival X) (d : X → Bool) {h : ℝ} (h0 : 0 < h) : ℝ :=
  ∑ e : Inside d,entering (retimedRival C h h0) d e

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem proxyRate_flow (C : Rival X) (d : X → Bool) {h : ℝ} (h0 : 0 < h) :
    proxyRate C d h0=(∑ i : Inside (opp d),∑ e : Inside d,C.π i*sampledKernel C h i e)/h := by
  unfold proxyRate
  simp_rw [←opposite_entry_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have ne : (i:X)≠(e:X) := by
    intro eq
    have p := i.property
    rw [eq] at p
    simp [opp,e.property] at p
  change C.π i*retimedRate C h i e=_
  rw [retimedRate,ite_eq_right ne,mul_div_assoc]

open scoped Classical in
theorem literal_grid_entrance (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (law : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h) :
    (P.map (rivalGridWord d h)) ingress=
      ENNReal.ofReal (∑ i : Inside (opp d),∑ e : Inside d,C.π i*sampledKernel C h i e) := by
  let F (t : ℝ) : Set X := if t=0 then {x | d x=true} else {x | d x=false}
  have ls : ([-h,0] : List ℝ).Pairwise (·<·) := by simp [neg_lt_zero.mpr h0]
  have ev : rivalGridWord d h ⁻¹' ingress=coordEvent F [-h,0] := by
    ext p
    have t0 : -h≠0 := neg_ne_zero.mpr h0.ne'
    change (d (p (((-1:ℤ):ℝ)*h))=false ∧ d (p (((0:ℤ):ℝ)*h))=true) ↔ _
    norm_num [coordEvent,F,t0]
  rw [Measure.map_apply (rivalGridWord_measurable _ _) ingress_measurable,ev,law _ ls]
  have out (i : X) : i∈F (-h) ↔ opp d i=true := by
    have t0 : -h≠0 := neg_ne_zero.mpr h0.ne'
    simp [F,t0,opp]
  have inn (e : X) : e∈F 0 ↔ d e=true := by simp [F]
  have q0 (i : X) : (rivalSkeleton C).step none (-h) i=ENNReal.ofReal (C.π i) := rfl
  have q1 (i e : X) : (rivalSkeleton C).step (some (-h,i)) 0 e=
      ENNReal.ofReal (sampledKernel C h i e) := by
    simpa only [neg_add_cancel] using unit_grid_step C h (-h) i e
  simp only [frameWeight,q0,q1,out,inn]
  have co (b : X→Bool) (g : X→ℝ≥0∞) :
      (∑ x : X,if b x=true then g x else 0)=∑ x : Inside b,g x := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>b x=true)) (by simp) g,Finset.sum_filter]
  have e (i : X) :
      (∑ j : X,ENNReal.ofReal (sampledKernel C h i j)*(if d j=true then 1 else 0))=
        ∑ j : Inside d,ENNReal.ofReal (sampledKernel C h i j) := by
    rw [←co d (fun j=>ENNReal.ofReal (sampledKernel C h i j))]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have a : (∑ i : X,ENNReal.ofReal (C.π i)*
      (if opp d i=true then ∑ j : Inside d,ENNReal.ofReal (sampledKernel C h i j) else 0))=
      ∑ i : Inside (opp d),ENNReal.ofReal (C.π i)*
        ∑ j : Inside d,ENNReal.ofReal (sampledKernel C h i j) := by
    rw [←co (opp d) (fun i=>ENNReal.ofReal (C.π i)*
        ∑ j : Inside d,ENNReal.ofReal (sampledKernel C h i j))]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  simp_rw [e,a,Finset.mul_sum,←ENNReal.ofReal_mul (C.positive _).le]
  have nn (i e : X) : 0≤C.π i*sampledKernel C h i e :=
    mul_nonneg (C.positive _).le ((native_flow C h h0.le i).1 e)
  calc
    _=∑ i : Inside (opp d),ENNReal.ofReal (∑ e : Inside d,C.π i*sampledKernel C h i e) :=
      Finset.sum_congr rfl (fun i _=>by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro e _
        exact nn (i:X) (e:X))
    _=_ := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i _
      exact Finset.sum_nonneg (fun e _=>nn (i:X) (e:X))

open scoped Classical in
/-- Observable q/h is exactly native proxy stationary directed flux.
The identity itself does not assume a positive oriented rate. -/
theorem proxy_visible_flux (C : Rival X) (d : X → Bool) (P : Measure (ℝ → X))
    (law : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (h0 : 0 < h) :
    proxyRate C d h0=(P.map (rivalGridWord d h)).real ingress/h := by
  rw [proxyRate_flow,Measure.real,literal_grid_entrance C d P law h0,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun e _=>
    mul_nonneg (C.positive _).le ((native_flow C h h0.le (i:X)).1 e)

open scoped Classical in
omit [DecidableEq X] [Fintype X] [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem color_ingress_lift (d : X → Bool) (f : RegularPath X) (t : ℝ) :
    Jump (colorFilm d f) false true t ↔
      ∃ (x : Inside (opp d)) (e : Inside d),Jump f x e t := by
  constructor
  · rintro ⟨_,after,l,lt,pre⟩
    obtain ⟨_,a,at',z,left⟩:=f.property t
    let s := (max l a+t)/2
    have m : max l a<t := max_lt lt at'
    have ms : max l a<s := by dsimp [s];linarith
    have st : s<t := by dsimp [s];linarith
    have col : d z=false :=
      (congrArg d (left s ((le_max_right l a).trans_lt ms) st)).symm.trans
        (pre s ((le_max_left l a).trans_lt ms) st)
    have bef : opp d z=true := by simp [opp,col]
    have aft : d (f.val t)=true := after
    refine ⟨⟨z,bef⟩,⟨f.val t,aft⟩,?_⟩
    exact ⟨fun e=>Bool.false_ne_true (col.symm.trans ((congrArg d e).trans aft)),
      rfl,a,at',left⟩
  · rintro ⟨x,e,j⟩
    have b : d x=false := by have v:=x.property;simpa [opp] using v
    obtain ⟨_,eq,a,at',pre⟩:=j
    exact ⟨Bool.false_ne_true,(congrArg d eq).trans e.property,a,at',
      fun s as' st=>(congrArg d (pre s as' st)).trans b⟩

open scoped Classical in
theorem actual_color_count_flux (C : Rival X) (d : X → Bool) (Q : Measure (RegularPath X))
    [IsProbabilityMeasure Q] (law : hiddenLaw (rivalSkeleton C) (Q.map Subtype.val)) :
    let V := Q.map (colorFilm d)
    Integrable trueCount V ∧ (∫ f,trueCount f ∂V)=∑ e : Inside d,entering C d e := by
  dsimp only
  let V := Q.map (colorFilm d)
  let rf := ∑ e : Inside d,entering C d e
  have rf0 : 0≤rf := Finset.sum_nonneg fun _ _=>U12B161.entering_nonneg ..
  have almost : ∀ᵐ f ∂Q,¬Jump (colorFilm d f) false true 1 := by
    have noc : ∀ᵐ f ∂Q,∀ x e : X,¬Jump f x e 1 :=
      ae_all_iff.mpr (fun x=>ae_all_iff.mpr (fun e=>no_deterministic_jump C Q law x e 1))
    filter_upwards [noc] with f nf hj
    obtain ⟨x,e,p⟩:=(color_ingress_lift d f 1).mp hj
    exact nf _ _ p
  have eq : (fun f=>ENNReal.ofReal (trueCount (colorFilm d f)))=ᵐ[Q]
      (fun f=>((crossings d f Set.univ).ncard:ℝ≥0∞)) := by
    filter_upwards [almost] with f nh
    have s : upJumps (colorFilm d f) 0 1=crossings d f Set.univ := by
      ext t
      constructor
      · intro ht
        have tl : t<1 := ht.1.2.lt_of_ne (fun e=>nh (e ▸ ht.2))
        obtain ⟨x,e,j⟩:=(color_ingress_lift d f t).mp ht.2
        exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨x,⟨⟨⟨ht.1.1,tl⟩,j⟩,mem_univ _⟩⟩⟩
      · intro ht
        obtain ⟨e,he⟩:=mem_iUnion.mp ht
        obtain ⟨x,hx⟩:=mem_iUnion.mp he
        exact ⟨⟨hx.1.1.1,hx.1.1.2.le⟩,(color_ingress_lift d f t).mpr ⟨x,e,hx.1.2⟩⟩
    simp [trueCount,s]
  have measured :
      (∫⁻ f,ENNReal.ofReal (trueCount f) ∂V)=ENNReal.ofReal rf := by
    calc
      _=∫⁻ f,ENNReal.ofReal (trueCount (colorFilm d f)) ∂Q :=
        lintegral_map (μ:=Q) (g:=colorFilm d) (f:=fun f : U12B206.Film=>ENNReal.ofReal
          (trueCount f))
          (ENNReal.measurable_ofReal.comp trueCount_measurable) (colorFilm_measurable d)
      _=∫⁻ f,((crossings d f Set.univ).ncard:ℝ≥0∞) ∂Q := lintegral_congr_ae eq
      _=_ := by
        rw [native_total_crossing_measure C Q law d MeasurableSet.univ]
        simp [rf,Real.volume_Ioo]
  have nn : 0≤ᵐ[V] trueCount := Eventually.of_forall fun _=>Nat.cast_nonneg _
  have fi : Integrable trueCount V := by
    refine ⟨trueCount_measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal nn,measured]
    exact ENNReal.ofReal_lt_top
  refine ⟨fi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal fi nn] at measured
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae nn) rf0).mp measured

end
end U12B216
