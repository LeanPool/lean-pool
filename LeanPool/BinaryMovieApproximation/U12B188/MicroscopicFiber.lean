/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B188.Flatten
public import LeanPool.BinaryMovieApproximation.U12B169.ReflectedMeasure

/-! Exact match to the CP38 reference, on each actual stopped
microscopic fiber, with real start/exit factors. -/

@[expose] public section
namespace U12B188
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
theorem exitRecord_meas [Finite X]
    (d : X → Bool) (k n : ℕ) {A : Set (Trace X n)} (mA : MeasurableSet A) :
    Measurable (exitRecordPay d k n A) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  have m : MeasurableSet {z : TerminalPrefix X (n+1) | z.1∈accepted d k ∧
      (d (z.1 (Fin.last n)).1=true ∧ d z.2=false) ∧ z.1∈A} :=
    ((accepted_measurable d k).preimage measurable_fst).inter
      (((measurableSet_eq_fun ((measurable_of_countable d).comp
        (((measurable_pi_apply (Fin.last n)).comp measurable_fst).fst)) measurable_const).inter
        (measurableSet_eq_fun ((measurable_of_countable d).comp measurable_snd)
          measurable_const)).inter
        (mA.preimage measurable_fst))
  exact Measurable.ite m measurable_const measurable_const

open scoped Classical in
/-- Density of an accepted trace in the test set: holding weights times step rates and terminal
departure rate. -/
def exitBody (C : Rival X) (d : X → Bool) (k : ℕ) {n : ℕ} (A : Set (Trace X n)) (z : Trace X n) :
    ℝ≥0∞ :=
  if z∈accepted d k ∧ z∈A then ENNReal.ofReal
    (holdProd C z*stepProd C.rate z*departure C d (z (Fin.last n)).1) else 0

open scoped Classical in
omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem interior_exit_product (C : Rival X) (d : X → Bool) {n : ℕ} (z : Trace X n) :
    interior C z*ENNReal.ofReal (Real.exp (-exits C (z (Fin.last n)).1*(z (Fin.last n)).2)*
      departure C d (z (Fin.last n)).1)=
      ENNReal.ofReal (holdProd C z*stepProd C.rate z*departure C d (z (Fin.last n)).1) := by
  unfold interior raceWeight nativeRace
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>mul_nonneg (Real.exp_pos _).le (C.nonneg ..)),
    ←ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _=>mul_nonneg (Real.exp_pos _).le
      (C.nonneg ..))),
    Finset.prod_mul_distrib,holdProd,stepProd,Fin.prod_univ_castSucc]
  congr 1
  ring

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem flat_exit_body (C : Rival X) (d : X → Bool) (k : ℕ) {n : ℕ} (A : Set (Trace X n))
    (z : Trace X n) (x : X) :
    flatPay C x (exitRecordPay d k n A) z=if (z 0).1=x then exitBody C d k A z else 0 := by
  unfold flatPay
  by_cases h : (z 0).1=x
  · rw [ite_eq_left h,ite_eq_left h,exitBody]
    by_cases good : z∈accepted d k ∧ z∈A
    · rw [ite_eq_left good]
      by_cases col : d (z (Fin.last n)).1=true
      · have e (j : X) : terminal C z j*exitRecordPay d k n A (z,j)=
              if d j then 0 else raceWeight C (z (Fin.last n)).1 j (z (Fin.last n)).2 := by
          cases hj : d j <;> simp [terminal,exitRecordPay,col,good.1,good.2,hj]
        simp_rw [e]
        let y : Inside d := ⟨(z (Fin.last n)).1,col⟩
        have w := final_rate_factor C d y (z (Fin.last n)).2
        change (∑ j,if d j then 0 else raceWeight C (z (Fin.last n)).1 j (z (Fin.last n)).2)=_ at w
        rw [w,←interior_exit_product]
        simp [departure,col,y]
      · have e (j : X) : exitRecordPay d k n A (z,j)=0 := by simp [exitRecordPay,col]
        simp [e,departure,col]
    · rw [ite_eq_right good]
      have e (j : X) : exitRecordPay d k n A (z,j)=0 :=
        ite_eq_right (fun p=>good ⟨p.1,p.2.2⟩)
      simp [e]
  · simp only [h,ite_false]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem inlet_collect (C : Rival X) (d : X → Bool) (k : ℕ) {n : ℕ} (A : Set (Trace X n)) (z :
    Trace X n) :
    (∑ x : Inside d,ENNReal.ofReal (entering C d x)*flatPay C x (exitRecordPay d k n A) z)=
      A.indicator (fun v=>ENNReal.ofReal (heldDensity C d k v)) z := by
  simp_rw [flat_exit_body C d k A z]
  have p : ∑ x : Inside d,ENNReal.ofReal (entering C d x)*
        (if (z 0).1=(x:X) then exitBody C d k A z else 0)=
      ENNReal.ofReal (entrance C d (z 0).1)*exitBody C d k A z := by
    by_cases gd : d (z 0).1=true
    · let x : Inside d := ⟨(z 0).1,gd⟩
      rw [Finset.sum_eq_single x]
      · simp [entrance,gd,x]
      · intro y _ ne
        have h : (z 0).1≠(y:X) := fun hy=>ne (Subtype.ext hy.symm)
        simp [h]
      · simp
    · have h (x : Inside d) : (z 0).1≠(x:X) := fun q=>gd (q.symm ▸ x.property)
      simp [h,entrance,gd]
  rw [p]
  by_cases hz : z∈A
  · rw [Set.indicator_of_mem hz]
    by_cases a : z∈accepted d k
    · simp [exitBody,heldDensity,a,hz,←ENNReal.ofReal_mul
      (entrance_nn C d _),U12B169.forward,mul_assoc]
    · simp [exitBody,heldDensity,a]
  · simp [exitBody,hz]

open scoped Classical in
omit [DecidableEq X] in
theorem collected_rate_ref (C : Rival X) (d : X → Bool) (k n : ℕ) {A : Set (Trace X n)}
    (mA : MeasurableSet A) :
    (∑ x : Inside d,
        ENNReal.ofReal (entering C d x) * ratePay C (n + 1) x (exitRecordPay d k n A)) =
      ∫⁻ z in A, ENNReal.ofReal (heldDensity C d k z) ∂ref n := by
  classical
  have m (x : Inside d) : Measurable (flatPay C (x : X) (exitRecordPay d k n A)) :=
    flatPay_meas C _ (exitRecord_meas d k n mA)
  simp_rw [fun x : Inside d => ratePay_flat C n (x : X) (exitRecord_meas d k n mA), ←
    lintegral_const_mul _ (m _)]
  let G (x : Inside d) (z : Trace X n) :=
    ENNReal.ofReal (entering C d x) * flatPay C x (exitRecordPay d k n A) z
  have mg (x : Inside d) : Measurable (G x) := measurable_const.mul (m x)
  change (∑ x : Inside d, ∫⁻ z, G x z ∂ref n) = _
  rw [← lintegral_finsetSum (Finset.univ : Finset (Inside d)) (fun x _ => mg x)]
  have v (z : Trace X n) :
    (∑ x : Inside d, G x z) = A.indicator (fun v => ENNReal.ofReal (heldDensity C d k v)) z :=
    inlet_collect C d k A z
  simp_rw [v, lintegral_indicator mA]

open scoped Classical in
omit [DecidableEq X] in
omit [Fintype X] in
omit [MeasurableSingletonClass X] in
theorem reference_restrict_fiber [Finite X] (n : ℕ) {A : Set (Trace X n)} (mA : MeasurableSet A) :
    (allRef (X:=X)).restrict (Sigma.mk n '' A)=(ref n |>.restrict A).map (Sigma.mk n) := by
  classical
  let := Fintype.ofFinite X
  ext S mS
  rw [Measure.restrict_apply mS,Measure.map_apply (measurable_fiber n) mS,
    Measure.restrict_apply ((measurable_fiber n) mS)]
  have eq : S∩Sigma.mk n '' A=Sigma.mk n '' ((Sigma.mk n ⁻¹' S)∩A) := by
    ext p
    constructor
    · rintro ⟨s,z,a,rfl⟩
      exact ⟨z,⟨s,a⟩,rfl⟩
    · rintro ⟨z,⟨s,a⟩,rfl⟩
      exact ⟨s,⟨z,a,rfl⟩⟩
  rw [eq,allRef_fiberImage (((measurable_fiber n) mS).inter mA)]

open scoped Classical in
omit [DecidableEq X] in
theorem heldLaw_fiber (C : Rival X) (d : X → Bool) (k n : ℕ)
    {A : Set (Trace X n)} (mA : MeasurableSet A) :
    U12B169.law C d k (Sigma.mk n '' A)=
      ∫⁻ z in A,ENNReal.ofReal (heldDensity C d k z) ∂ref n := by
  classical
  rw [U12B169.law,withDensity_apply _ (measurable_fiberImage mA),
    reference_restrict_fiber n mA,lintegral_map (density_measurable C d
      k).ennreal_ofReal (measurable_fiber n)]
  rfl

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

open scoped Classical in
include law in
/-- Physical centrally counted observations at each actual stopped
length give the exact CP38 held-reference fiber, without modifying
its waiting coordinate or adding a synthetic endpoint. -/
theorem native_CP38_fiber (seed : X) (d : X → Bool) (k n : ℕ)
    {A : Set (Trace X n)} (mA : MeasurableSet A) :
    (∫⁻ f,nativeCount (opp d) 0
      (pullMark (toOuter d (k-1)) (outerFutureMark (observedStop d k n A))) f ∂P)=
      U12B169.law C d k (Sigma.mk n '' A) := by
  rw [original_physical_rate_density C P law seed d k n mA,
    heldLaw_fiber C d k n mA,collected_rate_ref C d k n mA]

end
end U12B188
