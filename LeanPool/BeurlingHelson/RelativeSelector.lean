/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.RelativeMeasureEntropy

/-! # Relative weak-variance bounds and root potential -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace RelativeSelector
open scoped BigOperators
open MeasureTheory BinaryEntropy RelativeEntropy RelativeMeasureEntropy WeakSelectionCore
    EntropyMeasureSelection
variable {X τ : Type*} [MeasurableSpace X] [Fintype τ] [DecidableEq τ]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- The relative deviation of `a i` from the mixture mean at `x`, and zero when `p i = 0`. -/
def vdev (p : τ → ℝ) (a : τ → X → ℝ) (i : τ) (x : X) : ℝ :=
  if p i=0 then 0 else dev (a i x) (rmean p a x)

omit [DecidableEq τ] in
theorem rmean_measurable (p : τ → ℝ) (a : τ → X → ℝ)
    (ham : ∀ i, Measurable (a i)) : Measurable (rmean p a) := by
  unfold rmean
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (ham i))

omit [DecidableEq τ] [MeasurableSpace X] in
theorem rmean_bounds (p : τ → ℝ) (a : τ → X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (x : X) :
    0≤rmean p a x ∧ rmean p a x≤1 := by
  unfold rmean
  refine ⟨Finset.sum_nonneg (fun i _=>mul_nonneg (hp i) (ha i x).1),?_⟩
  rw [←hp1]
  exact Finset.sum_le_sum (fun i _=>by simpa using mul_le_mul_of_nonneg_left (ha i x).2 (hp i))

omit [DecidableEq τ] [MeasurableSpace X] in
theorem rmean_dom (p : τ → ℝ) (a : τ → X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1) (i : τ) (x : X) :
    p i*a i x≤rmean p a x := by
  unfold rmean
  exact Finset.single_le_sum (fun j _=>mul_nonneg (hp j) (ha j x).1) (Finset.mem_univ i)

omit [DecidableEq τ] in
theorem vdev_measurable (p : τ → ℝ) (a : τ → X → ℝ) (ham : ∀ i, Measurable (a i)) (i : τ) :
    Measurable (vdev p a i) := by
  by_cases hz : p i=0
  · have he : vdev p a i = fun _=>0 := by funext x; simp [vdev,hz]
    rw [he]; exact measurable_const
  · have he : vdev p a i = fun x=>dev (a i x) (rmean p a x) := by funext x; simp [vdev,hz]
    rw [he]
    exact dev_measurable _ _ (ham i) (rmean_measurable p a ham)

omit [DecidableEq τ] [MeasurableSpace X] in
theorem vdev_bound (p : τ → ℝ) (a : τ → X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (i : τ) (x : X) :
    |vdev p a i x|≤1/p i+1 := by
  by_cases hz : p i=0
  · norm_num [vdev,hz]
  · rw [vdev,ite_eq_right hz]
    have h := rmean_bounds p a hp hp1 ha x
    exact dev_bound _ _ _ (ha i x).1 h.1 h.2 (lt_of_le_of_ne (hp i) (Ne.symm hz))
        (rmean_dom p a hp ha i x)

omit [DecidableEq τ] [MeasurableSpace X] in
theorem vdev_center (p : τ → ℝ) (a : τ → X → ℝ) (hp1 : ∑ i, p i = 1) (x : X) :
    ∑ i,p i*vdev p a i x=0 := by
  classical
  by_cases hz : rmean p a x=0
  · simp [vdev,dev,hz]
  · have he (i : τ) : p i*vdev p a i x=p i*(a i x-rmean p a x)/Real.sqrt (rmean p a x) := by
      by_cases hi : p i=0
      · simp [hi]
      · simp [vdev,dev,hi,hz]; ring
    simp_rw [he]
    rw [←Finset.sum_div]
    have h : ∑ i,p i*(a i x-rmean p a x)=0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hp1,one_mul]
      exact sub_self _
    rw [h,zero_div]

private theorem bound_int (f : X → ℝ) (C : ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs] using hb x))

omit [DecidableEq τ] in
theorem vdev_test_integrable (p : τ → ℝ) (a : τ → X → ℝ)
    (h : X → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (ham : ∀ i, Measurable (a i)) (hhm : Measurable h) (hC : 0 ≤ C) (hh : ∀ x, |h x| ≤ C)
    (i : τ) : Integrable (fun x=>h x*vdev p a i x) μ := by
  apply bound_int μ _ (C*(1/p i+1)) (hhm.mul (vdev_measurable p a ham i))
  intro x
  change |h x*vdev p a i x|≤_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hh x) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (vdev_bound p a hp hp1 ha i x) hC)

omit [DecidableEq τ] in
theorem actual_vdev_center (p : τ → ℝ) (a : τ → X → ℝ)
    (h : X → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (ham : ∀ i, Measurable (a i)) (hhm : Measurable h) (hC : 0 ≤ C) (hh : ∀ x, |h x| ≤ C) :
    ∑ i,p i*(∫ x,h x*vdev p a i x ∂μ)=0 := by
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum]
  · have he : (fun x=>∑ i,p i*(h x*vdev p a i x))=fun _=>0 := by
      funext x
      calc
        _ = h x*(∑ i,p i*vdev p a i x) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [vdev_center p a hp1 x,mul_zero]
    simp [he]
  · intro i _
    exact (vdev_test_integrable μ p a h C hp hp1 ha ham hhm hC hh i).const_mul _

omit [DecidableEq τ] [MeasurableSpace X] in
theorem child_mean_dev (p P : τ → ℝ) (a : τ → X → ℝ) (q : ℝ)
    (hq : 0 < q) (hP : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (hdom : ∀ i, q * P i ≤ p i) (x : X) :
    (∑ i,P i*vdev p a i x)=dev (rmean P a x) (rmean p a x) := by
  by_cases hz : rmean p a x=0
  · simp [vdev,dev,hz]
  · have he (i : τ) : P i*vdev p a i x=P i*(a i x-rmean p a x)/Real.sqrt (rmean p a x) := by
      by_cases hi : p i=0
      · have hi0 : P i=0 := by have H := hdom i; rw [hi] at H; nlinarith [hP i]
        simp [hi0]
      · simp [vdev,dev,hi,hz]; ring
    simp_rw [he]
    rw [←Finset.sum_div,dev,ite_eq_right hz]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hP1,one_mul]
    rfl

omit [DecidableEq τ] in
theorem actual_child_mean_dev (p P : τ → ℝ) (a : τ → X → ℝ) (q : ℝ)
    (hq : 0 < q) (hP : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (hdom : ∀ i, q * P i ≤ p i)
    (h : X → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ha : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (ham : ∀ i, Measurable (a i)) (hhm : Measurable h) (hC : 0 ≤ C) (hh : ∀ x, |h x| ≤ C) :
    (∑ i,P i*(∫ x,h x*vdev p a i x ∂μ)) =
    ∫ x,h x*dev (rmean P a x) (rmean p a x) ∂μ := by
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with x
    calc
       _ = h x*(∑ i,P i*vdev p a i x) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
       _ = _ := by rw [child_mean_dev p P a q hq hP hP1 hdom x]
  · intro i _
    exact (vdev_test_integrable μ p a h C hp hp1 ha ham hhm hC hh i).const_mul _

variable {β : Type*} [Fintype β]

omit [DecidableEq τ] [MeasurableSpace X] in
theorem relative_barycenter (q : β → ℝ) (P : β → τ → ℝ) (p : τ → ℝ) (a : τ → X → ℝ)
    (h : ∀ i, ∑ j, q j * P j i = p i) (x : X) :
    ∑ j,q j*rmean (P j) a x=rmean p a x := by
  unfold rmean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j,(q j*P j i)*a i x := by apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [←Finset.sum_mul,h]

omit [DecidableEq τ] [MeasurableSpace X] in
theorem divg_barycenter (q : β → ℝ) (u : β → X → ℝ) (w : X → ℝ)
    (hq1 : ∑ j, q j = 1) (hmean : ∀ x, ∑ j, q j * u j x = w x) (x : X) :
    ∑ j,q j*divg (u j x) (w x)=Real.sqrt (w x)-(∑ j,q j*Real.sqrt (u j x)) := by
  by_cases hz : w x=0
  · simp [divg,dev,hz]
  · have he (j : β) : q j*divg (u j x) (w x)=q j*Real.sqrt (w x)+
        (q j*u j x-q j*w x)/(2*Real.sqrt (w x))-q j*Real.sqrt (u j x) := by
      simp [divg,dev,hz]; ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.sum_mul,hq1,one_mul,one_mul,hmean x,sub_self,zero_div,add_zero]

omit [DecidableEq τ] [Fintype τ] in
theorem actual_divg_barycenter (q : β → ℝ) (u : β → X → ℝ) (w : X → ℝ)
    (hq : ∀ j, 0 < q j) (hq1 : ∑ j, q j = 1)
    (hmean : ∀ x, ∑ j, q j * u j x = w x)
    (hu : ∀ j, Measurable (u j)) (hw : Measurable w)
    (hub : ∀ j x, 0 ≤ u j x ∧ u j x ≤ 1) (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ j,q j*(∫ x,divg (u j x) (w x) ∂μ))=
    (∫ x,Real.sqrt (w x) ∂μ)-∑ j,q j*(∫ x,Real.sqrt (u j x) ∂μ) := by
  have hdom (j : β) (x : X) : q j*u j x≤w x := by
    rw [←hmean x]
    exact Finset.single_le_sum (fun k _=>mul_nonneg (hq k).le (hub k x).1) (Finset.mem_univ j)
  have hdivI (j : β) : Integrable (fun x=>divg (u j x) (w x)) μ :=
    bound_int μ _ _ (divg_measurable _ _ (hu j) hw) (fun x=>
      divg_bound _ _ _ (hub j x).1 (hub j x).2 (hwb x).1 (hwb x).2 (hq j) (hdom j x))
  have hsqrtI (f : X → ℝ) (hf : Measurable f) (hb : ∀ x,0≤f x ∧ f x≤1) :
      Integrable (fun x=>Real.sqrt (f x)) μ := by
    apply bound_int μ _ 1 hf.sqrt
    intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [(hb x).2]⟩
  have huI : ∀ j,Integrable (fun x=>Real.sqrt (u j x)) μ := fun j=>hsqrtI _ (hu j) (hub j)
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum,←integral_finsetSum,←integral_sub]
  · apply integral_congr_ae
    filter_upwards [] with x
    exact divg_barycenter q u w hq1 hmean x
  · exact hsqrtI _ hw hwb
  · exact integrable_finsetSum _ (fun j _=>(huI j).const_mul _)
  · intro j _
    exact (huI j).const_mul _
  · intro j _
    exact (hdivI j).const_mul _

/-- The integral `∫ √(a x) ∂μ`. -/
def rootPotential (a : X → ℝ) : ℝ := ∫ x,Real.sqrt (a x) ∂μ

/-- Every bounded real test with `∫ h^2 ≤ M` has `p`-averaged squared pairing with the relative
deviations at most `ε`. -/
def relWeak (p : τ → ℝ) (a : τ → X → ℝ) (M ε : ℝ) : Prop :=
  ∀ (h : X → ℝ), Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,|h x|≤C) →
    (∫ x,(h x)^2 ∂μ)≤M →
      (∑ i,p i*(∫ x,h x*vdev p a i x ∂μ)^2)≤ε

omit [DecidableEq τ] in
theorem rootPotential_bounds (w : X → ℝ) (M : ℝ) (hμM : μ.real Set.univ ≤ M)
    (hw : Measurable w) (hwb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    0≤rootPotential μ w ∧ rootPotential μ w≤M := by
  unfold rootPotential
  have hb (x : X) : Real.sqrt (w x)≤1 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [(hwb x).2]⟩
  have hI : Integrable (fun x=>Real.sqrt (w x)) μ := bound_int μ _ 1 hw.sqrt
    (fun x=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hb x)
  refine ⟨integral_nonneg (fun x=>Real.sqrt_nonneg _),?_⟩
  calc
    _ ≤ ∫ _ : X,(1:ℝ) ∂μ := integral_mono hI (integrable_const 1) hb
    _ ≤ M := by simpa using hμM

omit [DecidableEq τ] in
theorem rootPotential_concave (q : τ → ℝ) (a : τ → X → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (ha : ∀ j, Measurable (a j)) (hab : ∀ j x, 0 ≤ a j x ∧ a j x ≤ 1) :
    (∑ j,q j*rootPotential μ (a j))≤rootPotential μ (rmean q a) := by
  have hpt (x : X) : (∑ j,q j*Real.sqrt (a j x))≤Real.sqrt (rmean q a x) := by
    apply (Real.le_sqrt (Finset.sum_nonneg (fun j _=>mul_nonneg (hq j) (Real.sqrt_nonneg _)))
      (rmean_bounds q a hq hq1 hab x).1).2
    have hid : ∑ j,q j*(Real.sqrt (a j x)-(∑ k,q k*Real.sqrt (a k x)))^2 ≥0 :=
      Finset.sum_nonneg (fun j _=>mul_nonneg (hq j) (sq_nonneg _))
    let z := ∑ k,q k*Real.sqrt (a k x)
    change 0≤∑ j,q j*(Real.sqrt (a j x)-z)^2 at hid
    have he (j : τ) : q j*(Real.sqrt (a j x)-z)^2 = q j*a j x -2*z*(q j*Real.sqrt (a j x)) +q
        j*z^2 := by
      rw [sub_sq,Real.sq_sqrt (hab j x).1]
      ring
    simp_rw [he] at hid
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hq1,one_mul]
        at hid
    change _ ≤ rmean q a x
    change 0≤rmean q a x-2*z*z+z^2 at hid
    change z^2≤_
    nlinarith
  have hi (j : τ) : Integrable (fun x=>Real.sqrt (a j x)) μ := by
    apply bound_int μ _ 1 (ha j).sqrt
    intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [(hab j x).2]⟩
  have hmI : Integrable (fun x=>Real.sqrt (rmean q a x)) μ := by
    apply bound_int μ _ 1 (rmean_measurable q a ha).sqrt
    intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by nlinarith [(rmean_bounds q a hq hq1 hab x).2]⟩
  unfold rootPotential
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum]
  · exact integral_mono (integrable_finsetSum _ (fun j _=>(hi j).const_mul _)) hmI hpt
  · intro j _
    exact (hi j).const_mul _

theorem relative_binary_split (a : τ → X → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) (ham : ∀ i, Measurable (a i))
    (hab : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (hbad : ¬relWeak μ (uniformOn S) a M ε) :
    ∃ (A : Finset τ), let bin : τ → Bool := fun i=>decide (i∈A)
      let Q := childProb S bin
      let w := rmean (uniformOn S) a
      let u := fun j : ↥(S.image bin)=>rmean (uniformOn (child S bin j.val)) a
      (S.image bin=Finset.univ) ∧
      (∑ j,Q j*(-Real.log (Q j))) ≤ (1024*M/ε)*(rootPotential μ w-∑ j,Q j*rootPotential μ (u j)) :=
          by
  classical
  unfold relWeak at hbad
  push Not at hbad
  obtain ⟨h,hhm,⟨C,hC,hh⟩,henergy,hvar⟩ := hbad
  let p := uniformOn S
  let Xv := fun i=>∫ x,h x*vdev p a i x ∂μ
  let V := ∑ i,p i*(Xv i)^2
  have hp : ∀ i,0≤p i := uniformOn_nonneg _
  have hp1 : ∑ i,p i=1 := uniformOn_sum _ hS
  have hV : ε<V := hvar
  have hc : ∑ i,p i*Xv i=0 := actual_vdev_center μ p a h C hp hp1 hab ham hhm hC hh
  let B := ∑ i,|Xv i|
  have hB (i : τ) : |Xv i|≤B := Finset.single_le_sum (fun j _=>abs_nonneg (Xv j))
      (Finset.mem_univ i)
  obtain ⟨sgn,t,k,hsgn,ht,hcut⟩ := relative_tail_cut p Xv hp hp1 hc V (hε.trans hV) rfl B hB
  let A := tail (fun i=>sgn*Xv i) t
  let q := BinaryEntropy.mass p A
  change 0<q ∧ q<1 ∧ (1:ℝ)≤2^k*q ∧ V*((k:ℝ)+2)/128≤t^2*Real.sqrt q at hcut
  obtain ⟨hq0,hq1,hdyad,hthr⟩ := hcut
  let bin : τ → Bool := fun i=>decide (i∈A)
  have hfull : S.image bin=Finset.univ := bool_image_full S A hS q rfl hq0 hq1
  let bt : ↥(S.image bin) := ⟨true,by rw [hfull]; simp⟩
  let bf : ↥(S.image bin) := ⟨false,by rw [hfull]; simp⟩
  let Q := childProb S bin
  let P := fun j : ↥(S.image bin)=>uniformOn (child S bin j.val)
  let w := rmean p a
  let u := fun j : ↥(S.image bin)=>rmean (P j) a
  have hQ0 : ∀ j,0≤Q j := childProb_nonneg S bin
  have hQ1 : ∑ j,Q j=1 := childProb_sum S hS bin
  have hQ (j : ↥(S.image bin)) : 0<Q j := by
    have ht' := (child_nonempty S bin j).card_pos
    have hs' := hS.card_pos
    unfold Q childProb
    positivity
  have hQt : Q bt=q := by
    change ((child S bin true).card:ℝ)/(S.card:ℝ)=q
    rw [true_child]
    exact (uniform_mass_inter S A).symm
  have hQf : Q bf=1-q := by
    have he := image_bool_sum S A hfull Q bt bf rfl rfl
    rw [hQ1,hQt] at he
    linarith
  have hP (j : ↥(S.image bin)) : ∀ i,0≤P j i := uniformOn_nonneg _
  have hP1 (j : ↥(S.image bin)) : ∑ i,P j i=1 := uniformOn_sum _ (child_nonempty S bin j)
  have hdom (j : ↥(S.image bin)) (i : τ) : Q j*P j i≤p i := by
    change childProb S bin j*uniformOn (child S bin j.val) i≤uniformOn S i
    rw [child_weight_product S hS bin j i]
    split <;> simp [uniformOn_nonneg]
  have hmean (x : X) : ∑ j,Q j*u j x=w x := by
    apply relative_barycenter Q P p a
    intro i
    exact child_weight_sum S hS bin i
  have hwM : Measurable w := rmean_measurable p a ham
  have huM (j : ↥(S.image bin)) : Measurable (u j) := rmean_measurable (P j) a ham
  have hwb (x : X) : 0≤w x ∧ w x≤1 := rmean_bounds p a hp hp1 hab x
  have hub (j : ↥(S.image bin)) (x : X) : 0≤u j x ∧ u j x≤1 :=
    rmean_bounds (P j) a (hP j) (hP1 j) hab x
  have hvtrue : t≤∑ i,P bt i*(sgn*Xv i) := by
    calc
      t = ∑ i,P bt i*t := by rw [←Finset.sum_mul,hP1 bt,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i∈child S bin true
        · have hia : i∈A := by rw [true_child] at hi; exact (Finset.mem_inter.mp hi).2
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hia).2 (hP bt i)
        · have hz : P bt i=0 := by simp [P,bt,uniformOn,hi]
          rw [hz,zero_mul,zero_mul]
  have htrue : (∑ i,P bt i*(sgn*Xv i))=sgn*(∫ x,h x*dev (u bt x) (w x) ∂μ) := by
    calc
      _ = sgn*(∑ i,P bt i*Xv i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by
        congr 1
        exact actual_child_mean_dev μ p (P bt) a (Q bt) (hQ bt) (hP bt) (hP1 bt) (hdom bt)
          h C hp hp1 hab ham hhm hC hh
  have htest : t≤ |∫ x,h x*dev (u bt x) (w x) ∂μ| := by
    rw [htrue] at hvtrue
    rcases hsgn with hs|hs
    · rw [hs,one_mul] at hvtrue; exact hvtrue.trans (le_abs_self _)
    · rw [hs,neg_one_mul] at hvtrue; exact hvtrue.trans (neg_le_abs _)
  have hdomw (j : ↥(S.image bin)) (x : X) : Q j*u j x≤w x := by
    rw [←hmean x]
    exact Finset.single_le_sum (fun z _=>mul_nonneg (hQ0 z) (hub z x).1) (Finset.mem_univ j)
  have hchild := actual_relative_child_price μ (u bt) w h q M t C (huM bt) hwM hhm
    (hub bt) hwb hC hh hM henergy hq0 hq1.le (fun x=>by rw [←hQt]; exact hdomw bt x) ht.le htest
  let D := rootPotential μ w-∑ j,Q j*rootPotential μ (u j)
  have hDeq : (∑ j,Q j*(∫ x,divg (u j x) (w x) ∂μ))=D :=
    actual_divg_barycenter μ Q u w hQ hQ1 hmean huM hwM hub hwb
  have hnonneg (j : ↥(S.image bin)) : 0≤∫ x,divg (u j x) (w x) ∂μ :=
    integral_nonneg (fun x=>divergence_nonneg _ _ _ (hub j x).1 (hwb x).1 (hQ j) (hdomw j x))
  have hD : q*(Real.sqrt q*t^2/(8*M))≤D := by
    calc
      _ ≤ Q bt*(∫ x,divg (u bt x) (w x) ∂μ) := by
          rw [hQt]
          exact mul_le_mul_of_nonneg_left hchild
            hq0.le
      _ ≤ ∑ j,Q j*(∫ x,divg (u j x) (w x) ∂μ) :=
        Finset.single_le_sum (fun j _=>mul_nonneg (hQ0 j) (hnonneg j)) (Finset.mem_univ bt)
      _ = _ := hDeq
  have hD0 : 0≤D := le_trans (by positivity) hD
  have hent : ∑ j,Q j*(-Real.log (Q j))=binaryEntropy q := by
    rw [image_bool_sum S A hfull _ bt bf rfl rfl,hQt,hQf]
    unfold binaryEntropy; ring
  have hprice := relative_entropy_price q V t k hq0 hq1 (hε.trans hV) hdyad hthr
  have hV0 : 0<V := hε.trans hV
  have hΔ : q*t^2*Real.sqrt q≤8*M*D := by
    have z := (div_le_iff₀ (by positivity :0<8*M)).mp (show q*(Real.sqrt q*t^2)/(8*M)≤D by
      simpa only [mul_div_assoc] using hD)
    nlinarith
  have he : (128/V)*(8*M*D)≤(1024*M/ε)*D := by
    have he' : 128/V≤128/ε := by
      exact (div_le_div_iff₀ hV0 hε).2 (by linarith)
    calc
      _ ≤ (128/ε)*(8*M*D) := mul_le_mul_of_nonneg_right he' (by positivity)
      _ = _ := by ring
  refine ⟨A,hfull,?_⟩
  change (∑ j,Q j*(-Real.log (Q j)))≤(1024*M/ε)*D
  rw [hent]
  exact hprice.trans ((mul_le_mul_of_nonneg_left hΔ (by positivity)).trans he)

omit [DecidableEq τ] in
theorem rootPotential_lower (p : τ → ℝ) (a : τ → X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ham : ∀ i, Measurable (a i)) (hab : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (s : ℝ) (hs : ∀ i, s ≤ rootPotential μ (a i)) :
    s≤rootPotential μ (rmean p a) := by
  calc
    s = ∑ i,p i*s := by rw [←Finset.sum_mul,hp1,one_mul]
    _ ≤ ∑ i,p i*rootPotential μ (a i) := Finset.sum_le_sum
      (fun i _=>mul_le_mul_of_nonneg_left (hs i) (hp i))
    _ ≤ _ := rootPotential_concave μ p a hp hp1 ham hab

omit [DecidableEq τ] in
theorem log_slack_price (q y : τ → ℝ) (x : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hx : 0 < x) (hy : ∀ i, 0 < y i) :
    (x-∑ i,q i*y i)/x≤Real.log x-∑ i,q i*Real.log (y i) := by
  have hterm (i : τ) : Real.log x-Real.log (y i)≥(x-y i)/x := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hy i) hx)
    rw [Real.log_div (hy i).ne' hx.ne'] at hh
    have he : (x-y i)/x = 1-y i/x := by field_simp
    rw [he]
    linarith
  have he := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset τ)) =>
    mul_le_mul_of_nonneg_left (hterm i) (hq i))
  have hleft : (∑ i,q i*((x-y i)/x))=(x-∑ i,q i*y i)/x := by
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hq1,one_mul]
  have hright : (∑ i,q i*(Real.log x-Real.log (y i)))=Real.log x-∑ i,q i*Real.log (y i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hq1,one_mul]
  rwa [hleft,hright] at he

theorem actual_adaptive_relative_selection_real (a : τ → X → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M θ η s : ℝ) (hM : 0 < M) (hθ : 0 < θ) (hη : 0 < η) (hs0 : 0 ≤ s)
    (hμM : μ.real Set.univ ≤ M)
    (ham : ∀ i, Measurable (a i)) (hab : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (hs : ∀ i, s ≤ rootPotential μ (a i)) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧
      relWeak μ (uniformOn T) a M (θ*(rootPotential μ (rmean (uniformOn T) a)-s+η)/8) ∧
      Real.exp (-(8192*M/θ)*Real.log ((M+η)/η))≤(T.card:ℝ)/(S.card:ℝ) := by
  classical
  let slack := fun (F : Finset τ)=>rootPotential μ (rmean (uniformOn F) a)-s+η
  let E := fun (F : Finset τ)=>if F.Nonempty then Real.log (M+η)-Real.log (slack F) else 0
  let good := fun (F : Finset τ)=>relWeak μ (uniformOn F) a M (θ*slack F/8)
  let C := 8192*M/θ
  let B := Real.log ((M+η)/η)
  have hC : 0≤C := by dsimp [C]; positivity
  have hB : 0≤B := Real.log_nonneg ((le_div_iff₀ hη).2 (by linarith))
  have hslack (F : Finset τ) (hF : F.Nonempty) : η≤slack F ∧ slack F≤M+η := by
    have hw := rmean_measurable (uniformOn F) a ham
    have hwb := rmean_bounds (uniformOn F) a (uniformOn_nonneg _) (uniformOn_sum F hF) hab
    have hlow := rootPotential_lower μ (uniformOn F) a (uniformOn_nonneg _) (uniformOn_sum F hF)
        ham hab s hs
    have hhigh := (rootPotential_bounds μ _ M hμM hw hwb).2
    dsimp [slack]
    constructor <;> linarith
  have hE (F : Finset τ) : 0≤E F ∧ E F≤B := by
    by_cases hF : F.Nonempty
    · have hS' := hslack F hF
      have hsl0 := hη.trans_le hS'.1
      have h1 := Real.log_le_log hsl0 hS'.2
      have h2 := Real.log_le_log hη hS'.1
      dsimp [E,B]
      rw [ite_eq_left hF,Real.log_div (by positivity : (M+η)≠0) hη.ne']
      constructor <;> linarith
    · simp [E,hF,hB]
  have step (F : Finset τ) (hF : F.Nonempty) (hbad : ¬good F) :
      ∃ U : Finset τ,U.Nonempty ∧ U⊂F ∧ Real.log ((F.card:ℝ)/(U.card:ℝ))≤C*(E U-E F) := by
    let ε := θ*slack F/8
    have hsl0 : 0<slack F := hη.trans_le (hslack F hF).1
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨A,hAF,hprice⟩ := relative_binary_split μ a F hF M ε hM hε ham hab hbad
    let bin : τ → Bool := fun i=>decide (i∈A)
    let Q := childProb F bin
    let U := fun j : ↥(F.image bin)=>child F bin j.val
    let y := fun j : ↥(F.image bin)=>slack (U j)
    have hQ : ∀ j,0≤Q j := childProb_nonneg F bin
    have hQ1 : ∑ j,Q j=1 := childProb_sum F hF bin
    have hU (j : ↥(F.image bin)) : (U j).Nonempty := child_nonempty F bin j
    have hy (j : ↥(F.image bin)) : 0<y j := hη.trans_le (hslack (U j) (hU j)).1
    have hlog := log_slack_price Q y (slack F) hQ hQ1 hsl0 hy
    have hΔ : slack F-∑ j,Q j*y j=
        rootPotential μ (rmean (uniformOn F) a)-∑ j,Q j*rootPotential μ
            (rmean (uniformOn (U j)) a) := by
      dsimp [slack,y]
      have hQ1' : ∑ i ∈ (F.image bin).attach,Q i=1 := hQ1
      simp_rw [mul_add,mul_sub]
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,hQ1',
          one_mul,one_mul]
      ring
    have hprice' : (∑ j,Q j*(-Real.log (Q j)))≤
        ∑ j,Q j*(C*(E (U j)-E F)) := by
      have H : (∑ j,Q j*(-Real.log (Q j)))≤C*((slack F-∑ j,Q j*y j)/slack F) := by
        change (∑ j,Q j*(-Real.log (Q j)))≤(1024*M/ε)*
          (rootPotential μ (rmean (uniformOn F) a)-∑ j,Q j*rootPotential μ
              (rmean (uniformOn (U j)) a)) at hprice
        rw [←hΔ] at hprice
        have he : (1024*M/ε)*(slack F-∑ j,Q j*y j)=C*((slack F-∑ j,Q j*y j)/slack F) := by
          dsimp [ε,C]
          field_simp
          ring
        rwa [he] at hprice
      have he : (∑ j,Q j*(C*(E (U j)-E F)))=
          C*(Real.log (slack F)-∑ j,Q j*Real.log (y j)) := by
        have hej (j : ↥(F.image bin)) : E (U j)-E F=Real.log (slack F)-Real.log (y j) := by
          dsimp [E,y]
          rw [ite_eq_left (hU j),ite_eq_left hF]
          ring
        simp_rw [hej]
        have he' : (∑ j,Q j*(C*(Real.log (slack F)-Real.log (y j))))=
            ∑ j,C*(Q j*(Real.log (slack F)-Real.log (y j))) := by
          apply Finset.sum_congr rfl; intro j _; ring
        rw [he',←Finset.mul_sum]
        congr 1
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,←Finset.sum_mul,hQ1,one_mul]
      rw [he]
      exact H.trans (mul_le_mul_of_nonneg_left hlog hC)
    obtain ⟨j,hj,hjprice⟩ := exists_priced_child Q (fun j=>E (U j)) (E F) C hQ hQ1 hprice'
    have hsub : U j⊆F := Finset.filter_subset _ _
    have hss : U j⊂F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
      intro he
      let b : Bool := !j.val
      have hb : b∈F.image bin := by rw [hAF]; exact Finset.mem_univ _
      obtain ⟨t,ht,hbt⟩ := Finset.mem_image.mp hb
      have hUj : t∈U j := by rw [he]; exact ht
      have ht' : bin t=j.val := (Finset.mem_filter.mp hUj).2
      rw [ht'] at hbt
      dsimp [b] at hbt
      cases hval : j.val <;>
          simp only [hval,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false] at hbt
    have hlogU : Real.log ((F.card:ℝ)/((U j).card:ℝ))=-Real.log (Q j) := by
      change Real.log ((F.card:ℝ)/((U j).card:ℝ))=-Real.log (((U j).card:ℝ)/(F.card:ℝ))
      rw [show (F.card:ℝ)/((U j).card:ℝ)=(((U j).card:ℝ)/(F.card:ℝ))⁻¹ by field_simp,Real.log_inv]
    exact ⟨U j,hU j,hss,by rw [hlogU]; exact hjprice⟩
  obtain ⟨T,hT,hsub,hgood,hfrac⟩ := entropy_descent_fraction good E C B hC hE step S hS
  exact ⟨T,hT,hsub,hgood,hfrac⟩

/-- The complex-test version of `relWeak`, over bounded measurable `h` with `∫ ‖h‖^2 ≤ M`. -/
def relWeakComplex (p : τ → ℝ) (a : τ → X → ℝ) (M ε : ℝ) : Prop :=
  ∀ (h : X → ℂ), Measurable h → (∃ C : ℝ,0≤C ∧ ∀ x,‖h x‖≤C) →
    (∫ x,‖h x‖^2 ∂μ)≤M →
      (∑ i,p i*‖∫ x,h x*(vdev p a i x : ℂ) ∂μ‖^2)≤ε

omit [DecidableEq τ] in
theorem relative_real_to_complex (p : τ → ℝ) (a : τ → X → ℝ) (M ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ham : ∀ i, Measurable (a i)) (hab : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (H : relWeak μ p a M ε) : relWeakComplex μ p a M (2*ε) := by
  intro h hhM hhb hen
  obtain ⟨C,hC,hh⟩ := hhb
  let hr := fun x=>(h x).re
  let hi := fun x=>(h x).im
  have hrM : Measurable hr := Complex.continuous_re.measurable.comp hhM
  have hiM : Measurable hi := Complex.continuous_im.measurable.comp hhM
  have hrb (x : X) : |hr x|≤C := (Complex.abs_re_le_norm _).trans (hh x)
  have hib (x : X) : |hi x|≤C := (Complex.abs_im_le_norm _).trans (hh x)
  have hsqI : Integrable (fun x=>‖h x‖^2) μ := by
    apply bound_int μ _ (C^2) (hhM.norm.pow_const 2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hh x)
  have hcoordI (k : X → ℝ) (hkM : Measurable k) (hkb : ∀ x,|k x|≤C) :
      Integrable (fun x=>(k x)^2) μ := by
    apply bound_int μ _ (C^2) (hkM.pow_const 2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hC).mpr (hkb x)
  have hEr : (∫ x,(hr x)^2 ∂μ)≤M := by
    apply le_trans (integral_mono (hcoordI hr hrM hrb) hsqI _) hen
    intro x
    exact le_of_sub_nonneg
        (by rw [show ‖h x‖^2-hr x^2=(h x).im^2 from Complex.sq_norm_sub_sq_re _]; positivity)
  have hEi : (∫ x,(hi x)^2 ∂μ)≤M := by
    apply le_trans (integral_mono (hcoordI hi hiM hib) hsqI _) hen
    intro x
    exact le_of_sub_nonneg
        (by rw [show ‖h x‖^2-hi x^2=(h x).re^2 from Complex.sq_norm_sub_sq_im _]; positivity)
  have hrV := H hr hrM ⟨C,hC,hrb⟩ hEr
  have hiV := H hi hiM ⟨C,hC,hib⟩ hEi
  have hI (i : τ) : Integrable (fun x=>h x*(vdev p a i x : ℂ)) μ := by
    have hm : Measurable (fun x=>h x*(vdev p a i x : ℂ)) :=
      hhM.mul (Complex.continuous_ofReal.measurable.comp (vdev_measurable p a ham i))
    apply (integrable_const (C*(1/p i+1))).mono' hm.aestronglyMeasurable
    filter_upwards [] with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hh x) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (vdev_bound p a hp hp1 hab i x) hC)
  have hRe (i : τ) : (∫ x,h x*(vdev p a i x : ℂ) ∂μ).re=
      ∫ x,hr x*vdev p a i x ∂μ := by
    have he := (integral_re (hI i)).symm
    change (∫ x,h x*(vdev p a i x : ℂ) ∂μ).re =
      ∫ x,(h x*(vdev p a i x : ℂ)).re ∂μ at he
    rw [he]
    congr with x
    simp [hr,Complex.mul_re]
  have hIm (i : τ) : (∫ x,h x*(vdev p a i x : ℂ) ∂μ).im=
      ∫ x,hi x*vdev p a i x ∂μ := by
    have he := (integral_im (hI i)).symm
    change (∫ x,h x*(vdev p a i x : ℂ) ∂μ).im =
      ∫ x,(h x*(vdev p a i x : ℂ)).im ∂μ at he
    rw [he]
    congr with x
    simp [hi,Complex.mul_im]
  have hs (i : τ) : p i*‖∫ x,h x*(vdev p a i x : ℂ) ∂μ‖^2 =
      p i*(∫ x,hr x*vdev p a i x ∂μ)^2+p i*(∫ x,hi x*vdev p a i x ∂μ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hRe,hIm]
    ring
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  linarith

/-- Literal complex-test adaptive relative selector of the strongest written
proof, on arbitrary finite positive measure. All bounded L² test directions,
not merely unit sup norm, are quantified. -/
theorem actual_adaptive_relative_selection (a : τ → X → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M θ η s : ℝ) (hM : 0 < M) (hθ : 0 < θ) (hη : 0 < η) (hs0 : 0 ≤ s)
    (hμM : μ.real Set.univ ≤ M)
    (ham : ∀ i, Measurable (a i)) (hab : ∀ i x, 0 ≤ a i x ∧ a i x ≤ 1)
    (hs : ∀ i, s ≤ rootPotential μ (a i)) :
    ∃ T : Finset τ, T.Nonempty ∧ T⊆S ∧
      relWeakComplex μ (uniformOn T) a M (θ*(rootPotential μ (rmean (uniformOn T) a)-s+η)/4) ∧
      Real.exp (-(8192*M/θ)*Real.log ((M+η)/η))≤(T.card:ℝ)/(S.card:ℝ) := by
  obtain ⟨T,hT,hsub,hweak,hfrac⟩ := actual_adaptive_relative_selection_real μ a S hS
    M θ η s hM hθ hη hs0 hμM ham hab hs
  have hc := relative_real_to_complex μ (uniformOn T) a M _ (uniformOn_nonneg _)
      (uniformOn_sum _ hT) ham hab hweak
  have he : 2*(θ*(rootPotential μ (rmean (uniformOn T) a)-s+η)/8)=
      θ*(rootPotential μ (rmean (uniformOn T) a)-s+η)/4 := by ring
  rw [he] at hc
  exact ⟨T,hT,hsub,hc,hfrac⟩

end RelativeSelector


end
end FourierBank
