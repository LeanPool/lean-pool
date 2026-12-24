/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B172.Shear

/-! Exact native first microscopic race, joined to the original
pinned movie at any real physical start time. -/

@[expose] public section
namespace U12B172
open Set MeasureTheory A62U12.Ideal A62U12.Flow Matrix Filter
open A62U12.Path
open scoped Matrix.Norms.Operator ENNReal Topology
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)

/-- Boolean test isolating the single microstate `x`. -/
def atMicro (x : X) (i : X) : Bool := decide (i=x)
/-- The microstate viewed as an element of its own singleton color region. -/
def seed (x : X) : Inside (atMicro x) := ⟨x,by simp [atMicro]⟩
/-- First-jump density to destination `y` at delay `s` from state `x`. -/
def nativeRace (x y : X) (s : ℝ) := Real.exp (-exits C x*s)*C.rate x y

theorem singleton_live (x : X) (t : ℝ) :
    liveK C (atMicro x) t (seed x) (seed x)=Real.exp (-exits C x*t) := by
  have eq : (∑ j,jumpTo C (atMicro x) j)=0 := by
    ext i j
    have hi : (i:X)=x := by simpa [atMicro] using i.property
    have hj : (j:X)=x := by simpa [atMicro] using j.property
    simp [Matrix.sum_apply,jumpTo,hi,hj,C.loop]
  rw [liveK,←split_killed C (atMicro x),eq, add_zero,frozen_form,diagonal_apply_eq]
  rfl

omit [Fintype X] in
theorem only_micro (x : X) (y : Inside (atMicro x)) : y=seed x :=
  Subtype.ext (by
    change (y:X)=x
    simpa [atMicro] using y.property)

theorem race_exit_density (x y : X) (s : ℝ) :
    escapeK C (atMicro x) s (seed x) y=nativeRace C x y s := by
  unfold escapeK
  rw [Finset.sum_eq_single (seed x)]
  · rw [singleton_live]
    by_cases h : y=x
    · subst y
      simp [atMicro,nativeRace,C.loop]
    · simp [atMicro,h,seed,nativeRace]
  · intro a _ ha
    exact (ha (only_micro x a)).elim
  · simp

theorem race_wait_density (x : X) (a T : ℝ) :
    mix C (atMicro x) a T (seed x) (fun _=>1)=Real.exp (-exits C x*(T-a)) := by
  unfold mix
  rw [Finset.sum_eq_single (seed x)]
  · simp [singleton_live]
  · intro j _ h
    exact (h (only_micro x j)).elim
  · simp

variable [MeasurableSpace X] [MeasurableSingletonClass X]
variable (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
/-- The *unmodified microscopic* movie is one literal exponential race
followed by the actual pinned continuation (or the original no-jump atom). -/
theorem actual_microscopic_ray (a T : ℝ) (ha : a ≤ T) (x : X) :
    (pinned C P a x).map (ray (Icc a T) ∘ observeReg id)=
      ENNReal.ofReal (Real.exp (-exits C x*(T-a))) • Measure.dirac (fun _ : Icc a T=>x)+
      ∑ e,markedBranch C (atMicro x) P id x a T (seed x) e := by
  have f (i : Inside (atMicro x)) : id (i:X)=x := by simpa [atMicro] using i.property
  rw [←race_wait_density C x a T]
  exact actual_ray_law C (atMicro x) P law id x f a T ha (seed x)

include law in
/-- The literal exponential first-jump clock and true successor from
the microscopic finite native path, not just its generator slope. -/
theorem actual_first_jump (T : ℝ) (hT : 0 ≤ T) (x e : X) {E : Set ℝ} (mE : MeasurableSet E) :
    ((pinned C P 0 x).map (emitted (atMicro x) T (seed x))) (caught T x e E)=
      ∫⁻ s in E ∩ Ioo 0 T,ENNReal.ofReal (nativeRace C x e s) := by
  change ((pinned C P 0 (seed x : X)).map (emitted (atMicro x) T (seed x)))
    (caught T (seed x : X) e E)=_
  rw [stopped_clock C (atMicro x) P law T hT (seed x) e mE]
  simp_rw [race_exit_density C x e]

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem race_integrable (x e : X) :
    IntegrableOn (nativeRace C x e) (Ioi 0) := by
  have p : -exits C x<0 := neg_neg_of_pos (C.live x)
  exact (integrableOn_exp_mul_Ioi p 0).mul_const _

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem entire_race_mass (x e : X) :
    (∫ t in Ioi (0:ℝ),nativeRace C x e t)=C.rate x e/exits C x := by
  unfold nativeRace
  rw [integral_mul_const,integral_exp_mul_Ioi (a:=-exits C x) (neg_neg_of_pos (C.live x)) 0]
  simp [div_eq_mul_inv,mul_comm]

include law in
/-- On the actual pinned path, removing the physical horizon exhausts
precisely the embedded microscopic jump kernel q_xe/exit_x. -/
theorem actual_first_jump_unbounded (x e : X) :
    Tendsto (fun T=>((pinned C P 0 x).map (emitted (atMicro x) T (seed x)))
      (caught T x e univ)) atTop (𝓝 (ENNReal.ofReal (C.rate x e/exits C x))) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 (race_integrable C x e) tendsto_id
  rw [entire_race_mass C x e] at h
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  change ENNReal.ofReal (∫ s in 0..T,nativeRace C x e s)=_
  rw [actual_first_jump C P law T hT x e MeasurableSet.univ,univ_inter,
    intervalIntegral.integral_of_le hT,ofReal_integral_eq_lintegral_ofReal,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · have cont : Continuous (nativeRace C x e) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    exact (cont.intervalIntegrable 0 T).1
  · exact Filter.Eventually.of_forall (fun s=>mul_nonneg (Real.exp_pos _).le (C.nonneg ..))

/-- Paths starting at `x` whose first detected jump before the horizon goes to `e`. -/
def firstDirected (T : ℝ) (x e : X) : Set (RegularPath X) :=
  emitted (atMicro x) T (seed x) ⁻¹' caught T x e univ ∩ regPin 0 x

omit [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem micro_race_cont (x e : X) : Continuous (nativeRace C x e) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const

include law in
theorem ordinary_first_directed (T : ℝ) (hT : 0 ≤ T) (x e : X) :
    P (firstDirected T x e)=
      ENNReal.ofReal (C.π x*(∫ s in 0..T,nativeRace C x e s)) := by
  have ms : MeasurableSet (caught T x e univ) := caught_meas _ _ _ MeasurableSet.univ
  have mm : Measurable (emitted (atMicro x) T (seed x)) := (ray_meas _).comp (observeReg_meas _)
  have mz : ENNReal.ofReal (C.π x)≠0 := (ENNReal.ofReal_pos.mpr (C.positive x)).ne'
  have act := actual_first_jump C P law T hT x e (E:=univ) MeasurableSet.univ
  rw [Measure.map_apply mm ms,pinned,_root_.smul_apply,smul_eq_mul,
    Measure.restrict_apply (ms.preimage mm),univ_inter] at act
  change (ENNReal.ofReal (C.π x))⁻¹*P (firstDirected T x e)=_ at act
  have q : (∫⁻ s in Ioo 0 T,ENNReal.ofReal (nativeRace C x e s))=
      ENNReal.ofReal (∫ s in 0..T,nativeRace C x e s) := by
    rw [intervalIntegral.integral_of_le hT,ofReal_integral_eq_lintegral_ofReal
      ((micro_race_cont C x e).intervalIntegrable 0 T).1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Filter.Eventually.of_forall (fun s=>mul_nonneg (Real.exp_pos _).le (C.nonneg ..))
  rw [q] at act
  rw [ENNReal.ofReal_mul (C.positive x).le,←act,←mul_assoc,ENNReal.mul_inv_cancel mz
    ENNReal.ofReal_ne_top,one_mul]

include law in
/-- Physically sampled first-jump cell flux is the stationary edge
flux π_x q_xe in the shrinking-cell limit. This is a marked
first-event identity, not yet a Campbell count identity on fixed cells. -/
theorem ordinary_first_flux (x e : X) :
    Tendsto (fun h=>(P (firstDirected h x e)).toReal/h) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (C.π x*C.rate x e)) := by
  let v (h : ℝ) := C.π x*(∫ s in 0..h,nativeRace C x e s)
  have f := micro_race_cont C x e
  have hd : HasDerivAt v (C.π x*C.rate x e) 0 := by
    have h := (intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable 0 0)
      f.aestronglyMeasurable.stronglyMeasurableAtFilter f.continuousAt).const_mul (C.π x)
    simpa [v,nativeRace] using h
  apply hd.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  have nn : 0≤v t := mul_nonneg (C.positive x).le
    (intervalIntegral.integral_nonneg ht.le (fun s _=>mul_nonneg (Real.exp_pos _).le (C.nonneg ..)))
  rw [ordinary_first_directed C P law t ht.le x e,ENNReal.toReal_ofReal nn]
  simp [v,div_eq_mul_inv,mul_comm]

end
end U12B172
