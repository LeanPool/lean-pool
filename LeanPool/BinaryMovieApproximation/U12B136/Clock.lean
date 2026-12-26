/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B136.EpochOrder
public import Mathlib.Probability.Independence.InfinitePi

/-! Measured displacement for the very same count-plus-epochs law used
by the finite experiment; its finite rank representation is valid a.e. -/

@[expose] public section
namespace U12B136
open Finset Set MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Bridge A62U12.Window
open scoped NNReal ENNReal
noncomputable section

theorem uniform_null_point (x : Fraction) : uniformFraction {x}=0 := by
  have emb : MeasurableEmbedding (Subtype.val :
    Fraction→ℝ) := MeasurableEmbedding.subtypeVal measurableSet_Icc
  rw [uniformFraction,emb.comap_apply]
  simp

theorem uniform_interior : ∀ᵐ x : Fraction ∂uniformFraction, (x:ℝ)∈Set.Ioo 0 1 := by
  let a : Fraction := ⟨0,by simp⟩
  let b : Fraction := ⟨1,by simp⟩
  have avoid (v : Fraction) : ∀ᵐ x ∂uniformFraction,x≠v :=
    (measure_eq_zero_iff_ae_notMem.mp (uniform_null_point v))
  filter_upwards [avoid a,avoid b] with x al br
  exact ⟨lt_of_le_of_ne x.property.1 (fun e=>al (Subtype.ext e.symm)),
    lt_of_le_of_ne x.property.2 (fun e=>br (Subtype.ext e))⟩

/-- Product law of independent uniform fractions used to locate epoch times. -/
abbrev TapeLaw := Measure.infinitePi (fun _ : ℕ=>uniformFraction)

theorem tape_ne {i j : ℕ} (ij : i ≠ j) : ∀ᵐ w ∂TapeLaw,w i≠w j := by
  let f : (ℕ→Fraction)→Fraction×Fraction := fun w=>(w i,w j)
  have mf : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have mp : TapeLaw.map f=uniformFraction.prod uniformFraction :=
    Measure.infinitePi_map_eval_prod ij
  have m : MeasurableSet {p : Fraction × Fraction | p.1≠p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have ae : ∀ᵐ p ∂uniformFraction.prod uniformFraction,p.1≠p.2 := by
    rw [Measure.ae_prod_iff_ae_ae m]
    exact ae_of_all _ (fun y=> (measure_eq_zero_iff_ae_notMem.mp (uniform_null_point y)).mono
      (fun _ h ne=>h (Set.mem_singleton_iff.mpr ne.symm)))
  rw [←mp,ae_map_iff mf.aemeasurable m] at ae
  exact ae

theorem strict_epoch_ae {T : ℝ} (T0 : 0 < T) (rate : ℝ≥0) :
    ∀ᵐ ω ∂epochLaw rate,strictEpochs T ω := by
  have all : ∀ᵐ w ∂TapeLaw, (∀ i : ℕ,(w i:ℝ)∈Set.Ioo 0 1) ∧ Function.Injective w := by
    have interior : ∀ᵐ w ∂TapeLaw,∀ i : ℕ,(w i:ℝ)∈Set.Ioo 0 1 := by
      rw [ae_all_iff];intro i
      have m : MeasurableSet {x : Fraction | (x:ℝ)∈Set.Ioo 0 1} :=
        measurableSet_Ioo.preimage measurable_subtypeVal
      apply (ae_map_iff (μ:=TapeLaw) (f:=fun w : ℕ→Fraction=>w i) (p:=fun x :
        Fraction=>(x:ℝ)∈Set.Ioo 0 1) (measurable_pi_apply i).aemeasurable m).mp
      rw [Measure.infinitePi_map_eval]
      exact uniform_interior
    have separate : ∀ᵐ w ∂TapeLaw,∀ i j : ℕ,i≠j→w i≠w j := by
      rw [ae_all_iff];intro i;rw [ae_all_iff];intro j
      by_cases h : i=j
      · exact ae_of_all _ (fun _ n=>(n h).elim)
      · exact (tape_ne h).mono (fun _ n _=>n)
    filter_upwards [interior,separate] with w v a
    exact ⟨v,fun i j e=>by by_contra h;exact a i j h e⟩
  have pulled := (Measure.quasiMeasurePreserving_snd (μ:=poissonMeasure rate) (ν:=TapeLaw)).ae all
  filter_upwards [pulled] with ω v
  refine ⟨?_,?_⟩
  · intro i j e
    apply Fin.ext
    apply v.2
    apply Subtype.ext
    exact mul_left_cancel₀ T0.ne' e
  · intro j
    have p := v.1 j.val
    exact ⟨mul_pos T0 p.1,(mul_lt_mul_of_pos_left p.2 T0).trans_eq (mul_one T)⟩

theorem ticks_mono (T : ℝ) (ω : Epochs) : Monotone (fun t=>ticks T t ω) := by
  intro a b ab
  unfold ticks
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h e e
  · rfl
  · exact (e (h.trans ab)).elim
  · omega
  · rfl

/-- Absolute discrepancy between the tick-count clock in units of `h` and elapsed time. -/
def deviationAt (T h t : ℝ) (ω : Epochs) : ℝ := |(ticks T t ω:ℝ)*h-t|

/-- Largest clock deviation over both endpoints and all rational probes in the time window. -/
def clockSup (T h : ℝ) (ω : Epochs) : ℝ≥0∞ :=
  ENNReal.ofReal (deviationAt T h 0 ω) ⊔ ENNReal.ofReal (deviationAt T h T ω) ⊔
    ⨆ q : ℚ, if (q:ℝ)∈Icc 0 T then ENNReal.ofReal (deviationAt T h q ω) else 0

theorem clockSup_meas (T h : ℝ) : Measurable (clockSup T h) := by
  have m (t : ℝ) : Measurable (fun ω=>ENNReal.ofReal (deviationAt T h t ω)) := by
    unfold deviationAt
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (((measurable_of_countable
      (fun x:ℕ=>(x:ℝ))).comp
      (ticks_meas T t)).mul_const h |>.sub_const t))
  apply Measurable.sup ((m 0).sup (m T))
  apply Measurable.iSup
  intro q
  by_cases qT : (q:ℝ)∈Icc 0 T
  · simpa only [qT,ite_true] using m q
  · simpa only [qT,ite_false] using (measurable_const : Measurable (fun _ : Epochs=>(0:ℝ≥0∞)))

theorem clockSup_finite {T h : ℝ} (T0 : 0 ≤ T) (h0 : 0 ≤ h) (ω : Epochs) :
    clockSup T h ω≤ENNReal.ofReal ((ω.1:ℝ)*h+T) := by
  have bound {t : ℝ} (ht : t∈Icc 0 T) :
      ENNReal.ofReal (deviationAt T h t ω) ≤ ENNReal.ofReal ((ω.1:ℝ)*h+T) := by
    apply ENNReal.ofReal_le_ofReal
    unfold deviationAt
    have e := mul_le_mul_of_nonneg_right (show
      (ticks T t ω:ℝ)≤ω.1 by exact_mod_cast ticks_le T t ω) h0
    have z : 0≤(ticks T t ω:ℝ)*h := by positivity
    exact abs_le.mpr ⟨by linarith only [z,ht.2,h0,mul_nonneg (by positivity : 0≤(ω.1:ℝ)) h0],
      by linarith only [e,ht.1,T0]⟩
  refine sup_le (sup_le (bound ⟨le_rfl,T0⟩) (bound ⟨T0,le_rfl⟩)) (iSup_le (fun q=>?_))
  split
  · exact bound ‹_›
  · exact zero_le

theorem deviation_control {T h : ℝ} (T0 : 0 ≤ T) (h0 : 0 ≤ h) (ω : Epochs)
    (t : ℝ) (ht : t ∈ Icc 0 T) : deviationAt T h t ω≤(clockSup T h ω).toReal := by
  let d := (clockSup T h ω).toReal
  have fin : clockSup T h ω≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (clockSup_finite T0 h0 ω)
  have use {r : ℝ} (e : ENNReal.ofReal (deviationAt T h r ω)≤clockSup T h ω) :
      deviationAt T h r ω≤d := by
    have p : 0≤deviationAt T h r ω := abs_nonneg _
    rw [←ENNReal.toReal_ofReal p]
    exact ENNReal.toReal_mono fin e
  by_cases left : t=0
  · subst t; exact use (le_sup_left.trans le_sup_left)
  by_cases right : t=T
  · subst t; exact use (le_sup_right.trans le_sup_left)
  have rat (q : ℚ) (qT : (q:ℝ)∈Icc 0 T) : deviationAt T h q ω≤d := by
    apply use
    have e := le_iSup (fun q : ℚ=>if (q:ℝ)∈Icc 0 T then ENNReal.ofReal
      (deviationAt T h q ω) else 0) q
    rw [ite_eq_left qT] at e
    exact e.trans le_sup_right
  have lo : (-(d):ℝ)≤(ticks T t ω:ℝ)*h-t := by
    by_contra! fail
    let x := max 0 ((ticks T t ω:ℝ)*h+d)
    have xt : x<t := max_lt (lt_of_le_of_ne ht.1 (Ne.symm left)) (by linarith only [fail])
    obtain ⟨q,qa,qb⟩ := exists_rat_btwn xt
    have e := (abs_le.mp (rat q ⟨(le_max_left _ _).trans qa.le,qb.le.trans ht.2⟩)).1
    have m := mul_le_mul_of_nonneg_right
      (show (ticks T (q:ℝ) ω:ℝ)≤ticks T t ω by exact_mod_cast ticks_mono T ω qb.le) h0
    change -d≤(ticks T (q:ℝ) ω:ℝ)*h-q at e
    linarith only [e,m,(le_max_right 0 _).trans_lt qa]
  have hi : (ticks T t ω:ℝ)*h-t≤d := by
    by_contra! fail
    let x := min T ((ticks T t ω:ℝ)*h-d)
    have tx : t<x := lt_min (lt_of_le_of_ne ht.2 right) (by linarith only [fail])
    obtain ⟨q,qa,qb⟩ := exists_rat_btwn tx
    have e := (abs_le.mp (rat q ⟨ht.1.trans qa.le,qb.le.trans (min_le_left _ _)⟩)).2
    have m := mul_le_mul_of_nonneg_right
      (show (ticks T t ω:ℝ)≤ticks T (q:ℝ) ω by exact_mod_cast ticks_mono T ω qa.le) h0
    change (ticks T (q:ℝ) ω:ℝ)*h-q≤d at e
    linarith only [e,m,qb.trans_le (min_le_right T _)]
  exact abs_le.mpr ⟨lo,hi⟩

end
end U12B136
