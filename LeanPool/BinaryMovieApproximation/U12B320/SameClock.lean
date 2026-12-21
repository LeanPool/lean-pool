/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B320.NativePlayback
public import LeanPool.BinaryMovieApproximation.U12B213.ClockAverage

/-! Genuine observed event-TV comparison on the same original clock.
The comparison is to the epoch-retimed target grid, not to the target's
unretimed physical window; the latter needs a separate time-change result. -/

@[expose] public section
namespace U12B320
open Set Function MeasureTheory A62U12.Path A62U12.Ideal U12B139 U12B206 U12B213 U12B316
noncomputable section



open scoped Classical ENNReal NNReal in
/-- Play the actual ordered target samples at the same chronological
epoch counts as the refreshed CTMC. -/
def targetEpochFilm (T : ℝ) (z : GridWord × Epochs) (t : Icc 0 T) : Bool :=
  z.1 (ticks T t z.2:ℤ)

open scoped Classical ENNReal NNReal in
theorem target_epoch_film_meas (T : ℝ) : Measurable (targetEpochFilm T) := by
  apply Measurable.of_eval
  intro t
  exact index_meas (idx:=fun z : GridWord×Epochs=>ticks T t z.2) (g:=fun (n : ℕ) (z :
    GridWord×Epochs)=>z.1 (n:ℤ))
    ((ticks_meas T t).comp measurable_snd)
    (fun n=>(measurable_pi_apply (n:ℤ)).comp measurable_fst)

open scoped Classical ENNReal NNReal in
private theorem physical_count_mean {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h) :
    (∫ ω,clockNumber ω ∂epochLaw (T/h).toNNReal)=T/h := by
  let p := epochLaw (T/h).toNNReal
  have m := U12B143.poisson_centered_mean h0 T0.le
  have f : Measurable (U12B143.centeredCount h T) := measurable_of_countable _
  have e : p.map Prod.fst=ProbabilityTheory.poissonMeasure (T/h).toNNReal := by
    dsimp only [p]
    rw [epochLaw,Measure.map_fst_prod,measure_univ,one_smul]
  rw [←e,integral_map measurable_fst.aemeasurable f.aestronglyMeasurable] at m
  change (∫ ω,clockNumber ω*h-T ∂p)=0 at m
  rw [integral_sub ((finite_clockNumber T0 h0).mul_const h) (integrable_const _),
    integral_mul_const,integral_const,probReal_univ,one_smul] at m
  apply (eq_div_iff h0.ne').mpr
  linarith only [m]

open scoped Classical ENNReal NNReal in
private theorem fiber_real_integral {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (A × B)} (mE : MeasurableSet E) :
    Integrable (fun b=>μ.real ((fun a=>(a,b)) ⁻¹' E)) ν ∧
      (μ.prod ν).real E=∫ b,μ.real ((fun a=>(a,b)) ⁻¹' E) ∂ν := by
  let g (b : B) := μ.real ((fun a=>(a,b)) ⁻¹' E)
  have mg : Measurable g := (measurable_measure_prodMk_right (μ:=μ) mE).ennreal_toReal
  have I : Integrable g ν := Integrable.mono' (integrable_const (1:ℝ)) mg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b=>by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  refine ⟨I,?_⟩
  change ((μ.prod ν) E).toReal=∫ b,g b ∂ν
  have gn : ∀ b,0≤g b := fun _=>measureReal_nonneg
  have eq : (∫⁻ b,μ ((fun a=>(a,b)) ⁻¹' E) ∂ν)=∫⁻ b,ENNReal.ofReal (g b) ∂ν :=
    lintegral_congr (fun _=>(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
  rw [Measure.prod_apply_symm mE,eq,←ofReal_integral_eq_lintegral_ofReal
    I (Filter.Eventually.of_forall gn),ENNReal.toReal_ofReal (integral_nonneg gn)]

open scoped Classical ENNReal NNReal in
/-- At fixed true epochs, the only discrepancy on a fitting visible
window is the native refresh price; on overflow, charge at most one. -/
theorem observed_fiber_error (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (P : Measure (ℝ → PositiveWord (idealGrid k c hc h) m)) [IsProbabilityMeasure P]
    (lp : hiddenLaw (wordTapeSkeleton k c hc m h0 h1) P)
    (T : ℝ) (ω : Epochs) {E : Set (Icc 0 T → Bool)} (mE : MeasurableSet E) :
    let V := idealGrid k c hc h
    let label (x : PositiveWord V m) := x.val ⟨0,hm⟩
    |P.real ((fun f t=>label (tapePlayback T (f,ω) t)) ⁻¹' E) -
      V.real ((fun v=>targetEpochFilm T (v,ω)) ⁻¹' E)| ≤
      (ω.1:ℝ)*(h^2+(m:ℝ)⁻¹) := by
  dsimp only
  let V := idealGrid k c hc h
  let Y := PositiveWord V m
  let lhs := P.real ((fun f t=>(tapePlayback T (f,ω) t).val ⟨0,hm⟩) ⁻¹' E)
  let rhs := V.real ((fun v=>targetEpochFilm T (v,ω)) ⁻¹' E)
  have hcap := pow_le_one₀ h0.le h1 (n:=2)
  have hsq : 0<h^2 := by positivity
  have mm : 0<(m:ℝ) := by exact_mod_cast hm
  change |lhs-rhs|≤_
  by_cases fit : ω.1+1≤m
  · let play (b : WindowWord (ω.1+1)) : Icc 0 T→Bool := fromFiniteTape T ω b
    have mp : Measurable play := from_finite_tape_meas T ω
    let D := play ⁻¹' E
    have mD : MeasurableSet D := mp mE
    have mread : Measurable (tupleRead (fun i : Fin (ω.1+1)=>(i.val:ℝ)) : (ℝ→Y)→_) :=
      tupleRead_meas _
    have mlab : Measurable (firstLabels V hm ω.1) := measurable_of_countable _
    have ml : lhs=((refreshedPathLaw V m ω.1 (h^2)).map (firstLabels V hm ω.1)).real D := by
      unfold lhs Measure.real
      rw [Measure.map_apply mlab mD,←tape_prefix_law k c hc h0 h1 P lp ω.1,
        Measure.map_apply mread (mlab mD)]
      rfl
    have mr : rhs=(wordMarginal V (ω.1+1)).real D := by
      unfold rhs wordMarginal Measure.real
      rw [Measure.map_apply (word_read_meas _ _) mD]
      have e : (fun v=>targetEpochFilm T (v,ω))=play ∘ wordRead (ω.1+1) 0 := by
        funext v t
        simp [targetEpochFilm,play,fromFiniteTape,wordRead]
      rw [e]
      rfl
    rw [ml,mr]
    exact (refreshed_visible_prefix_error V (ideal_grid_stationary k c hc h) fit hsq hcap mD).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr mm.le))
        (Nat.cast_nonneg _))
  · have b : (m:ℝ)≤ω.1 := by exact_mod_cast (show m≤ω.1 by omega)
    have lp0 : 0≤lhs := measureReal_nonneg
    have rp0 : 0≤rhs := measureReal_nonneg
    have lp1 : lhs≤1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have rp1 : rhs≤1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have f : |lhs-rhs|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have q : 1≤(ω.1:ℝ)*(m:ℝ)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ mm,one_mul]
      exact b
    exact (f.trans q).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsq.le)
      (Nat.cast_nonneg _))

open scoped Classical ENNReal NNReal in
/-- On the exact dyadic scale both refresh and overflow are charged
against the actual Poisson epoch mean. The comparison is on *every*
bounded-window coordinate event, but only to the same-clock target film. -/
theorem dyadic_same_clock_event_error (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (j : ℕ) (P : Measure (ℝ → ApproxWord k c hc j)) (Q : Measure (RegularPath
        (ApproxWord k c hc j)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (lp : hiddenLaw (wordTapeSkeleton k c hc (approximationLength j)
      (approximation_step_pos j) (approximation_step_le_one j)) P)
    (lq : hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) (Q.map Subtype.val))
    {T : ℝ} (T0 : 0 < T) {E : Set (Icc 0 T → Bool)} (mE : MeasurableSet E) :
    let h := approximationStep j
    let V := idealGrid k c hc h
    let p := epochLaw (T/h).toNNReal
    |(Q.map (fun f (t : Icc 0 T)=>approxLabel k c hc j (f.val t))).real E -
      ((V.prod p).map (targetEpochFilm T)).real E| ≤ 2*T*h := by
  dsimp only
  let h := approximationStep j
  let V := idealGrid k c hc h
  let p := epochLaw (T/h).toNNReal
  let paint (z : (ℝ→ApproxWord k c hc j)×Epochs) (t : Icc 0 T) :=
    approxLabel k c hc j (tapePlayback T z t)
  have mp : Measurable paint := by
    apply Measurable.of_eval
    intro t
    exact (measurable_of_countable (approxLabel k c hc j)).comp
      ((measurable_pi_apply t).comp (tape_playback_meas T))
  have h0 : 0<h := approximation_step_pos j
  have h1 : h≤1 := approximation_step_le_one j
  have hs : (approximationLength j:ℝ)⁻¹=h^2 := by
    rw [approximation_clock_exact,one_div,inv_pow,inv_inv]
  have e := dyadic_observed_window k c hc j P Q lp lq T0
  change ((P.prod p).map paint)=_ at e
  rw [←e]
  unfold Measure.real
  rw [Measure.map_apply mp mE,Measure.map_apply (target_epoch_film_meas T) mE]
  let A := paint ⁻¹' E
  let B := targetEpochFilm T ⁻¹' E
  change |(P.prod p).real A - (V.prod p).real B|≤_
  obtain ⟨a,qa⟩ := fiber_real_integral P p (mp mE)
  obtain ⟨b,qb⟩ := fiber_real_integral V p (target_epoch_film_meas T mE)
  rw [qa,qb,←integral_sub a b]
  apply abs_integral_le_integral_abs.trans
  calc
    _≤ ∫ ω,clockNumber ω*(h^2+h^2) ∂p := by
      apply integral_mono (a.sub b).abs ((finite_clockNumber T0 h0).mul_const _)
      intro ω
      have f := observed_fiber_error k c hc (approximation_length_pos j) h0 h1 P lp T ω mE
      dsimp only at f
      rw [hs] at f
      exact f
    _ = 2*T*h := by
      rw [integral_mul_const,physical_count_mean T0 h0]
      field_simp
      ring

end
end U12B320
