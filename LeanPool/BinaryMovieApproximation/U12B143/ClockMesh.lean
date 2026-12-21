/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B143.FiniteMax
public import LeanPool.BinaryMovieApproximation.U12B139.OrderedGaps
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzdPlaybackTail

/-! Centered increments and the finite maximal inequality for the literal
count-plus-uniform law, not an auxiliary Poisson process. -/

@[expose] public section
namespace U12B143
open Set Finset MeasureTheory ProbabilityTheory A62U12.Ideal A62U12.Accuracy U12B136
open U12B139
open scoped ENNReal NNReal
noncomputable section


/-- Count in mesh-time units minus its specified time centering. -/
def centeredCount (h d : ℝ) (n : ℕ) : ℝ := (n:ℝ)*h-d

theorem poisson_centered_mean {h d : ℝ} (hh : 0 < h) (d0 : 0 ≤ d) :
    (∫ n,centeredCount h d n ∂poissonMeasure (d/h).toNNReal)=0 := by
  let r := (d/h).toNNReal
  have rE : (r:ℝ)=d/h := Real.coe_toNNReal _ (div_nonneg d0 hh.le)
  have s : Eval r (centeredCount h d) 0 := by
    convert quartic r (-d) h 0 0 0 using 1
    · funext n;unfold centeredCount;ring
    · rw [rE]
      field_simp
      ring
  rw [integral_poissonMeasure]
  exact s.tsum_eq

theorem poisson_centered_square {h d : ℝ} (hh : 0 < h) (d0 : 0 ≤ d) :
    (∫⁻ n,ENNReal.ofReal ((centeredCount h d n)^2) ∂poissonMeasure (d/h).toNNReal)
      =ENNReal.ofReal (d*h) := by
  let r := (d/h).toNNReal
  have rt : (r:ℝ)=d/h := Real.coe_toNNReal _ (div_nonneg d0 hh.le)
  have e (n : ℕ) : (centeredCount h d n)^2=h^2*((n:ℝ)-(r:ℝ))^2 := by
    unfold centeredCount
    rw [rt]
    field_simp
  simp_rw [e,ENNReal.ofReal_mul (sq_nonneg h)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,count_variance,
    ←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul (sq_nonneg h),rt]
  congr 1
  field_simp

theorem poisson_centered_L2 {h d : ℝ} (hh : 0 < h) (d0 : 0 ≤ d) :
    MemLp (centeredCount h d) 2 (poissonMeasure (d/h).toNNReal) := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>sq_nonneg _)),poisson_centered_square hh d0]
  exact ENNReal.ofReal_lt_top

theorem partialSum_telescope {N : ℕ} (Y : Fin N → ℕ → ℝ) (w : Words N)
    (s : Fin (N + 1) → ℝ) (step : ∀ i, Y i (w i) = s i.succ - s i.castSucc)
    (k : ℕ) (hk : k ≤ N) :
    partialSum Y k w=s ⟨k,by omega⟩-s 0 := by
  induction k with
  | zero => simp [partialSum,before]
  | succ j ih =>
    have jN : j<N := by omega
    let i : Fin N := ⟨j,jN⟩
    have e : before N (j+1)=insert i (before N j) := by
      ext x
      simp only [before,mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
      change x.val<j+1 ↔ x.val=j ∨ x.val<j
      omega
    have ne : i∉before N j := by simp [before,i]
    have jv := ih jN.le
    unfold partialSum at jv ⊢
    rw [e,Finset.sum_insert ne,step,jv]
    change s ⟨j+1,by omega⟩-s ⟨j,by omega⟩+(s ⟨j,by omega⟩-s 0)=_
    ring

/-- Deviation of the tick-driven mesh time from the actual time. -/
def motion (T h t : ℝ) (ω : Epochs) : ℝ :=
  centeredCount h t (ticks T t ω)

theorem motion_meas (T h t : ℝ) : Measurable (motion T h t) :=
  (measurable_of_countable _).comp (ticks_meas T t)

theorem motion_end_square {T h : ℝ} (T0 : 0 ≤ T) (hh : 0 < h) :
    (∫⁻ ω,ENNReal.ofReal ((motion T h T ω)^2) ∂epochLaw (T/h).toNNReal)
      =ENNReal.ofReal (T*h) := by
  simp only [motion,ticks_end T0]
  rw [←lintegral_map (measurable_of_countable (fun n : ℕ=>ENNReal.ofReal ((centeredCount h T n)^2)))
    measurable_fst,epochLaw,Measure.map_fst_prod,measure_univ,one_smul]
  exact poisson_centered_square hh T0

theorem partition_motion {m : ℕ} {T h : ℝ} (a : Partition m T)
    (ω : Epochs) (ok : strictEpochs T ω) (k : ℕ) (hk : k ≤ m + 1) :
    partialSum (fun i=>centeredCount h (U12B139.width a i)) k (gaps a ω)=
      motion T h (a.time ⟨k,by omega⟩) ω := by
  let s (i : Fin (m+2)) := motion T h (a.time i) ω
  have step (i : Fin (m+1)) :
      centeredCount h (U12B139.width a i) (gaps a ω i)=s i.succ-s i.castSucc := by
    have le := ticks_mono T ω (a.monotone (show i.castSucc ≤ i.succ by exact Nat.le_succ _))
    unfold gaps U12B139.width right left s motion centeredCount
    rw [Nat.cast_sub le]
    ring
  have zero : s 0=0 := by
    unfold s motion
    rw [a.zero,ticks_start ok]
    simp [centeredCount]
  rw [partialSum_telescope _ _ s step k hk,zero,sub_zero]

/-- Uniform in the number and location of tested ordered physical times. -/
theorem partition_max_bound {m : ℕ} {T h : ℝ} (a : Partition m T) (T0 : 0 < T) (hh : 0 < h)
    {x : ℝ} (x0 : 0 ≤ x) :
    ENNReal.ofReal (x^2)*(epochLaw (T/h).toNNReal)
      {ω | ∃ j : Fin (m+2), x≤|motion T h (a.time j) ω|} ≤ ENNReal.ofReal (T*h) := by
  let μ := epochLaw (T/h).toNNReal
  let P (i : Fin (m+1)) := poissonMeasure ((U12B139.width a i)/h).toNNReal
  let Y (i : Fin (m+1)) := centeredCount h (U12B139.width a i)
  have law : μ.map (gaps a)=Measure.pi P := ordered_gaps_law a T0 h
  let E : Set (Words (m+1)) := {w | ∃ k≤m+1,x≤|partialSum Y k w|}
  have E_meas : MeasurableSet E := (Set.to_countable _).measurableSet
  have ev : μ {ω | ∃ j : Fin (m+2), x≤|motion T h (a.time j) ω|}= (Measure.pi P) E := by
    rw [←law,Measure.map_apply (gaps_meas a) E_meas]
    apply measure_congr
    filter_upwards [strict_epoch_ae T0 (T/h).toNNReal] with ω good
    change (∃ j : Fin (m+2), x≤|motion T h (a.time j) ω|) ↔
      ∃ k≤m+1,x≤|partialSum Y k (gaps a ω)|
    constructor
    · rintro ⟨j,jb⟩
      exact ⟨j.val,by omega,(partition_motion a ω good j.val (by omega)) ▸ jb⟩
    · rintro ⟨k,kb,he⟩
      exact ⟨⟨k,by omega⟩,(partition_motion a ω good k kb) ▸ he⟩
  have square :
      (∫⁻ w,ENNReal.ofReal ((partialSum Y (m+1) w)^2) ∂Measure.pi P)=ENNReal.ofReal (T*h) := by
    rw [←law,lintegral_map (measurable_of_countable _) (gaps_meas a),←motion_end_square T0.le hh]
    apply lintegral_congr_ae
    filter_upwards [strict_epoch_ae T0 (T/h).toNNReal] with ω good
    have e := partition_motion (h:=h) a ω good (m+1) le_rfl
    have el : (⟨m+1,by omega⟩ : Fin (m+2))=Fin.last (m+1) := rfl
    rw [el,a.last] at e
    exact congrArg (fun r : ℝ=>ENNReal.ofReal (r^2)) e
  change ENNReal.ofReal (x^2)*μ _≤_
  rw [ev,←square]
  exact finite_max_bound P Y (fun i=>poisson_centered_mean hh (width_nonneg a i))
    (fun i=>poisson_centered_L2 hh (width_nonneg a i)) x0

end
end U12B143
