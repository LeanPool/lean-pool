/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZAMovie

/-! Countable additivity of the stopped physical-movie functional itself.
Explosion, if allowed by arbitrary input rows, loses mass; there is no assumption
that a finite stochastic-event space already exists. -/

@[expose] public section
noncomputable section
namespace A62U12.Window
open MeasureTheory Set
open scoped ENNReal NNReal
variable {H Z R : Type*} [MeasurableSpace H] [MeasurableSpace Z] [MeasurableSpace R]

omit [MeasurableSpace H] in
theorem value_zero (μ : Measure Z) (f : H × Z → ℝ≥0∞)
    (step : H × Z → H) (time : H → ℝ) (W : ℝ) (n : ℕ) :
    value μ f step time W 0 n = 0 := by
  induction n with
  | zero => funext x; simp [value]
  | succ n ih => funext x; simp [value,ih,row]

theorem value_tsum (μ : Measure Z) [SFinite μ] (f : H × Z → ℝ≥0∞)
    (step : H × Z → H) (time : H → ℝ) (W : ℝ) (v : ℕ → H → ℝ≥0∞)
    (hf : Measurable f) (hs : Measurable step) (ht : Measurable time)
    (hv : ∀ i, Measurable (v i)) (n : ℕ) (x : H) :
    value μ f step time W (fun h => ∑' i, v i h) n x =
      ∑' i, value μ f step time W (v i) n x := by
  induction n generalizing x with
  | zero => by_cases h : time x ≤ W <;> simp [value,h]
  | succ n ih =>
    by_cases h : time x ≤ W
    · simp only [value,h,ite_true,row,ih,← ENNReal.tsum_mul_left]
      apply lintegral_tsum
      intro i
      exact ((hf.comp measurable_prodMk_left).mul
        ((value_meas μ W hf hs ht (hv i) n).comp (hs.comp measurable_prodMk_left))).aemeasurable
    · simp [value,h]

theorem initial_tsum (ν : Measure R) (l p : R → ℝ≥0∞) (make : R → H)
    (v : ℕ → H → ℝ≥0∞) (hl : Measurable l) (hp : Measurable p)
    (hm : Measurable make) (hv : ∀ i, Measurable (v i)) :
    initial ν l p make (fun h => ∑' i, v i h) = ∑' i, initial ν l p make (v i) := by
  simp only [initial, ← ENNReal.tsum_mul_left]
  exact lintegral_tsum (fun i => ((hl.mul hp).mul ((hv i).comp hm)).aemeasurable)

theorem sup_sum_comm (a : ℕ → ℕ → ℝ≥0∞) (hm : Monotone a) :
    (⨆ n, ∑' i, a n i) = ∑' i, ⨆ n, a n i := by
  simp_rw [← lintegral_count]
  symm
  exact lintegral_iSup (fun n => measurable_of_countable (a n)) hm

variable {J : Type*} [MeasurableSpace J]

/-- Construct a countably additive measure on entire physically timed movies,
not their finite-dimensional marginals alone. -/
theorem exists_movieMeasure (ν : Measure (Marked J)) (ξ : Measure Fraction)
    (μ : Measure (Marked J)) [SFinite μ] (color : J → Bool) (hc : Measurable color)
    (p : Marked J → ℝ≥0∞) (hp : Measurable p) (f : Tape J × Marked J → ℝ≥0∞)
    (hf : Measurable f) (W : ℝ) :
    ∃ m : Measure (Set.Icc 0 W → Bool), ∀ E, MeasurableSet E →
      m E = movieEvent ν ξ μ color p f W E := by
  classical
  let prob := movieEvent ν ξ μ color p f W
  have emp : prob ∅ = 0 := by
    have vz (j : ℕ) : value μ f (advance color) Prod.fst W (fun _ => 0) j = 0 :=
      value_zero _ _ _ _ _ j
    simp [prob,movieEvent,vz,initial]
  have union {E : ℕ → Set (Set.Icc 0 W → Bool)} (hE : ∀ i, MeasurableSet (E i))
      (hd : Pairwise (Function.onFun Disjoint E)) : prob (⋃ i, E i) = ∑' i, prob (E i) := by
    let v (i : ℕ) : Tape J → ℝ≥0∞ := ((clip W) ⁻¹' E i).indicator 1
    have hv (i : ℕ) : Measurable (v i) := measurable_const.indicator ((clip_meas W) (hE i))
    have ind : ((@clip J W) ⁻¹' (⋃ i, E i)).indicator (1 : Tape J → ℝ≥0∞) =
        fun h => ∑' i, v i h := by
      funext h
      by_cases hx : ∃ i, clip W h ∈ E i
      · obtain ⟨i,hi⟩ := hx
        have hu : clip W h ∈ ⋃ j, E j := mem_iUnion.2 ⟨i,hi⟩
        rw [tsum_eq_single i]
        · rw [Set.indicator_of_mem (show h ∈ clip W ⁻¹' (⋃ j, E j) from hu),
              show v i h = 1 from Set.indicator_of_mem (show h ∈ clip W ⁻¹' E i from hi) _]
          rfl
        · intro j hj
          have nh : clip W h ∉ E j := fun hjm => Set.disjoint_left.mp (hd hj) hjm hi
          simp [v,nh]
      · have hu : clip W h ∉ ⋃ i, E i := fun hh => hx (mem_iUnion.mp hh)
        have hnone (i : ℕ) : clip W h ∉ E i := fun hh => hx ⟨i,hh⟩
        rw [Set.indicator_of_notMem (show h ∉ clip W ⁻¹' (⋃ j, E j) from hu)]
        simp [v,hnone]
    let a (n i : ℕ) := initial (ν.prod ξ) (fun r => (r.1.2 : ℝ≥0∞))
      (fun r => p r.1) (origin color) (value μ f (advance color) Prod.fst W (v i) n)
    have mono : Monotone a := monotone_nat_of_le_succ (fun n i => by
      unfold a initial
      exact lintegral_mono (fun r => mul_le_mul_right (value_mono _ _ _ _ _ _ n _) _))
    have hsum (n : ℕ) : initial (ν.prod ξ) (fun r => (r.1.2 : ℝ≥0∞))
        (fun r => p r.1) (origin color)
        (value μ f (advance color) Prod.fst W (fun h => ∑' i, v i h) n) = ∑' i, a n i := by
      have heq := funext (value_tsum μ f (advance color) Prod.fst W v hf
          (advance_meas color hc) measurable_fst hv n)
      rw [heq]
      exact initial_tsum _ _ _ _ _ (by fun_prop) (hp.comp measurable_fst) (origin_meas color hc)
        (fun i => value_meas μ W hf (advance_meas color hc) measurable_fst (hv i) n)
    simp only [prob,movieEvent,ind,hsum]
    exact sup_sum_comm a mono
  exact ⟨Measure.ofMeasurable (fun E _ => prob E) emp (fun {_} h hd => union h hd),
    fun E hE => Measure.ofMeasurable_apply E hE⟩

end A62U12.Window
