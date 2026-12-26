/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzaEdgeEvidence

/-! A finite-window Poisson-count/uniform-epochs playback experiment.
A missing grid frame is NEVER supplied by the observed data. An overflow
is a rejection; it may be charged only on the upper side for a full replay. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Window A62U12.Bridge MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
theorem index_meas {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace Y]
    [Countable I] [MeasurableSingletonClass I] {idx : X → I} {g : I → X → Y}
    (hi : Measurable idx) (hg : ∀ i, Measurable (g i)) : Measurable (fun x => g (idx x) x) := by
  have m : Measurable (fun p : X × I => g p.2 p.1) := measurable_from_prod_countable_left hg
  exact m.comp (measurable_id.prodMk hi)
/-- Poisson event count paired with a sequence of fractional positions in the window. -/
abbrev Epochs := ℕ × (ℕ→Fraction)
/-- Independent law of the Poisson count and uniform fractional event positions. -/
def epochLaw (rate : ℝ≥0) : Measure Epochs := (poissonMeasure rate).prod (Measure.infinitePi
    (fun _ : ℕ => uniformFraction))
instance (rate : ℝ≥0) : IsProbabilityMeasure (epochLaw rate) := by unfold epochLaw;infer_instance
/-- Number of the sampled event positions reached by time `t` in a window of width `W`. -/
def ticks (W t : ℝ) (ω : Epochs) : ℕ := ∑ i∈Finset.range ω.1,if W*(ω.2 i:ℝ)≤t then 1 else 0
theorem ticks_le (W t : ℝ) (ω : Epochs) : ticks W t ω≤ω.1 := by
  unfold ticks;calc
    _≤∑ _i∈Finset.range ω.1,(1:ℕ) := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _=_ := by simp
theorem ticks_end {W : ℝ} (hW : 0 ≤ W) (ω : Epochs) : ticks W W ω=ω.1 := by
  have le i : W*(ω.2 i:ℝ)≤W := mul_le_of_le_one_right hW (ω.2 i).property.2
  simp [ticks,le]
theorem ticks_meas (W t : ℝ) : Measurable (ticks W t) := by
  let h (n : ℕ) (ω : Epochs) :=
    ∑ i ∈ Finset.range n, if W * (ω.2 i : ℝ) ≤ t then (1 : ℕ) else 0
  have mh (n : ℕ) : Measurable (h n) :=
    Finset.measurable_fun_sum _
      (fun i _ =>
        Measurable.ite
          (measurableSet_le
            (measurable_const.mul
              (measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_snd)))
            measurable_const)
          measurable_const measurable_const)
  exact index_meas (g := h) measurable_fst mh
/-- Sequence of `n+1` Boolean frames for at most `n` transitions. -/
abbrev Frames (n : ℕ) := Fin (n+1)→Bool
/-- Take the initial finite block from an infinite sequence of Boolean frames. -/
def takeFrames (n : ℕ) (f : ℕ → Bool) : Frames n := fun i => f i
theorem takeFrames_meas (n : ℕ) : Measurable (takeFrames n) := Measurable.of_eval
    (fun i => measurable_pi_apply (i:ℕ))
/-- Play the frame at the number of elapsed ticks, capping the frame index at `n`. -/
def finitePlay (n : ℕ) (W : ℝ) (x : Frames n × Epochs) (t : Icc 0 W) : Bool :=
  x.1 ⟨min n (ticks W t x.2),by have := min_le_left n (ticks W t x.2);omega⟩
/-- Play the unbounded sequence of frames at the cumulative epoch count. -/
def fullPlay (W : ℝ) (x : (ℕ → Bool) × Epochs) (t : Icc 0 W) : Bool := x.1 (ticks W t x.2)
theorem finitePlay_meas (n : ℕ) (W : ℝ) : Measurable (finitePlay n W) := by
  apply Measurable.of_eval;intro t
  apply index_meas (g:=fun i : Fin (n+1) => fun x : Frames n × Epochs => x.1 i)
  · exact (measurable_of_countable (fun j : ℕ => (⟨min n
    j,by have := min_le_left n j;omega⟩ : Fin (n+1)))).comp ((ticks_meas W t).comp measurable_snd)
  · exact fun i => (measurable_pi_apply i).comp measurable_fst
theorem fullPlay_meas (W : ℝ) : Measurable (fullPlay W) := by
  apply Measurable.of_eval;intro t
  exact index_meas (g:=fun i : ℕ => fun x : (ℕ→Bool)×Epochs => x.1 i)
    ((ticks_meas W t).comp measurable_snd) (fun i => (measurable_pi_apply i).comp measurable_fst)
/-- Finite frame-and-epoch samples with at most `n` ticks whose playback lies in the event. -/
def limited (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool)) : Set (Frames n × Epochs) :=
  {x | x.2.1≤n ∧ finitePlay n W x∈E}
theorem limited_meas (n : ℕ) (W : ℝ) {E : Set (Icc 0 W → Bool)} (mE : MeasurableSet E) :
    MeasurableSet (limited n W E) := (measurableSet_le (measurable_fst.comp measurable_snd)
      measurable_const).inter (mE.preimage (finitePlay_meas ..))
theorem no_extrapolation (n : ℕ) (W : ℝ) (f : ℕ → Bool) (ω : Epochs) (hn : ω.1 ≤ n) :
    finitePlay n W (takeFrames n f,ω)=fullPlay W (f,ω) := by
  funext t;change f (min n (ticks W t ω))=f (ticks W t ω);rw [min_eq_right ((ticks_le ..).trans hn)]
theorem overflow_probability (rate : ℝ≥0) (n : ℕ) :
    epochLaw rate {ω | n<ω.1}=poissonMeasure rate (Ioi n) := by
  have eq : {ω : Epochs | n<ω.1}=Ioi n ×ˢ univ := by ext x;simp
  simp [epochLaw,eq]
theorem clip_sandwich (n : ℕ) (W : ℝ) (rate : ℝ≥0) (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    let cl := ((P.map (takeFrames n)).prod (epochLaw rate)) (limited n W E)
    let full := (P.prod (epochLaw rate)) (fullPlay W ⁻¹' E)
    cl≤full ∧ full≤cl+poissonMeasure rate (Ioi n) := by
  let D := Prod.map (takeFrames n) (id : Epochs→Epochs) ⁻¹' limited n W E
  let O : Set ((ℕ→Bool) × Epochs) := univ ×ˢ {ω | n<ω.1}
  have pr : ((P.map (takeFrames n)).prod (epochLaw rate)) (limited n W E)=(P.prod
    (epochLaw rate)) D := by
    have M := Measure.map_prod_map P (epochLaw rate) (takeFrames_meas n) measurable_id
    rw [Measure.map_id] at M;
    rw [M,Measure.map_apply ((takeFrames_meas n).prodMap measurable_id) (limited_meas _ _ mE)]
  have eq (x : (ℕ→Bool)×Epochs) : x∈D ↔ x.2.1≤n ∧ fullPlay W x∈E := by
    change (x.2.1≤n ∧ finitePlay n W (takeFrames n x.1,x.2)∈_) ↔ _
    exact and_congr_right (fun h => by rw [no_extrapolation n W x.1 x.2 h])
  have incl : fullPlay W ⁻¹' E ⊆ D∪O := by
    intro x hx;by_cases h : x.2.1≤n
    · exact Or.inl ((eq x).mpr ⟨h,hx⟩)
    · exact Or.inr ⟨mem_univ _,lt_of_not_ge h⟩
  have o : (P.prod (epochLaw rate)) O=poissonMeasure rate (Ioi
    n) := by simp [O,Measure.prod_prod,overflow_probability]
  dsimp only;rw [pr,←o]
  exact ⟨measure_mono (fun x hx => ((eq x).mp hx).2),(measure_mono incl).trans
    (measure_union_le _ _)⟩
end A62U12.Ideal
