/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzbClippedPlayback

/-! Same randomized test on two deterministic prefix laws, with sharp
one-epsilon transfer and the asymmetric cost of clipping an unbounded tape. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Bridge MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
theorem playback_tv (n : ℕ) (W : ℝ) (rate : ℝ≥0) (P Q : Measure (Frames n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    {ε : ℝ≥0∞} (tv : eventTV P Q ≤ ε) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    (P.prod (epochLaw rate)) (limited n W E)≤(Q.prod (epochLaw rate)) (limited n W E)+ε ∧
    (Q.prod (epochLaw rate)) (limited n W E)≤(P.prod (epochLaw rate)) (limited n W E)+ε := by
  let D := limited n W E;have mD := limited_meas n W mE
  have one (A B : Measure (Frames n)) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
      (h : ∀ x : Epochs,A ((fun f => (f,x)) ⁻¹' D)≤B ((fun f => (f,x)) ⁻¹' D)+ε) :
      (A.prod (epochLaw rate)) D≤(B.prod (epochLaw rate)) D+ε := by
    rw [Measure.prod_apply_symm mD,Measure.prod_apply_symm mD]
    calc
      _≤∫⁻ x,B ((fun f => (f,x)) ⁻¹' D)+ε ∂epochLaw rate := lintegral_mono h
      _=_ := by rw [lintegral_add_right _ measurable_const];simp [D]
  exact ⟨one P Q (fun _ => ((eventTV_le _ _ _).mp tv _ (mD.preimage measurable_prodMk_right)).1),
    one Q P (fun _ => ((eventTV_le _ _ _).mp tv _ (mD.preimage measurable_prodMk_right)).2)⟩
theorem grid_full_range (n : ℕ) (W : ℝ) (rate : ℝ≥0) (P : Measure (Frames n))
    [IsProbabilityMeasure P] (Q : Measure (ℕ → Bool)) [IsProbabilityMeasure Q] {ε : ℝ≥0∞}
    (tv : eventTV P (Q.map (takeFrames n)) ≤ ε) (E : Set (Icc 0 W → Bool))
    (mE : MeasurableSet E) :
    let target := (P.prod (epochLaw rate)) (limited n W E)
    let rival := (Q.prod (epochLaw rate)) (fullPlay W ⁻¹' E)
    target ≤ rival + ε ∧ rival ≤ target + ε + poissonMeasure rate (Ioi n) := by
  let : IsProbabilityMeasure (Q.map (takeFrames n)) :=
    (Measure.isProbabilityMeasure_map_iff (takeFrames_meas n).aemeasurable).mpr inferInstance
  obtain ⟨l, r⟩ := playback_tv n W rate P (Q.map (takeFrames n)) tv E mE
  obtain ⟨a, b⟩ := clip_sandwich n W rate Q E mE
  exact ⟨l.trans (add_le_add_left a ε), b.trans (add_le_add_left r _)⟩
end A62U12.Ideal
