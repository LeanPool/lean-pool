/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B139.NativePlayback
public import LeanPool.BinaryMovieApproximation.U12B136.Observed
public import LeanPool.BinaryMovieApproximation.U12B134.Proxy

/-! Project the exact hidden playback equality through the original binary
observation and use the identical clock in the measured finite-bin comparison.
The cap and entropy contraction belong to this same native rival. -/

@[expose] public section
namespace U12B139
open Set MeasureTheory ProbabilityTheory A62U12 A62U12.Path A62U12.Ideal
  A62U12.Flow A62U12.Bridge A62U12.Family U12B105 U12B134 U12B136
open scoped NNReal ENNReal
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Boolean observation tape at the deterministic mesh times of a hidden path. -/
def nativeTape (b : X → Bool) (h : ℝ) (f : ℝ → X) : ℕ→Bool :=
  frameTape (b ∘ f) h

omit [DecidableEq X] in
omit [Fintype X] in
theorem nativeTape_meas [Finite X] (b : X → Bool) (h : ℝ) : Measurable (nativeTape b h) := by
  classical
  let := Fintype.ofFinite X
  exact
    Measurable.of_eval (fun j=>(measurable_of_countable b).comp (measurable_pi_apply ((j:ℝ)*h)))

theorem observed_native_playback (C : Rival X) (b : X → Bool) (P Q : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h : ℝ} (hh : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h hh)) Q)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : ℝ} (T0 : 0 < T) :
    (((P.map (nativeTape b h)).prod (epochLaw (T/h).toNNReal)).map (fullPlay T))=
      Q.map (readWindow b 0 T) := by
  let ν := epochLaw (T/h).toNNReal
  let c (f : Icc 0 T→X) (t : Icc 0 T) := b (f t)
  have mc : Measurable c :=
    Measurable.of_eval (fun j=>(measurable_of_countable b).comp (measurable_pi_apply j))
  have left : ((P.map (nativeTape b h)).prod ν).map (fullPlay T)=
      ((P.prod ν).map (retimeHidden T h)).map c := by
    have m := Measure.map_prod_map P ν (nativeTape_meas b h) (measurable_id (α:=Epochs))
    rw [Measure.map_id] at m
    rw [m,Measure.map_map (fullPlay_meas T) ((nativeTape_meas b h).prodMap measurable_id),
      Measure.map_map mc (retimeHidden_meas T h)]
    rfl
  have right : (Q.map (windowHidden T)).map c = Q.map (readWindow b 0 T) := by
    rw [Measure.map_map mc (windowHidden_meas T)]
    congr 1
    funext f t
    change b (f t)=b (f ((t:ℝ)+0))
    rw [add_zero]
  change ((P.map (nativeTape b h)).prod ν).map (fullPlay T)=_
  rw [left,native_hidden_window C P Q lp hh lq T0,right]

/-- Original S6 observable comparison, now with the full measured event of
the *same* native proxy whose exit rates and dissipation are controlled.
The accuracy budget is that of CP27; no asymptotic rate is assumed. -/
theorem capped_observed_native_bin (C : Rival X) (b : X → Bool) (P Q : Measure (ℝ → X))
    (lp : hiddenLaw (rivalSkeleton C) P) {h L R W : ℝ} (hh : 0 < h)
    (lq : hiddenLaw (rivalSkeleton (retimedRival C h hh)) Q) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (L0 : 0 ≤ L) (R0 : 0 ≤ R) (T0 : 0 < L + R) (k c hc u v z l r)
    {ε : ℝ≥0∞}
    (tv :
      eventTV ((idealFilm k c hc).map (gridPrefix ⌊W / h⌋₊ h L))
          ((P.map (nativeTape b h)).map (takeFrames ⌊W / h⌋₊)) ≤
        ε) :
    let rate := ((L + R) / h).toNNReal
    let target := idealFilm k c hc (directed k u v z L R (times l r))
    let rival := (Q.map (readWindow b 0 (L + R))) (windowTest k u v z L R (times l r))
    let e := errorBudget h L R W rate
    (target ≤ rival + ε + e ∧ rival ≤ target + e + ε + poissonMeasure rate (Ioi ⌊W / h⌋₊)) ∧
      (∀ i, exits (retimedRival C h hh) i ≤ 1 / h) ∧
        dissipation (retimedRival C h hh) ≤ dissipation C := by
  let N := P.map (nativeTape b h)
  let : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff (nativeTape_meas b h).aemeasurable).mpr
      inferInstance
  let rate := ((L + R) / h).toNNReal
  have mJ : MeasurableSet (times l r) := measurableSet_Ioc.preimage measurable_coe_nnreal_real
  have law := observed_versus_full hh L0 R0 T0 k c hc u v z l r rate N tv
  dsimp only at law ⊢
  have e := observed_native_playback C b P Q lp hh lq T0
  have applyLaw :=
    congrArg
      (fun M : Measure (Icc 0 (L + R) → Bool) => M (windowTest k u v z L R (times l r))) e
  rw [Measure.map_apply (fullPlay_meas _) (windowTest_meas k u v z L R mJ)] at applyLaw
  change
    (N.prod (epochLaw rate)) (fullPlay (L + R) ⁻¹' windowTest k u v z L R (times l r)) =
      _ at applyLaw
  rw [applyLaw] at law
  exact
    ⟨law, fun i => (retimed_exit_cap C hh i).trans (min_le_left ..),
      native_poisson_proxy_entropy_contracts C hh⟩

end
end U12B139
