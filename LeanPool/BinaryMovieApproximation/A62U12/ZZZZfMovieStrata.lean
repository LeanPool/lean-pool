/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZeStoppedHistory

/-! Exact all-cap disintegration of CP10's ordinary-origin movie, including
its original measurable evaluation-space event (not an interpolated grid). -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Bridge A62U12.Family A62U12.Flow A62U12.Palm A62U12.Mark
open scoped ENNReal NNReal
variable {W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
/-- Mass of the duration density strictly beyond the specified elapsed time. -/
def exitTail (f : ℝ → ℝ≥0∞) (s : ℝ) := ∫⁻ t in Ioi s,f t
theorem exitTail_meas {f : ℝ → ℝ≥0∞} (mf : Measurable f) : Measurable (exitTail f) := by
  have e (s : ℝ) : exitTail f s=∫⁻ t,(if s<t then f t else 0) := (lintegral_indicator
    measurableSet_Ioi f).symm
  simp_rw [funext e]
  exact ((mf.comp measurable_snd).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const).lintegral_prod_right'
/-- Indicator that a Boolean trace restricted to the observation window belongs to the event. -/
def eventPay (T : ℝ) (E : Set (Icc 0 T → Bool)) (m : ℝ → Bool) : ℝ≥0∞ :=
    E.indicator 1 (fun t => m t)
theorem eventPay_meas (T : ℝ) {E : Set (Icc 0 T → Bool)} (hm : MeasurableSet E) :
    Measurable (eventPay T E) := (measurable_const.indicator hm).comp (Measurable.of_eval
      (fun _ => measurable_pi_apply _))
variable (K : W → W → ℝ≥0∞) (f : W → ℝ → ℝ≥0∞) (c : W → Bool) (T : ℝ) (P : (ℝ → Bool) → ℝ≥0∞)
theorem origin_history (p : W → ℝ≥0∞) (mf : ∀ w, Measurable (f w)) (mP : Measurable P) (n : ℕ)
    (hT : 0 ≤ T) :
    initial ((clockBase W).prod uniformFraction)
        (fun r : Marked W × Fraction => (r.1.2 : ℝ≥0∞)) (fun r => draw p (rawRows f) r.1)
        (origin c) (vTape K f c T P n) =
      ∑ u, p u * historyLaw K f c T P (exitTail (f u)) n 0 u (fun _ => c u) := by
  let V := vTape K f c T P n
  have mV : Measurable V := vTape_meas K f c T P mf mP n
  let g (r : Marked W × Fraction) :=
    ((r.1.2 : ℝ≥0∞) * draw p (rawRows f) r.1) * V (origin c r)
  have mg : Measurable g :=
    (((by fun_prop : Measurable (fun r : Marked W × Fraction => (r.1.2 : ℝ≥0∞))).mul
          ((draw_meas p _ (rawRows_meas mf)).comp measurable_fst))).mul
      (mV.comp (origin_meas _ (measurable_of_countable _)))
  change (∫⁻ r, g r ∂(clockBase W).prod uniformFraction) = _
  rw [lintegral_prod _ mg.aemeasurable, clockBase,
    lintegral_prod _ mg.lintegral_prod_right'.aemeasurable, lintegral_count, tsum_fintype]
  apply Finset.sum_congr rfl; intro u _
  let F (s : ℝ) := V (s, u, fun _ => c u)
  have mF : Measurable F := mV.comp (by fun_prop)
  let b (t : ℝ≥0) := f u t * ((t : ℝ≥0∞) * ∫⁻ θ, F (residualTime t θ) ∂uniformFraction)
  have mr : Measurable (fun z : ℝ≥0 × Fraction => F (residualTime z.1 z.2)) :=
    mF.comp (by unfold residualTime; fun_prop)
  have mb : Measurable b :=
    ((mf u).comp measurable_coe_nnreal_real).mul
      ((by fun_prop : Measurable (fun t : ℝ≥0 => (t : ℝ≥0∞))).mul mr.lintegral_prod_right')
  calc
    _ = ∫⁻ t : ℝ≥0, p u * b t ∂clockVol := by
      apply lintegral_congr; intro t
      have e (θ : Fraction) :
        g ((u, t), θ) = ((t : ℝ≥0∞) * (p u * f u t)) * F (residualTime t θ) := rfl
      simp_rw [e];
      rw [lintegral_const_mul (f := fun θ : Fraction => F (residualTime t θ)) _
          (mF.comp (show Measurable (residualTime t) by unfold residualTime; fun_prop))]
      dsimp [b]; ring
    _ = p u * useTime K f c T P (exitTail (f u)) n 0 u (fun _ => c u) := by
      rw [lintegral_const_mul _ mb]; apply congrArg (p u * ·)
      dsimp only [b]; rw [residual_disintegration (mf u) mF]
      simp [useTime, exitTail, F, V]
    _ = _ := by rw [capped_history _ _ _ _ _ mf mP n 0 hT _ _ _ (exitTail_meas (mf u))]
theorem movie_history (p : W → ℝ≥0∞) (mf : ∀ w, Measurable (f w)) (hT : 0 ≤ T)
    (E : Set (Icc 0 T → Bool)) (hm : MeasurableSet E) :
    movieEvent (clockBase W) uniformFraction (clockBase W) c (draw p (rawRows f)) (regDraw K
      (rawRows f)) T E=
    ⨆ n,∑ u,p u*historyLaw K f c T (eventPay T E) (exitTail (f u)) n 0 u (fun _ => c u) := by
  classical
  apply iSup_congr;intro n
  have eq (h : Tape W) : (clip T ⁻¹' E).indicator (1 : Tape W→ℝ≥0∞) h=eventPay T E h.2.2 := by
    change (if clip T h ∈ E then 1 else 0)=(if clip T h∈E then 1 else 0);rfl
  simp only [funext eq];exact origin_history _ _ _ _ _ p mf (eventPay_meas _ hm) n hT
end A62U12.Path
