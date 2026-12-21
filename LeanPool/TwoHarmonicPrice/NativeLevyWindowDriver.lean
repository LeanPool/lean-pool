/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticLevyJoin
public import LeanPool.TwoHarmonicPrice.NativeMartingaleContinuousPrefix
public import LeanPool.TwoHarmonicPrice.NativeOriginalBrownianCell

/-! The exact original-filtration driver witness used by the signed weak windows. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped NNReal RealInnerProductSpace

namespace C201.Levy
open C201.AppendixB.Path

theorem incrementGaussian_coordinates (d : ℕ) (v : ℝ≥0) :
    (incrementGaussian (EuclideanSpace ℝ (Fin d)) v).map ofLp =
      Measure.pi (fun _ : Fin d => gaussianReal 0 v) := by
  let c := Real.sqrt (v : ℝ)
  have hm : Measurable (@ofLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable
  have ht : Measurable (@toLp 2 (Fin d → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  have hs : Measurable (fun x : EuclideanSpace ℝ (Fin d) => c • x) := by fun_prop
  rw [incrementGaussian, ← map_pi_eq_stdGaussian, Measure.map_map hm hs,
    Measure.map_map (hm.comp hs) ht]
  change (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun z j => c * z j) = _
  let (_ : Fin d) : IsFiniteMeasure ((gaussianReal 0 1).map (fun z => c * z)) :=
    (gaussianReal 0 1).isFiniteMeasure_map _
  rw [Measure.pi_map_pi (f := fun _ z => c * z) (fun _ => by fun_prop)]
  have ev : (⟨c ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  simp_rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  exact congrArg (fun r => Measure.pi fun _ : Fin d => gaussianReal 0 r) ev

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

theorem original_window_driver_of_brackets (hM : ∀ i, Martingale (fun r ω => W r ω i) F P)
    (hQ :
      ∀ i j, Martingale (fun r ω => W r ω i * W r ω j - (if i = j then (r : ℝ) else 0)) F P)
    (h0 : ∀ᵐ ω ∂P, W 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (T : ℝ≥0) :
    let G := fun r : Icc (0 : ℝ) (T : ℝ) => F (closedWindowNNReal r)
    let U := fun (r : Icc (0 : ℝ) (T : ℝ)) (ω : Ω) (j : Fin d) => W (closedWindowNNReal r) ω j
    NativeWindowDriverWitness P G U ∧
      (∀ s t,
          s ≤ t →
            HasLaw (fun ω j => U t ω j - U s ω j)
              (Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
              P) ∧
        (∀ᵐ ω ∂P, ∀ j, Continuous (fun t => U t ω j)) := by
  intro G U
  have hw : Adapted F W := by
    intro t
    let : MeasurableSpace Ω := F t
    exact
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp
        (Measurable.of_eval fun i => ((hM i).stronglyMeasurable t).measurable)
  have dir := directional_squares_of_coordinates hM hQ
  have e := compensated_of_directional_squares (fun θ => (dir θ).1) (fun θ => (dir θ).2) h0 hc
  have b := isBrownianReal_coordinate hw e h0 hc
  have mono : Monotone (@closedWindowNNReal T) := fun _ _ h => h
  have law (s t : Icc (0 : ℝ) (T : ℝ)) (h : s ≤ t) :
    HasLaw (fun ω j => U t ω j - U s ω j)
      (Measure.pi fun _ : Fin d => gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ)))) P := by
    have a := law_increment hw e (mono h)
    have htime :
      Real.toNNReal ((t : ℝ) - (s : ℝ)) = closedWindowNNReal t - closedWindowNNReal s := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr h), NNReal.coe_sub (mono h)]
      rfl
    rw [htime, ← incrementGaussian_coordinates]
    exact
      (HasLaw.comp (Y := @ofLp 2 (Fin d → ℝ))
        ⟨(PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable, rfl⟩ a)
  have stats (s t : Icc (0 : ℝ) (T : ℝ)) (h : s ≤ t) (i : Fin d) :=
    native_scalar_brownian_cell P (fun r ω => W r ω i) (b i).toIsPreBrownianReal (mono h)
  refine
    ⟨⟨fun _ _ h => F.mono (mono h), fun _ => F.le _, fun s j =>
        ((hM j).stronglyMeasurable _).measurable, ?_, ?_, fun s t h i => (stats s t h i).2.1,
        fun s t h i => (stats s t h i).2.2.2.1, fun s t h i => (stats s t h i).2.2.1,
        fun s t h i => (stats s t h i).2.2.2.2⟩,
      law, ?_⟩
  · intro s t h
    refine indep_of_indep_of_le_right (indep_increment_original hw e (mono h)) ?_
    have hm := (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable
    exact
      (hm.comp
          (show
            Measurable[MeasurableSpace.comap
                  (fun ω => W (closedWindowNNReal t) ω - W (closedWindowNNReal s) ω)
                  inferInstance]
              (fun ω => W (closedWindowNNReal t) ω - W (closedWindowNNReal s) ω)
            from Measurable.of_comap_le le_rfl)).comap_le
  · intro s t h
    have hvi (i : Fin d) :=
      (measurePreserving_eval
            (fun _ : Fin d => gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
            i).hasLaw.fun_comp
        (law s t h)
    exact (iIndepFun_iff_hasLaw_pi_pi hvi).2 (law s t h)
  · exact
      hc.mono fun ω h j =>
        (PiLp.continuous_apply 2 _ j).comp (h.comp (continuous_closedWindowNNReal T))

end C201.Levy
