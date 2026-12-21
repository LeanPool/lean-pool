/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmClockConcat

/-! # Airy fredholm clock permutation -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PathLaws

/-- Relabeling the finite clock coordinate preserves every tuple integral with
counting measure on labels and a common height measure. This is the finite-label
change of variables used to restore increasing clock order after the time
reflection in DOV `L:reverseW`; its measure transport is the verified
`fredholm_integral_clock_permutation` argument in the Open Math OS
`airy-fredholm-clock-permutation/Verify.lean` file. -/
theorem fredholm_integral_clock_permutation {k m : ℕ} (e : Fin k ≃ Fin k)
    (ν : Measure ℝ) [SigmaFinite ν]
    (F : (Fin m → Fin k × ℝ) → ℝ) :
    (∫ z : Fin m → Fin k × ℝ, F (fun i => (e (z i).1, (z i).2))
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν))) =
    ∫ z : Fin m → Fin k × ℝ, F z
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν)) := by
  let label : Fin k ≃ᵐ Fin k :=
    ⟨e, measurable_of_finite _, measurable_of_finite _⟩
  let clock := MeasurableEquiv.prodCongr label (MeasurableEquiv.refl ℝ)
  -- Relabeling permutes the singleton masses in counting measure.
  have hlabel : (Measure.count : Measure (Fin k)).map label = Measure.count := by
    simp only [Measure.count]
    rw [Measure.map_sum label.measurable.aemeasurable]
    simp only [Measure.map_dirac' label.measurable, Measure.sum_fintype]
    exact Equiv.sum_comp e Measure.dirac
  let μ := (Measure.count : Measure (Fin k)).prod ν
  -- Pair the label transport with the identity on the common height measure.
  have hp : MeasurePreserving clock μ μ := by
    refine ⟨clock.measurable, ?_⟩
    change μ.map (Prod.map label id) = μ
    rw [← Measure.map_prod_map _ _ label.measurable measurable_id, hlabel, Measure.map_id]
  let clocks : (Fin m → Fin k × ℝ) ≃ᵐ (Fin m → Fin k × ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ => clock)
  -- Restore the tuple clock coordinatewise on the full product measure.
  have hclocks : MeasurePreserving clocks
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => μ) :=
    measurePreserving_pi _ _ (fun _ => hp)
  exact hclocks.integral_comp clocks.measurableEmbedding F

/-- A common column weight is transported together with the clock labels in
the physical Airy Fredholm coefficient. This is the weighted helper for the
clock restoration in the Airy flip at DOV `E:Azkx2` (`L:reverseW`). -/
theorem physicalAiryFredholmCoefficient_clock_permutation {k m : ℕ}
    (e : Fin k ≃ Fin k) (clock : Fin k → ℝ)
    (w : Fin k × ℝ → ℝ)
    (ν : Measure ℝ) [SigmaFinite ν] :
    (∫ z : Fin m → Fin k × ℝ,
      (Matrix.of fun i j =>
        w (e (z j).1, (z j).2) *
          physicalAirySpectralKernel
            (clock (e (z j).1) - clock (e (z i).1)) (z i).2 (z j).2
        ).det
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν))) =
    (∫ z : Fin m → Fin k × ℝ,
      (Matrix.of fun i j =>
        w (z j) *
          physicalAirySpectralKernel
            (clock (z j).1 - clock (z i).1) (z i).2 (z j).2
        ).det
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν))) := by
  classical
  -- Specialize the arbitrary tuple transport to the weighted Airy determinant.
  exact fredholm_integral_clock_permutation e ν (fun z : Fin m → Fin k × ℝ =>
    (Matrix.of fun i j =>
      w (z j) *
        physicalAirySpectralKernel
          (clock (z j).1 - clock (z i).1) (z i).2 (z j).2
      ).det)

/-- The counting by Lebesgue volume instance of the weighted physical Airy
Fredholm coefficient transport used in the flip helper at DOV `E:Azkx2`.
This explicit specialization fixes the height measure to `volume`. -/
theorem physicalAiryFredholmCoefficient_clock_permutation_volume {k m : ℕ}
    (e : Fin k ≃ Fin k) (clock : Fin k → ℝ) (w : Fin k × ℝ → ℝ) :
    (∫ z : Fin m → Fin k × ℝ,
      (Matrix.of fun i j => w (e (z j).1, (z j).2) *
        physicalAirySpectralKernel
          (clock (e (z j).1) - clock (e (z i).1)) (z i).2 (z j).2).det
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod volume))) =
    (∫ z : Fin m → Fin k × ℝ,
      (Matrix.of fun i j => w (z j) *
        physicalAirySpectralKernel
          (clock (z j).1 - clock (z i).1) (z i).2 (z j).2).det
      ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod volume))) := by
  -- Instantiate the common height measure with Lebesgue volume.
  exact physicalAiryFredholmCoefficient_clock_permutation e clock w volume

/-- The weighted physical Airy Fredholm series is invariant under simultaneous
relabeling of its clock list and shared column weight. This supplies the
clock restoration for the Airy flip at DOV `E:Azkx2` (`L:reverseW`). -/
theorem physicalAiryFredholmSeries_clock_permutation {k : ℕ}
    (e : Fin k ≃ Fin k) (clock : Fin k → ℝ) (w : Fin k × ℝ → ℝ)
    (ν : Measure ℝ) [SigmaFinite ν] :
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ,
        (Matrix.of fun i j =>
          w (e (z j).1, (z j).2) *
            physicalAirySpectralKernel
              (clock (e (z j).1) - clock (e (z i).1)) (z i).2 (z j).2
          ).det
        ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν)) =
    ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ,
        (Matrix.of fun i j =>
          w (z j) *
            physicalAirySpectralKernel
              (clock (z j).1 - clock (z i).1) (z i).2 (z j).2
          ).det
        ∂(Measure.pi (fun _ => (Measure.count : Measure (Fin k)).prod ν)) := by
  apply tsum_congr
  intro m
  -- Compare every coefficient, retaining its common signed factorial factor.
  rw [physicalAiryFredholmCoefficient_clock_permutation e clock w ν]

end PathLaws
