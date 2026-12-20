/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorOperationalClock
public import LeanPool.TwoHarmonicPrice.NativeScalarBrownianPathLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Actual independent Brownian blocks at selector occupation clocks -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C201.AppendixB.Selector

@[simp]
theorem incrementShift_zero (w : ScalarBrownianPath) : halfLineIncrementShift 0 w = w := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  simp [w.2]

theorem incrementShift_add (s t : ℝ≥0) (w : ScalarBrownianPath) :
    halfLineIncrementShift (t + s) w =
      halfLineIncrementShift t (halfLineIncrementShift s w) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  simp only [halfLineIncrementShift_eval]
  have hu : s + (t + u) = (t + s) + u := by ac_rfl
  rw [hu, add_comm s t]
  abel

/-- A measurable family of measure-preserving fiber maps preserves the
literal independent product law. No independence premise is postulated. -/
theorem measurePreserving_variableFiber {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (f : X → Y → Y)
    (hf : Measurable (fun p : X × Y => (p.1, f p.1 p.2)))
    (hpres : ∀ x, MeasurePreserving (f x) ν ν) :
    MeasurePreserving (fun p : X × Y => (p.1, f p.1 p.2)) (μ.prod ν) (μ.prod ν) := by
  refine ⟨hf, Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA), Measure.prod_apply hA]
  apply lintegral_congr
  intro x
  have hsec : MeasurableSet ((fun y : Y => (x, y)) ⁻¹' A) :=
    (measurable_const.prodMk measurable_id) hA
  exact (hpres x).measure_preimage hsec.nullMeasurableSet

variable {Ω ι κ : Type*} [TopologicalSpace Ω] [Fintype ι] [Fintype κ]

/-- Indexes scalar Brownian paths by the component and the noise coordinate. -/
abbrev BlockNoise (ι κ : Type*) :=
  (ι × κ) → ScalarBrownianPath

/-- Gives the product Brownian path law for all component and noise indices. -/
def blockNoiseLaw : Measure (BlockNoise ι κ) :=
  Measure.pi (fun _ : ι × κ => nativeScalarBrownianPathLaw)

instance blockNoiseLaw_probability : IsProbabilityMeasure (blockNoiseLaw (ι := ι) (κ := κ)) := by
  unfold blockNoiseLaw
  infer_instance

variable (φ : Flow ℝ≥0 Ω) (C : ι → ℝ≥0 → Ω → ℝ≥0)
variable (hC : ∀ i, Continuous (Function.uncurry (C i)))
variable (hC0 : ∀ i x, C i 0 x = 0)
variable (hCadd : ∀ i s t x, C i (t + s) x = C i s x + C i t (φ s x))

/-- The full continuous future of every original block is retained. -/
def clockedNoiseFlow : Flow ℝ≥0 (Ω × BlockNoise ι κ)
    where
  toFun t p := (φ t p.1, fun ij => halfLineIncrementShift (C ij.1 t p.1) (p.2 ij))
  cont' := by
    refine (φ.continuous continuous_fst (continuous_fst.comp continuous_snd)).prodMk ?_
    apply continuous_pi
    intro ij
    exact
      continuous_halfLineIncrementShift.comp
        (((hC ij.1).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_apply ij).comp (continuous_snd.comp continuous_snd)))
  map_zero'
    p := by
    apply Prod.ext
    · exact φ.map_zero_apply p.1
    · funext ij
      simp only [hC0, incrementShift_zero]
  map_add' t s
    p := by
    apply Prod.ext
    · exact φ.map_add t s p.1
    · funext ij
      dsimp only
      rw [hCadd]
      rw [add_comm (C ij.1 s p.1) (C ij.1 t (φ s p.1))]
      exact incrementShift_add (C ij.1 s p.1) (C ij.1 t (φ s p.1)) (p.2 ij)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem clockedNoiseFlow_base (t : ℝ≥0) (p : Ω × BlockNoise ι κ) :
    (clockedNoiseFlow φ C hC hC0 hCadd t p).1 = φ t p.1 :=
  rfl

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem clockedNoiseFlow_block (t : ℝ≥0) (p : Ω × BlockNoise ι κ) (ij : ι × κ) :
    (clockedNoiseFlow φ C hC hC0 hCadd t p).2 ij =
      halfLineIncrementShift (C ij.1 t p.1) (p.2 ij) :=
  rfl

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]

omit [SecondCountableTopology Ω] in
/-- Clock times depend only on the selector base, independent of all XY
Brownian blocks. Pointwise Brownian shift invariance and Fubini therefore
prove invariance of the entire noise/base product, not just its marginal. -/
theorem measurePreserving_clockedNoiseFlow (μ : Measure Ω)
    (hφ : ∀ s, MeasurePreserving (φ s) μ μ) (s : ℝ≥0) :
    MeasurePreserving (clockedNoiseFlow φ C hC hC0 hCadd s)
      (μ.prod (blockNoiseLaw (ι := ι) (κ := κ))) (μ.prod blockNoiseLaw) := by
  let f (x : Ω) (w : BlockNoise ι κ) : BlockNoise ι κ := fun ij =>
    halfLineIncrementShift (C ij.1 s x) (w ij)
  have hf : Measurable (fun p : Ω × BlockNoise ι κ => (p.1, f p.1 p.2)) := by
    apply Measurable.prodMk measurable_fst
    apply Measurable.of_eval
    intro ij
    exact
      continuous_halfLineIncrementShift.measurable.comp
        ((((hC ij.1).comp (continuous_const (y := s) |>.prodMk continuous_id)).measurable.comp
              measurable_fst).prodMk
          ((measurable_pi_apply ij).comp measurable_snd))
  have hfix (x : Ω) : MeasurePreserving (f x) blockNoiseLaw blockNoiseLaw := by
    exact
      measurePreserving_pi _ _
        (fun ij =>
          measurePreserving_basedBrownianShift nativeScalarBrownianPathLaw_isPreBrownian
            (C ij.1 s x))
  have hfirst := measurePreserving_variableFiber μ blockNoiseLaw f hf hfix
  have hsecond :
    MeasurePreserving (Prod.map (φ s) id) (μ.prod (blockNoiseLaw (ι := ι) (κ := κ)))
      (μ.prod blockNoiseLaw) := by
    refine ⟨(hφ s).measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ (hφ s).measurable measurable_id, (hφ s).map_eq,
      Measure.map_id]
  exact hsecond.comp hfirst

end C201.AppendixB.Selector
