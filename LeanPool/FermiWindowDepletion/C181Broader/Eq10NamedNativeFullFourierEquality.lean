/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalL2Unitary
public import Mathlib.Analysis.Fourier.LpSpace

/-! Direct literal reconciliation with the pinned original native whole-plane Fourier transform.
The standard Schwartz action fixes an L² unitary uniquely. No extra transform/readback condition
is left in the statement. -/
public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped FourierTransform ENNReal
namespace C181Broader.ClassicalSynthesis

/-- The classical unitary sends the class of a Schwartz function to that of its transform. -/
private theorem unitary_toLp (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (s : 𝓢(V, ℂ)) :
    unitary V (s.toLp 2 volume) = (𝓕 s).toLp 2 volume := by
  have read := s.coeFn_toLp (p := 2) (μ := (volume : Measure V)) two_ne_zero
  have hf : Integrable (⇑(s.toLp 2 (volume : Measure V))) volume := s.integrable.congr read.symm
  apply Lp.ext
  have classicalRead := (unitary_reads_both V (s.toLp 2 (volume : Measure V)) hf).1
  have raw : (𝓕 (⇑(s.toLp 2 (volume : Measure V))) : V → ℂ) = 𝓕 (⇑s) :=
    funext fun x => Real.fourier_congr_ae read x
  rw [raw] at classicalRead
  exact classicalRead.trans ((𝓕 s).coeFn_toLp (p := 2) two_ne_zero).symm

theorem named_native_eq (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] :
    Lp.fourierTransformₗᵢ V ℂ = unitary V := by
  apply LinearIsometryEquiv.ext
  intro v
  have dense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply dense.induction_on v (p := fun v => Lp.fourierTransformₗᵢ V ℂ v = unitary V v)
    (isClosed_eq (Lp.fourierTransformₗᵢ V ℂ).continuous (unitary V).continuous)
  intro s
  exact (SchwartzMap.toLp_fourier_eq s).trans (unitary_toLp V s).symm

end C181Broader.ClassicalSynthesis
