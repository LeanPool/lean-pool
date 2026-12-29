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

theorem named_native_eq (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] :
    Lp.fourierTransformₗᵢ V ℂ = unitary V := by
  let N := Lp.fourierTransformₗᵢ V ℂ
  let C := unitary V
  apply LinearIsometryEquiv.ext
  intro v
  have dense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure V)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  apply dense.induction_on v (p:=fun v => N v = C v) (isClosed_eq N.continuous C.continuous)
  intro s
  have hf : Integrable (⇑(s.toLp 2 (volume : Measure V))) volume := s.integrable.congr
    (s.coeFn_toLp (p := 2) two_ne_zero).symm
  have mid : N (s.toLp 2 volume) = (𝓕 s).toLp 2 volume := SchwartzMap.toLp_fourier_eq s
  change N (s.toLp 2 volume) = C (s.toLp 2 volume)
  rw [mid]
  apply Lp.ext
  have classicalRead := (unitary_reads_both V (s.toLp 2 (volume : Measure V)) hf).1
  have raw : (𝓕 (⇑s) : V → ℂ) =ᵐ[volume] (𝓕 (⇑(s.toLp 2 (volume : Measure V))) : V → ℂ) :=
    Eventually.of_forall fun x => Real.fourier_congr_ae (s.coeFn_toLp (p := 2) two_ne_zero).symm x
  exact ((𝓕 s).coeFn_toLp (p := 2) two_ne_zero).trans (raw.trans classicalRead.symm)

end C181Broader.ClassicalSynthesis
