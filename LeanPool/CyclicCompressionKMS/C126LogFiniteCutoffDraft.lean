/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126LogShiftedInverseKernel
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Historical development note before the 2026-11-26 pinned build.

Focused compilation and ordinary axiom audit passed, 2026-10-22; joined saved-source cold build
and final review remain pending.
Finite cutoff only. Strict PosDef and rectangular isometry are retained.
The compact positive spectrum discharges all integration hypotheses.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C126LogFiniteCutoffDraft

open C126LogCutoffDraft

variable {J K I : Type*} [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq J] [DecidableEq K] [DecidableEq I]

/-- The scalar logarithm integral truncated to the interval from zero to the cutoff. -/
def cutoff (T x : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) T, kernel t x

/-- Fixed rectangular compression is linear, rather than multiplicative. -/
def compressionCLM (V : Matrix K J ℂ) :
    Matrix K K ℂ →L[ℝ] Matrix J J ℂ :=
  LinearMap.toContinuousLinearMap
    ((mulRightLinearMap J ℝ V).comp
      (mulLeftLinearMap K ℝ Vᴴ))

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
@[simp] lemma compressionCLM_apply (V : Matrix K J ℂ) (X : Matrix K K ℂ) :
    compressionCLM V X = Vᴴ * X * V := rfl

omit [Fintype J] [DecidableEq K] in
lemma compression_posDef [Finite J] (M : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hM : M.PosDef) (hV : Vᴴ * V = 1) :
    (Vᴴ * M * V).PosDef := by
  let _ : Fintype J := Fintype.ofFinite J
  exact hM.conjTranspose_mul_mul_same (C126ResolventCompression.isometry_mulVec_injective V hV)

/-- Continuity is needed only at nonnegative parameters and positive spectrum. -/
lemma kernel_continuousOn (X : Matrix I I ℂ) (hX : X.PosDef) (T : ℝ) :
    ContinuousOn (Function.uncurry kernel)
      (Set.Icc (0 : ℝ) T ×ˢ spectrum ℝ X) := by
  have hpositive : ∀ x ∈ spectrum ℝ X, 0 < x := by
    intro x hx
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hX.eigenvalues_pos i
  have hfirst : ContinuousOn (fun p : ℝ × ℝ => (p.2 + p.1)⁻¹)
      (Set.Icc (0 : ℝ) T ×ˢ spectrum ℝ X) :=
    (continuousOn_snd.add continuousOn_fst).inv₀ (by
      intro p hp
      exact ne_of_gt (add_pos_of_pos_of_nonneg (hpositive p.2 hp.2) hp.1.1))
  have hsecond : ContinuousOn (fun p : ℝ × ℝ => (1 + p.1)⁻¹)
      (Set.Icc (0 : ℝ) T ×ˢ spectrum ℝ X) :=
    (continuousOn_const.add continuousOn_fst).inv₀ (by
      intro p hp
      exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) hp.1.1))
  change ContinuousOn (fun p : ℝ × ℝ => (p.2 + p.1)⁻¹ - (1 + p.1)⁻¹) _
  exact hfirst.sub hsecond

/-- One-matrix CFC/set-integral interchange, together with the exact matrix
integrability needed downstream. No analytic hypothesis remains a premise. -/
lemma cfc_cutoff_eq_and_integrable (X : Matrix I I ℂ) (hX : X.PosDef) (T : ℝ) :
    (cfc (cutoff T) X = ∫ t in Set.Icc (0 : ℝ) T, resolventKernel X t) ∧
      IntegrableOn (resolventKernel X) (Set.Icc (0 : ℝ) T) := by
  have hc := kernel_continuousOn X hX T
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T ×ˢ spectrum ℝ X) :=
    isCompact_Icc.prod (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) X)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hc
  have hBae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      ∀ x ∈ spectrum ℝ X, ‖kernel t x‖ ≤ B :=
    ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht x hx => hB (t, x) ⟨ht, hx⟩)
  have hBi : HasFiniteIntegral (fun _ : ℝ => B)
      (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    (integrableOn_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
      (C := B) isCompact_Icc.measure_ne_top).hasFiniteIntegral
  have hi : IntegrableOn (fun t : ℝ => cfc (kernel t) X)
      (Set.Icc (0 : ℝ) T) :=
    integrableOn_cfc (μ := volume) measurableSet_Icc kernel (fun _ => B)
      X hc hBae hBi hX.isHermitian
  have heq : cfc (cutoff T) X =
      ∫ t in Set.Icc (0 : ℝ) T, cfc (kernel t) X := by
    change cfc (fun x : ℝ => ∫ t in Set.Icc (0 : ℝ) T, kernel t x) X =
      ∫ t in Set.Icc (0 : ℝ) T, cfc (kernel t) X
    exact cfc_setIntegral (μ := volume) measurableSet_Icc kernel (fun _ => B)
      X hc hBae hBi hX.isHermitian
  have hrewrite : (fun t : ℝ => cfc (kernel t) X) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) T)] resolventKernel X :=
    ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht => cfc_shifted_inverse_kernel X hX t ht.1)
  exact ⟨heq.trans (integral_congr_ae hrewrite), hi.congr hrewrite⟩

lemma resolventKernel_compression_le (M : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hM : M.PosDef) (hV : Vᴴ * V = 1) (t : ℝ) (ht : 0 ≤ t) :
    resolventKernel (Vᴴ * M * V) t ≤ compressionCLM V (resolventKernel M t) := by
  have hr := C126ResolventCompression.shifted_inverse_compression_le M V t hM ht hV
  rw [compression_shift M V hV t] at hr
  have hs := sub_le_sub_right hr ((1 + t)⁻¹ • (1 : Matrix J J ℂ))
  simpa only [resolventKernel, compressionCLM_apply, Matrix.mul_sub,
    Matrix.sub_mul, compression_smul_one V hV] using hs

/-- Precise finite cutoff Jensen inequality. The target only concerns
the CFC of the finite resolvent-difference integral, not the logarithm limit. -/
theorem cutoff_compression_le (M : Matrix K K ℂ) (V : Matrix K J ℂ)
    (hM : M.PosDef) (hV : Vᴴ * V = 1) (T : ℝ) (_hT : 0 ≤ T) :
    cfc (cutoff T) (Vᴴ * M * V) ≤ Vᴴ * cfc (cutoff T) M * V := by
  have hA := compression_posDef M V hM hV
  obtain ⟨hAeq, hAi⟩ := cfc_cutoff_eq_and_integrable (Vᴴ * M * V) hA T
  obtain ⟨hMeq, hMi⟩ := cfc_cutoff_eq_and_integrable M hM T
  have hrighti : IntegrableOn (fun t => compressionCLM V (resolventKernel M t))
      (Set.Icc (0 : ℝ) T) :=
    (compressionCLM V).integrable_comp hMi
  calc
    cfc (cutoff T) (Vᴴ * M * V) =
        ∫ t in Set.Icc (0 : ℝ) T, resolventKernel (Vᴴ * M * V) t := hAeq
    _ ≤ ∫ t in Set.Icc (0 : ℝ) T, compressionCLM V (resolventKernel M t) :=
      setIntegral_mono_on hAi hrighti measurableSet_Icc
        (fun t ht => resolventKernel_compression_le M V hM hV t ht.1)
    _ = compressionCLM V (∫ t in Set.Icc (0 : ℝ) T, resolventKernel M t) :=
      (compressionCLM V).integral_comp_comm hMi
    _ = Vᴴ * cfc (cutoff T) M * V := by rw [← hMeq]; rfl


end C126LogFiniteCutoffDraft
