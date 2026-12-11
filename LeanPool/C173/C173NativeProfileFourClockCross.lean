/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourClockCube
public import LeanPool.C173.C173NativeProfileFourDateAssignment
public import LeanPool.C173.C173NativeProfileFourKernelPermutation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Ring.List

/-! # The 24 original bright Wick contractions agree under physical clocks -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal BigOperators
namespace C173.Call47

open Pathwise Call35 Call40

private theorem four_zip_order (C : Fin 4 → Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    (List.zipWith C (List.finRange 4) (List.ofFn σ)).prod = ∏ i, C i (σ i) := by
  have he : List.zipWith C (List.finRange 4) (List.ofFn σ) = List.ofFn (fun i ↦ C i (σ i)) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_zipWith, List.getElem_finRange, List.getElem_ofFn, List.getElem_ofFn]
      rfl
  rw [he, List.prod_ofFn]

private theorem clock_list_integral {A X : Type} [MeasurableSpace X] (μ : Measure X)
    (l : List A) (f : A → X → ℝ) (h : ∀ a ∈ l, Integrable (f a) μ) :
    Integrable (fun x ↦ sumRows (fun a ↦ f a x) l) μ ∧
      (∫ x, sumRows (fun a ↦ f a x) l ∂μ) = sumRows (fun a ↦ ∫ x, f a x ∂μ) l := by
  induction l with
  | nil => simp [sumRows]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    obtain ⟨hi, he⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    constructor
    · exact ha.add hi
    · change (∫ x, f a x + sumRows (fun b ↦ f b x) l ∂μ) = _
      rw [integral_add ha hi, he]
      rfl

/-- Each actual Wick assignment contributes the same ordinary Lebesgue
E8 contraction, with exactly the full physical 24 multiplicity. The
given four profiles are needed only to vanish off physical time and be
continuous; the application uses original bridge covariances. -/
theorem nativeProfile_four_clock_cross_contraction (α κ : ℝ) (H : ℝ≥0)
    (B : Fin 4 → ℝ → ℝ) (hB : ∀ i, Continuous (B i))
    (hzero : ∀ i s, s ∉ Set.Icc 0 (H : ℝ) → B i s = 0) :
    let τ := tupleTimeMeasure H (fun _ : Fin 4 ↦ .force)
    (∫ t : Fin 4 → Horizon (H : ℝ), nativeProfileFourTimeKernel α κ (fun i ↦ (t i : ℝ)) *
      nativeProfileFourCrossInjection (fun i j ↦ B i (t j)) (List.finRange 4) (List.finRange
        4) ∂τ) =
      24 * ∫ x : Fin 4 → ℝ, nativeProfileFourTimeKernel α κ x * ∏ i, B i (x i) := by
  classical
  dsimp only
  let τ := tupleTimeMeasure H (fun _ : Fin 4 ↦ .force)
  let : IsFiniteMeasure τ := Call44.tuple_time_finite _ _
  let K := nativeProfileFourTimeKernel α κ
  let l := nativeProfileDateAssignments 4 (List.finRange 4)
  let I := ∫ x : Fin 4 → ℝ, K x * ∏ i, B i (x i)
  let F (w : List (Fin 4)) (t : Fin 4 → Horizon (H : ℝ)) :=
    K (fun i ↦ (t i : ℝ)) * (List.zipWith (fun i j ↦ B i (t j)) (List.finRange 4) w).prod
  let U (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) := K x * ∏ i, B i (x (σ i))
  have hU (σ : Equiv.Perm (Fin 4)) : Continuous (U σ) :=
    (nativeProfile_four_time_kernel_continuous α κ).mul
      (continuous_finsetProd _ (fun i _ ↦ (hB i).comp (continuous_apply (σ i))))
  have hSupport (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (hx : x ∉ nativeProfileFourClockCube H) :
      U σ x = 0 := by
    have hn : ¬ ∀ i, x i ∈ Set.Icc 0 (H : ℝ) := by
      intro he
      exact hx (Set.mem_pi.mpr (fun i _ ↦ he i))
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    unfold U
    have hz : B (σ.symm i) (x (σ (σ.symm i))) = 0 := by rw [σ.apply_symm_apply]; exact hzero _ _ hi
    have hp : (∏ j : Fin 4, B j (x (σ j))) = 0 :=
      Finset.prod_eq_zero (s := Finset.univ) (f := fun j : Fin 4 ↦ B j (x (σ j)))
        (Finset.mem_univ (σ.symm i)) hz
    rw [hp, mul_zero]
  have hForm (w : List (Fin 4)) (hw : w ∈ l) : ∃ σ : Equiv.Perm (Fin 4),
      ∀ t : Fin 4 → Horizon (H : ℝ), F w t = U σ (fun i ↦ (t i : ℝ)) := by
    obtain ⟨σ, hσ⟩ := nativeProfile_four_date_list_realizes_equiv w hw
    refine ⟨σ, fun t ↦ ?_⟩
    unfold F U
    rw [hσ, four_zip_order]
  have hInt (w : List (Fin 4)) (hw : w ∈ l) : Integrable (F w) τ := by
    obtain ⟨σ, hσ⟩ := hForm w hw
    rw [funext hσ]
    have hV : Continuous (fun t : Fin 4 → Horizon (H : ℝ) ↦ fun i ↦ (t i : ℝ)) :=
      continuous_pi (fun i ↦ continuous_subtype_val.comp (continuous_apply i))
    exact ((hU σ).comp hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEach (w : List (Fin 4)) (hw : w ∈ l) : (∫ t, F w t ∂τ) = I := by
    obtain ⟨σ, hσ⟩ := hForm w hw
    rw [funext hσ, nativeProfile_four_force_clock_integral_real H (U σ) (hU σ).measurable
      (hSupport σ)]
    have he (x : Fin 4 → ℝ) : U σ x =
        (fun z : Fin 4 → ℝ ↦ K z * ∏ i, B i (z i)) (x ∘ σ) := by
      unfold U
      dsimp only [Function.comp_apply]
      exact congrArg (fun z ↦ z * ∏ i, B i (x (σ i)))
        (nativeProfile_four_time_kernel_original_permutation α κ σ x).symm
    simp_rw [he]
    exact nativeProfile_four_real_clock_permutation σ (fun x ↦ K x * ∏ i, B i (x i))
  have hPoint (t : Fin 4 → Horizon (H : ℝ)) :
      K (fun i ↦ (t i : ℝ)) * nativeProfileFourCrossInjection (fun i j ↦ B i (t j))
        (List.finRange 4) (List.finRange 4) =
        sumRows (fun w ↦ F w t) l := by
    rw [nativeProfile_four_cross_eq_assignment_weight]
    exact (List.sum_map_mul_left l (fun w ↦ (List.zipWith (fun i j ↦ B i (t j))
      (List.finRange 4) w).prod)
      (K (fun i ↦ (t i : ℝ)))).symm
  change (∫ t : Fin 4 → Horizon (H : ℝ), K (fun i ↦ (t i : ℝ)) *
    nativeProfileFourCrossInjection (fun i j ↦ B i (t j)) (List.finRange 4) (List.finRange
      4) ∂τ) = 24 * I
  rw [integral_congr_ae (Eventually.of_forall hPoint)]
  rw [(clock_list_integral τ l F hInt).2]
  have heq : sumRows (fun w ↦ ∫ t, F w t ∂τ) l = sumRows (fun _ ↦ I) l := by
    unfold sumRows
    apply congrArg List.sum
    exact List.map_congr_left hEach
  rw [heq]
  simp only [sumRows, List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [show l.length = 24 from nativeProfile_four_dates_assignment_length]
  rfl

end C173.Call47
