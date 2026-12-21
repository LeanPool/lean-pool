/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianRectangleInputLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitCoupling

/-! # Brownian slice block law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The forward and reversed increment vectors on the original sample have the
rectangle Brownian input law. See `runs/DL-PUBLIC-SLICE-447/spec.md` and
`rectangle_input_law`, `IsTwoSidedBrownianReal.identDistrib_provider`. -/
theorem brownian_slice_block_laws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (k : ℕ+) (ι : Fin (k.val + 1) → ℤ) (hi : Function.Injective ι) (c : ℝ)
    (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P) :
    AEMeasurable (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) μ ∧
    AEMeasurable (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) μ ∧
    μ.map (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P ∧
    μ.map (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P := by
  classical
  -- Restrict the original independent families and retain path measurability.
  let F := fun i ω => forwardIncrementHalfPath c (B (ι i) ω)
  let R := fun i ω => reversedIncrementHalfPath c (B (ι i) ω)
  have hFm (i) : AEMeasurable (F i) μ :=
    (continuous_forwardIncrementHalfPath c).measurable.comp_aemeasurable
      (hB (ι i)).aemeasurable_and_zero_provider.1
  have hRm (i) : AEMeasurable (R i) μ :=
    (continuous_reversedIncrementHalfPath c).measurable.comp_aemeasurable
      (hB (ι i)).aemeasurable_and_zero_provider.1
  have hFi : iIndepFun F μ := (iIndepFun_forwardIncrementHalfPath hind c).precomp hi
  have hRi : iIndepFun R μ := (iIndepFun_reversedIncrementHalfPath hind c).precomp hi
  let restrict : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun w =>
    w.comp ⟨fun t => (t : ℝ), NNReal.continuous_coe⟩
  have hrestrict : Measurable restrict :=
    (ContinuousMap.continuous_precomp
      ⟨fun t : ℝ≥0 => (t : ℝ), NNReal.continuous_coe⟩).measurable
  -- Identify each marginal by two-sided uniqueness, including the row-zero sign.
  have hrow (i : Fin (k.val + 1)) :
      μ.map (F i) = P.map (fun M => rectangleBrownianInput M i) ∧
      μ.map (R i) = P.map (fun M => rectangleBrownianInput M i) := by
    have hf := (hB (ι i)).reanchor_provider c
    have hr := (hB (ι i)).reversed_increments c
    have hp := (hP i.rev).reversed_increments 0
    by_cases hz : i = 0
    · have hf' := (hf.1.identDistrib_provider hp.1.neg_paths).comp hrestrict
      have hr' := (hr.1.identDistrib_provider hp.1.neg_paths).comp hrestrict
      constructor
      · simpa only [F, restrict, forwardIncrementHalfPath, reversedIncrementHalfPath,
        rectangleBrownianInput,
          hz, ite_true, ContinuousMap.neg_comp, Function.comp_def] using hf'.map_eq
      · simpa only [R, restrict, reversedIncrementHalfPath, rectangleBrownianInput,
          hz, ite_true, ContinuousMap.neg_comp, Function.comp_def] using hr'.map_eq
    · have hf' := (hf.1.identDistrib_provider hp.1).comp hrestrict
      have hr' := (hr.1.identDistrib_provider hp.1).comp hrestrict
      constructor
      · simpa only [F, restrict, forwardIncrementHalfPath, reversedIncrementHalfPath,
          rectangleBrownianInput, hz, ite_false, Function.comp_def] using hf'.map_eq
      · simpa only [R, restrict, reversedIncrementHalfPath, rectangleBrownianInput,
          hz, ite_false, Function.comp_def] using hr'.map_eq
  -- Factor each finite independent family into its coordinate laws.
  refine ⟨AEMeasurable.of_eval hFm, AEMeasurable.of_eval hRm, ?_, ?_⟩
  · rw [hFi.map_fun_eq_pi_map hFm]
    simpa only [rectangleBrownianInputLaw] using congrArg Measure.pi (funext fun i => (hrow i).1)
  · rw [hRi.map_fun_eq_pi_map hRm]
    simpa only [rectangleBrownianInputLaw] using congrArg Measure.pi (funext fun i => (hrow i).2)

/-- An extra row outside an increasing finite block gives an injective row map.
See `runs/DL-PUBLIC-SLICE-447/spec.md` and `Fin.cons`. -/
theorem suffix_block_rows_injective (n : ℕ) (j extra : ℤ)
    (hout : ∀ i : Fin n, extra ≠ j + (i.val : ℤ)) :
    Function.Injective (Fin.cons extra (fun i : Fin n => j + (i.val : ℤ))) := by
  intro a
  refine Fin.cases ?_ (fun a => ?_) a
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · intro _; rfl
    · intro hab; exact False.elim (hout b (by simpa using hab))
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · intro hab; exact False.elim (hout a (by simpa using hab.symm))
    · intro hab
      have he : (a.val : ℤ) = b.val := by simpa using hab
      have : a = b := Fin.ext (Int.ofNat_inj.mp he)
      simp only [this]

/-- An extra row outside a decreasing finite block gives an injective row map.
See `runs/DL-PUBLIC-SLICE-447/spec.md` and `Fin.cons`. -/
theorem prefix_block_rows_injective (n : ℕ) (ℓ extra : ℤ)
    (hout : ∀ i : Fin n, extra ≠ ℓ - (i.val : ℤ)) :
    Function.Injective (Fin.cons extra (fun i : Fin n => ℓ - (i.val : ℤ))) := by
  intro a
  refine Fin.cases ?_ (fun a => ?_) a
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · intro _; rfl
    · intro hab; exact False.elim (hout b (by simpa using hab))
  · intro b
    refine Fin.cases ?_ (fun b => ?_) b
    · intro hab; exact False.elim (hout a (by simpa using hab.symm))
    · intro hab
      have he : (a.val : ℤ) = b.val := by simp only [Fin.cons_succ] at hab; omega
      have : a = b := Fin.ext (Int.ofNat_inj.mp he)
      simp only [this]

/-- The actual suffix block and an unused row have both rectangle input laws.
See `runs/DL-PUBLIC-SLICE-447/spec.md`, `brownian_slice_block_laws`,
and `suffix_block_rows_injective`. -/
theorem brownian_suffix_block_laws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (k : ℕ+) (j extra : ℤ) (hout : ∀ i : Fin k.val, extra ≠ j + (i.val : ℤ)) (c : ℝ)
    (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P) :
    let ι := Fin.cons extra (fun i : Fin k.val => j + (i.val : ℤ))
    AEMeasurable (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) μ ∧
    AEMeasurable (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) μ ∧
    μ.map (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P ∧
    μ.map (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P :=
  brownian_slice_block_laws μ B hB hind k _ (suffix_block_rows_injective _ _ _ hout) c P hP hPi

/-- The actual prefix block and an unused row have both rectangle input laws.
See `runs/DL-PUBLIC-SLICE-447/spec.md`, `brownian_slice_block_laws`,
and `prefix_block_rows_injective`. -/
theorem brownian_prefix_block_laws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (k : ℕ+) (j extra : ℤ) (hout : ∀ i : Fin k.val, extra ≠ j - (i.val : ℤ)) (c : ℝ)
    (P : Measure (StationaryOCY.LastPassageModel k.val)) [IsProbabilityMeasure P]
    (hP : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hPi : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel k.val => M.val i) P) :
    let ι := Fin.cons extra (fun i : Fin k.val => j - (i.val : ℤ))
    AEMeasurable (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) μ ∧
    AEMeasurable (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) μ ∧
    μ.map (fun ω i => forwardIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P ∧
    μ.map (fun ω i => reversedIncrementHalfPath c (B (ι i) ω)) =
      rectangleBrownianInputLaw k P :=
  brownian_slice_block_laws μ B hB hind k _ (prefix_block_rows_injective _ _ _ hout) c P hP hPi

end PathLaws.DL

end
