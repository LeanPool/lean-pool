/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSeparation

/-! # Airy fredholm clock concat -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- Relabel the two consecutive clock blocks as one finite clock list. This is
the checked equivalence `fredholmClockConcat` from the Open Math OS
`airy-fredholm-concatenated-clock/Repaired3.lean` draft. -/
def fredholmClockConcat (k l : ℕ) :
    ((Fin k × ℝ) ⊕ (Fin l × ℝ)) ≃ᵐ (Fin (k + l) × ℝ) :=
  (MeasurableEquiv.sumProdDistrib (Fin k) (Fin l) ℝ).symm.trans <|
    MeasurableEquiv.prodCongr
      ⟨finSumFinEquiv, measurable_fun_sum (measurable_of_finite _) (measurable_of_finite _),
        measurable_of_finite _⟩
      (MeasurableEquiv.refl ℝ)

/-- The concatenation equivalence preserves the two-block counting and common height
measure. Counting measure is enumerated over the two finite label blocks,
then the common height measure is transported through the product equivalence.
This preserves the checked statement of
`measurePreserving_fredholmClockConcat` from the Open Math OS
`airy-fredholm-concatenated-clock/Repaired3.lean` draft. -/
theorem measurePreserving_fredholmClockConcat (k l : ℕ) (ν : Measure ℝ)
    [SigmaFinite ν] :
    MeasurePreserving (fredholmClockConcat k l)
      (((Measure.count : Measure (Fin k)).prod ν).map Sum.inl +
       ((Measure.count : Measure (Fin l)).prod ν).map Sum.inr)
      ((Measure.count : Measure (Fin (k + l))).prod ν) := by
  refine ⟨(fredholmClockConcat k l).measurable, ?_⟩
  -- Enumerate counting measure over the two finite summands.
  have hcount :
      (Measure.count.map
          (fun i : Fin k => finSumFinEquiv (Sum.inl i)) :
        Measure (Fin (k + l))) +
      (Measure.count.map
          (fun i : Fin l => finSumFinEquiv (Sum.inr i)) :
        Measure (Fin (k + l))) =
      (Measure.count : Measure (Fin (k + l))) := by
    simp only [Measure.count]
    rw [Measure.map_sum (measurable_of_finite _).aemeasurable,
      Measure.map_sum (measurable_of_finite _).aemeasurable]
    simp only [Measure.map_dirac' (measurable_of_finite _), Measure.sum_fintype]
    rw [← Fintype.sum_sum_type (fun i : Fin k ⊕ Fin l =>
      Measure.dirac (finSumFinEquiv i)), Equiv.sum_comp finSumFinEquiv]
  -- Identify each summand after applying the concatenation equivalence.
  have hinl :
      (fredholmClockConcat k l) ∘ (Sum.inl : Fin k × ℝ →
        (Fin k × ℝ) ⊕ (Fin l × ℝ)) =
        Prod.map (fun i : Fin k => finSumFinEquiv (Sum.inl i)) id := by
    funext x
    rcases x with ⟨i, x⟩
    rfl
  have hinr :
      (fredholmClockConcat k l) ∘ (Sum.inr : Fin l × ℝ →
        (Fin k × ℝ) ⊕ (Fin l × ℝ)) =
        Prod.map (fun i : Fin l => finSumFinEquiv (Sum.inr i)) id := by
    funext x
    rcases x with ⟨i, x⟩
    rfl
  -- Transport each product and combine the two enumerated counting measures.
  rw [Measure.map_add _ _ (fredholmClockConcat k l).measurable,
    Measure.map_map (fredholmClockConcat k l).measurable measurable_inl,
    Measure.map_map (fredholmClockConcat k l).measurable measurable_inr,
    hinl, hinr,
    ← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id,
    ← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_id,
    Measure.map_id, ← Measure.add_prod, hcount]

/-- For the same-baseline application of `AiryFredholmTimeSeparation`, this
auxiliary change of variables transports determinant integrability and each
Fredholm coefficient. It supports the ergodicity input cited in DOV
`P:uniq-sheet`, using `measurePreserving_fredholmClockConcat`. -/
theorem integral_fredholmClockConcat_coefficient {k l m : ℕ}
    (ν : Measure ℝ) [SigmaFinite ν]
    (K : (Fin (k + l) × ℝ) → (Fin (k + l) × ℝ) → ℝ) :
    (Integrable (fun x : Fin m → (Fin k × ℝ) ⊕ (Fin l × ℝ) =>
      (Matrix.of fun i j => K ((fredholmClockConcat k l) (x i))
        ((fredholmClockConcat k l) (x j))).det)
      (Measure.pi fun _ =>
        (((Measure.count : Measure (Fin k)).prod ν).map Sum.inl +
         ((Measure.count : Measure (Fin l)).prod ν).map Sum.inr)) ↔
    Integrable (fun y : Fin m → Fin (k + l) × ℝ =>
      (Matrix.of fun i j => K (y i) (y j)).det)
      (Measure.pi fun _ => ((Measure.count : Measure (Fin (k + l))).prod ν))) ∧
    (Integrable (fun y : Fin m → Fin (k + l) × ℝ =>
      (Matrix.of fun i j => K (y i) (y j)).det)
      (Measure.pi fun _ => ((Measure.count : Measure (Fin (k + l))).prod ν)) →
    (∫ x : Fin m → (Fin k × ℝ) ⊕ (Fin l × ℝ),
      (Matrix.of fun i j => K ((fredholmClockConcat k l) (x i))
        ((fredholmClockConcat k l) (x j))).det
        ∂(Measure.pi fun _ =>
          (((Measure.count : Measure (Fin k)).prod ν).map Sum.inl +
           ((Measure.count : Measure (Fin l)).prod ν).map Sum.inr))) =
    (∫ y : Fin m → Fin (k + l) × ℝ,
      (Matrix.of fun i j => K (y i) (y j)).det
        ∂(Measure.pi fun _ =>
          ((Measure.count : Measure (Fin (k + l))).prod ν)))) := by
  let e : (Fin m → (Fin k × ℝ) ⊕ (Fin l × ℝ)) ≃ᵐ
      (Fin m → Fin (k + l) × ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ => fredholmClockConcat k l)
  -- Transport the finite tuple product measure coordinate by coordinate.
  have hp : MeasurePreserving e
      (Measure.pi fun _ : Fin m =>
        (((Measure.count : Measure (Fin k)).prod ν).map Sum.inl +
         ((Measure.count : Measure (Fin l)).prod ν).map Sum.inr))
      (Measure.pi fun _ : Fin m =>
        ((Measure.count : Measure (Fin (k + l))).prod ν)) := by
    convert (MeasureTheory.measurePreserving_pi
        (fun _ : Fin m =>
          (((Measure.count : Measure (Fin k)).prod ν).map Sum.inl +
           ((Measure.count : Measure (Fin l)).prod ν).map Sum.inr))
        (fun _ : Fin m =>
          ((Measure.count : Measure (Fin (k + l))).prod ν))
        (fun _ => measurePreserving_fredholmClockConcat k l ν)) using 1
    · rfl
  constructor
  · exact hp.integrable_comp_emb e.measurableEmbedding
      (g := fun y : Fin m → Fin (k + l) × ℝ =>
        (Matrix.of fun i j => K (y i) (y j)).det)
  · intro _
    -- Apply integral change of variables to the coordinatewise product transport.
    rw [← hp.integral_comp e.measurableEmbedding
    (fun y : Fin m → Fin (k + l) × ℝ =>
      (Matrix.of fun i j => K (y i) (y j)).det)]
    rfl

end PathLaws
