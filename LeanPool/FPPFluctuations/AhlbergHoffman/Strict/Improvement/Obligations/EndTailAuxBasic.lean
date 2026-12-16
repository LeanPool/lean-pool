/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `endTail`: enlarging the region of a local function

Source: Part V, Section 9.2. The sums `K_{h₀}` read the strips `|ξ₁ - i| ≤ L`, `|i - h₀| ≤ R`, all
contained in the
strip `|ξ₁ - h₀| ≤ R + L`. A measurable function of the world that is almost surely invariant under
the merge along a
region `J` is almost surely invariant under the merge along every larger region `I ⊇ J`
(`local_mono`). The proof uses
that `(x, y) ↦ mergeWorld I x y` carries the product of two world laws to the world law
(`mergeWorld_measurePreserving`), applied on a product of three copies of the world.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.EndTailAux

/-- The world law is a probability measure. -/
theorem isProbabilityMeasure_worldLaw (P : Measure Config) [IsProbabilityMeasure P] (U :
  PrivateField)
    (Λ : Type) : IsProbabilityMeasure (worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  unfold worldLaw
  infer_instance

/-- Merging along `J ⊆ I` the merge along `I` of `x, y` with a third world `w` is the merge of `x`
and `w` along `J`.
-/
theorem mergeWorld_mergeWorld_of_subset {U : PrivateField} {Λ : Type} {I J : Set Plane} (hJI : J ⊆
  I)
    (x y w : World U Λ) : mergeWorld J (mergeWorld I x y) w = mergeWorld J x w := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun j => ?_) (funext fun e
    => ?_))
  · by_cases hm : edgeMidpoint e ∈ J
    · simp [mergeWorld, hm, hJI hm]
    · simp [mergeWorld, hm]
  · by_cases hm : U.location j ∈ J
    · simp [mergeWorld, hm, hJI hm]
    · simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ J
    · simp [mergeWorld, hm, hJI hm]
    · simp [mergeWorld, hm]

/-- A measurable function of the world that is almost surely invariant under the merge along `J` is
almost surely
invariant under the merge along every region `I ⊇ J`. -/
theorem local_mono (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
[IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} {I J : Set Plane} (hJI : J ⊆ I)
    {Z : World U Λ → ℝ} (hZ : letI := worldMeasurableSpace U Λ; Measurable Z)
    (hloc : letI := worldMeasurableSpace U Λ;
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), Z (mergeWorld J x y) = Z x) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), Z (mergeWorld I x y) = Z x := by
  let _ := worldMeasurableSpace U Λ
  have := isProbabilityMeasure_worldLaw P U Λ
  have hmpI := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I
  have hmpJ := mergeWorld_measurePreserving P F hPF U (Λ := Λ) J
  have hA1 : ∀ᵐ z ∂((worldLaw P U Λ).prod (worldLaw P U Λ)),
      Z (mergeWorld J z.1 z.2) = Z z.1 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact hloc
    · exact measurableSet_eq_fun (hZ.comp hmpJ.measurable) (hZ.comp measurable_fst)
  have hq : MeasurePreserving
      (fun t : (World U Λ × World U Λ) × World U Λ => (t.1.1, t.2))
      (((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    (measurePreserving_fst (μ := worldLaw P U Λ) (ν := worldLaw P U Λ)).prod
      (MeasurePreserving.id (worldLaw P U Λ))
  have hr : MeasurePreserving
      (fun t : (World U Λ × World U Λ) × World U Λ => (mergeWorld I t.1.1 t.1.2, t.2))
      (((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    hmpI.prod (MeasurePreserving.id (worldLaw P U Λ))
  have h2 := hq.quasiMeasurePreserving.ae hA1
  have h3 := hr.quasiMeasurePreserving.ae hA1
  have h4 : ∀ᵐ t ∂(((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ)),
      Z (mergeWorld I t.1.1 t.1.2) = Z t.1.1 := by
    filter_upwards [h2, h3] with t ht2 ht3
    have hm := mergeWorld_mergeWorld_of_subset hJI t.1.1 t.1.2 t.2
    calc Z (mergeWorld I t.1.1 t.1.2) = Z (mergeWorld J (mergeWorld I t.1.1 t.1.2) t.2) := ht3.symm
      _ = Z (mergeWorld J t.1.1 t.2) := by rw [hm]
      _ = Z t.1.1 := ht2
  have h5 := Measure.ae_ae_of_ae_prod h4
  have h6 : ∀ᵐ s ∂((worldLaw P U Λ).prod (worldLaw P U Λ)),
      Z (mergeWorld I s.1 s.2) = Z s.1 := h5.mono fun s hs => Filter.eventually_const.1 hs
  exact (Measure.ae_prod_iff_ae_ae (p := fun z : World U Λ × World U Λ => Z (mergeWorld I z.1 z.2) =
  Z z.1)
    (measurableSet_eq_fun (hZ.comp hmpI.measurable) (hZ.comp measurable_fst))).1 h6

end AhlbergHoffman.Strict.Improvement.EndTailAux
