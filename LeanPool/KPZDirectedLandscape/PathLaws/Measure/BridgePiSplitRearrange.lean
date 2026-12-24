/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Bridge pi split rearrange -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- Rearrange the literal product of the scalar split laws for the vector conditioning
step in Corwin–Hammond Lemma 5.10. Lemma 2.8 supplies each scalar decomposition;
this product-law assembly groups the observed residual pair and midpoint vector while
retaining every row label. The measure rearrangements use `Measure.prod_swap`,
`measurePreserving_prodAssoc`, `Measure.pi_map_pi`, and
`measurePreserving_arrowProdEquivProdArrow`. -/
theorem map_pi_split_triples
    {ι A B C : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ι → Measure A) (ν : ι → Measure B) (ξ : ι → Measure C)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ξ i)] :
    (Measure.pi fun i => (μ i).prod ((ν i).prod (ξ i))).map
      (fun f : ι → A × (B × C) => (fun i => ((f i).1, (f i).2.2), fun i => (f i).2.1)) =
    (Measure.pi fun i => (μ i).prod (ξ i)).prod (Measure.pi ν) := by
  let g : A × (B × C) → (A × C) × B := fun x => ((x.1, x.2.2), x.2.1)
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  -- Swap the second and third coordinates, then reassociate each scalar law.
  have hrow (i : ι) : ((μ i).prod ((ν i).prod (ξ i))).map g =
      ((μ i).prod (ξ i)).prod (ν i) := by
    have hswap : ((μ i).prod ((ν i).prod (ξ i))).map
        (Prod.map id Prod.swap) = (μ i).prod ((ξ i).prod (ν i)) := by
      rw [← Measure.map_prod_map (μ i) ((ν i).prod (ξ i)) measurable_id measurable_swap]
      rw [Measure.map_id, Measure.prod_swap]
    have hassoc := (measurePreserving_prodAssoc (μ i) (ξ i) (ν i)).symm
      (MeasurableEquiv.prodAssoc : (A × C) × B ≃ᵐ A × (C × B))
    calc
      ((μ i).prod ((ν i).prod (ξ i))).map g =
          (((μ i).prod ((ν i).prod (ξ i))).map (Prod.map id Prod.swap)).map
            (MeasurableEquiv.prodAssoc : (A × C) × B ≃ᵐ A × (C × B)).symm := by
              rw [Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable)
                (measurable_id.prodMap measurable_swap)]
              rfl
      _ = ((μ i).prod (ξ i)).prod (ν i) := by rw [hswap]; exact hassoc.map_eq
  -- Apply the same row map independently, then separate the two coordinate families.
  calc
    _ = ((Measure.pi fun i => (μ i).prod ((ν i).prod (ξ i))).map
        (fun f i => g (f i))).map
          (MeasurableEquiv.arrowProdEquivProdArrow (A × C) B ι) := by
            rw [Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow _ _ _).measurable
              (show Measurable (fun (f : ι → A × (B × C)) i => g (f i)) from
                Measurable.of_eval fun i => hg.comp (measurable_pi_apply i))]
            rfl
    _ = (Measure.pi fun i => ((μ i).prod (ξ i)).prod (ν i)).map
          (MeasurableEquiv.arrowProdEquivProdArrow (A × C) B ι) := by
            rw [Measure.pi_map_pi (fun _ => hg.aemeasurable)]
            simp_rw [hrow]
    _ = _ := (measurePreserving_arrowProdEquivProdArrow (A × C) B ι
      (fun i => (μ i).prod (ξ i)) ν).map_eq

end PathLaws
