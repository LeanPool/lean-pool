/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Invol.FirstSuccess
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
The exchange at the first successful test preserves its index and the law (pl:4998, pl:5146).
The law is computed by partitioning each preimage into the measurable levels of the index.
-/

public section

namespace FPPCurvature

open MeasureTheory Filter Set Function

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {J : ℕ} {G : ℕ → Set Ω} {σ : ℕ → Ω → Ω}

private theorem ae_firstSuccess_level (j : ℕ) (hj : j < J)
    (hself : ∀ᵐ x ∂μ, (σ j x ∈ G j ↔ x ∈ G j))
    (hearlier : ∀ i < j, ∀ᵐ x ∂μ, (σ j x ∈ G i ↔ x ∈ G i)) :
    ∀ᵐ x ∂μ, (firstSuccess J G (σ j x) = j ↔ firstSuccess J G x = j) := by
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin j, (σ j x ∈ G (i : ℕ) ↔ x ∈ G (i : ℕ)) :=
    ae_all_iff.mpr fun i => hearlier i i.isLt
  filter_upwards [hself, hall] with x hx hprior
  rw [firstSuccess_eq_iff hj, firstSuccess_eq_iff hj]
  refine and_congr hx ?_
  exact ⟨fun h i hi hxi => h i hi ((hprior ⟨i, hi⟩).2 hxi),
    fun h i hi hxi => h i hi ((hprior ⟨i, hi⟩).1 hxi)⟩

/-- The first-success index is unchanged by the exchange (pl:5146, "Lemma x:decision"). -/
theorem ae_firstSuccess_firstSuccessMap
    (_hσ : ∀ j < J, MeasurePreserving (σ j) μ μ)
    (_hG : ∀ j < J, MeasurableSet (G j))
    (hself : ∀ j < J, ∀ᵐ x ∂μ, (σ j x ∈ G j ↔ x ∈ G j))
    (hearlier : ∀ i j, i < j → j < J → ∀ᵐ x ∂μ, (σ j x ∈ G i ↔ x ∈ G i)) :
    ∀ᵐ x ∂μ, firstSuccess J G (firstSuccessMap J G σ x) = firstSuccess J G x := by
  have hall : ∀ᵐ x ∂μ, ∀ j : Fin J,
      (firstSuccess J G (σ j x) = j ↔ firstSuccess J G x = j) :=
    ae_all_iff.mpr fun j =>
      ae_firstSuccess_level j j.isLt (hself j j.isLt) (fun i hi => hearlier i j hi j.isLt)
  filter_upwards [hall] with x hx
  by_cases hj : firstSuccess J G x < J
  · rw [firstSuccessMap, ite_eq_left hj]
    exact (hx ⟨firstSuccess J G x, hj⟩).2 rfl
  · rw [firstSuccessMap, ite_eq_right hj]

/-- The first-success exchange is an involution up to null sets. -/
theorem ae_firstSuccessMap_firstSuccessMap
    (hσ : ∀ j < J, MeasurePreserving (σ j) μ μ)
    (hinv : ∀ j < J, ∀ᵐ x ∂μ, σ j (σ j x) = x)
    (hG : ∀ j < J, MeasurableSet (G j))
    (hself : ∀ j < J, ∀ᵐ x ∂μ, (σ j x ∈ G j ↔ x ∈ G j))
    (hearlier : ∀ i j, i < j → j < J → ∀ᵐ x ∂μ, (σ j x ∈ G i ↔ x ∈ G i)) :
    ∀ᵐ x ∂μ, firstSuccessMap J G σ (firstSuccessMap J G σ x) = x := by
  have hall : ∀ᵐ x ∂μ, ∀ j : Fin J, σ j (σ j x) = x :=
    ae_all_iff.mpr fun j => hinv j j.isLt
  filter_upwards [ae_firstSuccess_firstSuccessMap hσ hG hself hearlier, hall] with x hx hix
  let y := firstSuccessMap J G σ x
  change (if firstSuccess J G y < J then σ (firstSuccess J G y) y else y) = x
  change firstSuccess J G y = firstSuccess J G x at hx
  rw [hx]
  by_cases hj : firstSuccess J G x < J
  · rw [ite_eq_left hj]
    simpa only [y, firstSuccessMap, ite_eq_left hj] using hix ⟨firstSuccess J G x, hj⟩
  · rw [ite_eq_right hj]
    simp only [y, firstSuccessMap, ite_eq_right hj]

/-- The first-success exchange preserves the law (pl:4998). Generalizes the landed
`FPPFluctuations.Explore.measurePreserving_array_adaptive_swap`. -/
theorem measurePreserving_firstSuccessMap
    (hσ : ∀ j < J, MeasurePreserving (σ j) μ μ)
    (hG : ∀ j < J, MeasurableSet (G j))
    (hself : ∀ j < J, ∀ᵐ x ∂μ, (σ j x ∈ G j ↔ x ∈ G j))
    (hearlier : ∀ i j, i < j → j < J → ∀ᵐ x ∂μ, (σ j x ∈ G i ↔ x ∈ G i)) :
    MeasurePreserving (firstSuccessMap J G σ) μ μ := by
  let E (j : ℕ) := {x | firstSuccess J G x = j}
  let T (j : ℕ) (x : Ω) := if j < J then σ j x else x
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_firstSuccess_eq hG j
  have hT (j : ℕ) : MeasurePreserving (T j) μ μ := by
    by_cases hj : j < J
    · simpa only [T, ite_eq_left hj] using hσ j hj
    · have htid : T j = id := funext fun _ => ite_eq_right hj
      rw [htid]
      exact MeasurePreserving.id μ
  have hlevel (j : ℕ) : ∀ᵐ x ∂μ, (T j x ∈ E j ↔ x ∈ E j) := by
    by_cases hj : j < J
    · simpa only [T, ite_eq_left hj, E, mem_ofPred_eq] using
        ae_firstSuccess_level j hj (hself j hj) (fun i hi => hearlier i j hi hj)
    · simp only [T, ite_eq_right hj, iff_self, eventually_true]
  have hpre (s : Set Ω) : firstSuccessMap J G σ ⁻¹' s = ⋃ j, E j ∩ T j ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, E, mem_ofPred_eq]
    refine ⟨fun hx => ⟨firstSuccess J G x, rfl, hx⟩, ?_⟩
    rintro ⟨j, hj, hx⟩
    change T (firstSuccess J G x) x ∈ s
    rwa [hj]
  have hmeas : Measurable (firstSuccessMap J G σ) := by
    intro s hs
    rw [hpre]
    exact MeasurableSet.iUnion fun j => (hE j).inter ((hT j).measurable hs)
  refine ⟨hmeas, ?_⟩
  ext s hs
  have hcover : s = ⋃ j, E j ∩ s := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, E, mem_ofPred_eq]
    exact ⟨fun hx => ⟨firstSuccess J G x, rfl, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  have hdisjoint (pieces : ℕ → Set Ω) :
      Pairwise (Disjoint on fun j => E j ∩ pieces j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => hij (hx.1.symm.trans hy.1)
  have hpiece (j : ℕ) : μ (E j ∩ T j ⁻¹' s) = μ (E j ∩ s) := by
    calc
      μ (E j ∩ T j ⁻¹' s) = μ (T j ⁻¹' (E j ∩ s)) := by
        apply measure_congr
        filter_upwards [hlevel j] with x hx
        exact and_congr_left' hx.symm
      _ = μ (E j ∩ s) := (hT j).measure_preimage ((hE j).inter hs).nullMeasurableSet
  calc
    (Measure.map (firstSuccessMap J G σ) μ) s = μ (firstSuccessMap J G σ ⁻¹' s) :=
      Measure.map_apply hmeas hs
    _ = ∑' j, μ (E j ∩ T j ⁻¹' s) := by
      rw [hpre, measure_iUnion (hdisjoint _) (fun j => (hE j).inter ((hT j).measurable hs))]
    _ = ∑' j, μ (E j ∩ s) := tsum_congr hpiece
    _ = μ s := (measure_iUnion (hdisjoint _) (fun j => (hE j).inter hs)).symm.trans
      (congrArg μ hcover.symm)

end FPPCurvature
