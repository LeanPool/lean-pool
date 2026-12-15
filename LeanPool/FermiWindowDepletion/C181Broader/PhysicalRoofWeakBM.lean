/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity

/-! # Physical Roof Weak BM -/

public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace C181Broader

private def roofCoordinateSplit (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ((Fin d → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).trans MeasurableEquiv.prodComm

private def roofMeasurableCoordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ((Fin d → ℝ) × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans (roofCoordinateSplit d)

/-- The Euclidean coordinates of the physical roof, with the vertical coordinate last. -/
def roofEuclideanCoordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] ((Fin d → ℝ) × ℝ) where
  toEquiv := (roofMeasurableCoordinates d).toEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate split preserves volume on preimages. -/
theorem roofEuclideanCoordinates_volume_preimage {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) :
    volume (roofEuclideanCoordinates d ⁻¹' K) = volume K := by
  have splitPreserves : MeasurePreserving (roofCoordinateSplit d) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0)
  have preserves : MeasurePreserving (roofMeasurableCoordinates d) :=
    splitPreserves.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1)))
  exact preserves.measure_preimage_emb (roofMeasurableCoordinates d).measurableEmbedding K

/-- Taking Euclidean preimages commutes with the pointwise sum of two physical roofs. -/
theorem roofEuclideanCoordinates_preimage_add {d : ℕ} (K L : Set ((Fin d → ℝ) × ℝ)) :
    roofEuclideanCoordinates d ⁻¹' K + roofEuclideanCoordinates d ⁻¹' L =
      roofEuclideanCoordinates d ⁻¹' (K + L) := by
  let e := roofEuclideanCoordinates d
  change e ⁻¹' K + e ⁻¹' L = e ⁻¹' (K + L)
  ext z
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨e p, hp, e q, hq, (map_add e p q).symm⟩
  · intro hz
    obtain ⟨p, hp, q, hq, eq⟩ := hz
    refine ⟨e.symm p, by simpa only [mem_preimage, e.apply_symm_apply] using hp,
      e.symm q, by simpa only [mem_preimage, e.apply_symm_apply] using hq, ?_⟩
    apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact eq

/-- Transport the Tau Ceti Brunn–Minkowski inequality to the actual product-space roof. -/
theorem physical_roof_weak_BM {d : ℕ} (K : Fin 3 → Set ((Fin d → ℝ) × ℝ))
    (kc : ∀ i, IsCompact (K i)) (kne : ∀ i, (K i).Nonempty)
    (kadd : K 0 + K 1 ⊆ K 2) (J : Fin 3 → ℝ) (hJ : ∀ i, 0 < J i)
    (mass : ∀ i, (volume (K i)).toReal = J i / 2) :
    (J 0)^((d : ℝ) + 1)⁻¹ + (J 1)^((d : ℝ) + 1)⁻¹ ≤ (J 2)^((d : ℝ) + 1)⁻¹ := by
  classical
  let e := roofEuclideanCoordinates d
  let T (i : Fin 3) := e ⁻¹' K i
  have non i : (T i).Nonempty := (kne i).preimage e.surjective
  have meas : MeasurableSet (T 1) :=
    e.toContinuousLinearEquiv.continuous.measurable (kc 1).measurableSet
  let r := ((d : ℝ) + 1)⁻¹
  have r0 : 0 ≤ r := by dsimp only [r]; positivity
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have posDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := by
    rw [dim]
    exact Nat.succ_ne_zero d
  have weak : (volume (T 0)) ^ r + (volume (T 1)) ^ r ≤ volume (T 0 + T 1) ^ r := by
    simpa only [r, dim, Nat.cast_add, Nat.cast_one] using
      TauCeti.volume_rpow_add_volume_rpow_le posDim (non 0) (non 1) meas.nullMeasurableSet
  have sub : T 0 + T 1 ⊆ T 2 := by
    change (roofEuclideanCoordinates d ⁻¹' K 0) + (roofEuclideanCoordinates d ⁻¹' K 1) ⊆ T 2
    rw [roofEuclideanCoordinates_preimage_add]
    exact preimage_mono kadd
  have actual : (volume (K 0))^r + (volume (K 1))^r ≤ (volume (K 2))^r := by
    have h := weak.trans (ENNReal.rpow_le_rpow (measure_mono sub) r0)
    simpa only [T, e, roofEuclideanCoordinates_volume_preimage] using h
  have realform := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg r0 (kc 2).measure_ne_top)
    actual
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg r0 (kc 0).measure_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg r0 (kc 1).measure_ne_top)] at realform
  simp only [← ENNReal.toReal_rpow, mass] at realform
  have div (i : Fin 3) : (J i / 2)^r = (J i)^r / (2 : ℝ)^r :=
    Real.div_rpow (hJ i).le (by norm_num) r
  rw [div 0, div 1, div 2, ← add_div] at realform
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _)).mp
    realform

end C181Broader
