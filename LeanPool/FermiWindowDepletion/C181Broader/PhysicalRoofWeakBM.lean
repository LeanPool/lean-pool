/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical Roof Weak BM -/

public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace C181Broader

private def roofProductSplit (d : ℕ) : (Fin (d + 1) → ℝ) ≃ᵐ ((Fin d → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).trans MeasurableEquiv.prodComm

/-- The Euclidean coordinates for a roof put the zeroth coordinate last. -/
def roofEuclideanCoordinates (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ((Fin d → ℝ) × ℝ) :=
  (show EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] ((Fin d → ℝ) × ℝ) from
    { toEquiv :=
        ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans (roofProductSplit d)).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- The Euclidean and product-space roof coordinates have the same volume. -/
theorem roofEuclideanCoordinates_measurePreserving (d : ℕ) :
    MeasurePreserving (roofEuclideanCoordinates d) := by
  have splitPreserves : MeasurePreserving (roofProductSplit d) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0)
  exact splitPreserves.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1)))

/-- Transport the Tau Ceti Brunn–Minkowski inequality to the actual product-space roof. -/
theorem physical_roof_weak_BM {d : ℕ} (K : Fin 3 → Set ((Fin d → ℝ) × ℝ))
    (kc : ∀ i, IsCompact (K i)) (kne : ∀ i, (K i).Nonempty)
    (kadd : K 0 + K 1 ⊆ K 2) (J : Fin 3 → ℝ) (hJ : ∀ i, 0 < J i)
    (mass : ∀ i, (volume (K i)).toReal = J i / 2) :
    (J 0)^((d : ℝ) + 1)⁻¹ + (J 1)^((d : ℝ) + 1)⁻¹ ≤ (J 2)^((d : ℝ) + 1)⁻¹ := by
  classical
  let e := (roofEuclideanCoordinates d).toHomeomorph.toMeasurableEquiv
  have mp : MeasurePreserving e := roofEuclideanCoordinates_measurePreserving d
  let T (i : Fin 3) := e ⁻¹' K i
  have non i : (T i).Nonempty := (kne i).preimage e.surjective
  have meas : MeasurableSet (T 1) := e.measurable (kc 1).measurableSet
  have add (p q : EuclideanSpace ℝ (Fin (d + 1))) : e (p + q) = e p + e q :=
    map_add (roofEuclideanCoordinates d) p q
  have changeSet : T 0 + T 1 = e ⁻¹' (K 0 + K 1) := by
    ext z
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨e p, hp, e q, hq, (add _ _).symm⟩
    · intro hz
      obtain ⟨p, hp, q, hq, eq⟩ := hz
      refine ⟨e.symm p, by simpa only [T, mem_preimage, e.apply_symm_apply] using hp,
        e.symm q, by simpa only [T, mem_preimage, e.apply_symm_apply] using hq, ?_⟩
      apply e.injective
      rw [add, e.apply_symm_apply, e.apply_symm_apply]
      exact eq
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
    rw [changeSet]
    exact preimage_mono kadd
  have actual : (volume (K 0))^r + (volume (K 1))^r ≤ (volume (K 2))^r := by
    have h := weak.trans (ENNReal.rpow_le_rpow (measure_mono sub) r0)
    simpa only [T, mp.measure_preimage_emb e.measurableEmbedding] using h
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
