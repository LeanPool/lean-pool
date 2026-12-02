/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-convex-geometry and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Volume.CoveringNumbers
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Group.Measure

/-!
# Fractional translative covers

A measure on the set of translation vectors covers a point if the translates containing that
point carry mass at least one. Finite translative covers give atomic covering measures. A volume
lower bound for their total mass follows from Tonelli's theorem.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace ConvexGeom

public section

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- A measure `ν` fractionally covers `A` by translates of `T` if, for each point of `A`,
the set of translation vectors whose translate contains that point has mass at least one. -/
@[expose]
def IsFractionalTranslativeCover (A T : Set G) (ν : Measure G) : Prop :=
  ∀ x ∈ A, 1 ≤ ν ((fun y => x - y) ⁻¹' T)

/-- Assigning one unit of mass to each center of a finite cover gives a fractional cover. -/
theorem IsTranslativeCover.isFractionalTranslativeCover_sum_dirac {A T : Set G}
    {C : Finset G} (hC : IsTranslativeCover A T (C : Set G)) :
    IsFractionalTranslativeCover A T (∑ y ∈ C, Measure.dirac y) := by
  classical
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp (hC hx)
  have hmem : y ∈ (fun c => y + z - c) ⁻¹' T := by simpa using hz
  have hle : Measure.dirac y ≤ ∑ c ∈ C, Measure.dirac c :=
    Finset.single_le_sum (fun _ _ => Measure.zero_le _) hy
  exact (Measure.dirac_apply_of_mem hmem).ge.trans (hle _)

/-- The total mass of a fractional cover times the volume of one translate bounds the
volume of the covered set. -/
theorem IsFractionalTranslativeCover.measure_le_mul {A T : Set G}
    {ν : Measure G} [SFinite ν] [MeasurableSub₂ G] [MeasurableAdd G]
    (h : IsFractionalTranslativeCover A T ν)
    (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant]
    (hA : MeasurableSet A) (hT : MeasurableSet T) :
    μ A ≤ ν univ * μ T := by
  let R : Set (G × G) := (fun p => p.1 - p.2) ⁻¹' T
  have hR : MeasurableSet R := (measurable_fst.sub measurable_snd) hT
  calc
    μ A = ∫⁻ _ : G in A, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ x in A, ν (Prod.mk x ⁻¹' R) ∂μ :=
      lintegral_mono_ae <| (ae_restrict_mem hA).mono h
    _ = (μ.restrict A).prod ν R := (Measure.prod_apply hR).symm
    _ = ∫⁻ y, μ.restrict A ((fun x => (x, y)) ⁻¹' R) ∂ν :=
      Measure.prod_apply_symm hR
    _ ≤ ∫⁻ _ : G, μ T ∂ν := by
      apply lintegral_mono
      intro y
      have hy : (fun x => (x, y)) ⁻¹' R = y +ᵥ T := by
        ext x
        change x - y ∈ T ↔ x ∈ y +ᵥ T
        exact ⟨fun hx => ⟨x - y, hx, by simp [vadd_eq_add]⟩, by
          rintro ⟨z, hz, rfl⟩
          simpa [vadd_eq_add, add_comm] using hz⟩
      change μ.restrict A ((fun x => (x, y)) ⁻¹' R) ≤ μ T
      rw [hy]
      exact ((Measure.restrict_le_self : μ.restrict A ≤ μ) (y +ᵥ T)).trans_eq (measure_vadd μ y T)
    _ = ν univ * μ T := by rw [lintegral_const, mul_comm]

end

end ConvexGeom
