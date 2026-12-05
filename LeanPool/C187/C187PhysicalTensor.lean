/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Finite-coordinate products in the Euclidean configuration measure used by Pass B. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace C187

variable {ι : Type*} [Fintype ι]

/-- The product of scalar orbitals at the labeled Euclidean coordinates. -/
def coordinateProduct (f : ι → ℝ → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, f i (x i)

theorem integral_coordinateProduct (f : ι → ℝ → ℝ) :
    (∫ x, coordinateProduct f x) = ∏ i, ∫ t, f i t := by
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  change (∫ x : EuclideanSpace ℝ ι, ∏ i, f i (e x i)) = _
  exact (he.integral_comp e.measurableEmbedding (fun x : ι → ℝ ↦ ∏ i, f i (x i))).trans
      (integral_fintype_prod_volume_eq_prod f)

theorem memLp_coordinateProduct {f : ι → ℝ → ℝ} (hc : ∀ i, Continuous (f i))
    (hf : ∀ i, MemLp (f i) 2 volume) : MemLp (coordinateProduct f) 2 volume := by
  have hcProd : Continuous (coordinateProduct f) :=
    continuous_finsetProd _ fun i _ ↦ (hc i).comp (PiLp.continuous_apply 2 _ i)
  apply (memLp_two_iff_integrable_sq hcProd.aestronglyMeasurable).2
  have hs (i : ι) : Integrable (fun t ↦ f i t ^ 2) volume := (hf i).integrable_sq
  let e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  have hp' := (he.integrable_comp_emb e.measurableEmbedding).2 (Integrable.fintype_prod hs)
  change Integrable (fun x : EuclideanSpace ℝ ι ↦ (∏ i, f i (e x i)) ^ 2) volume
  simp only [Finset.prod_pow] at hp'
  exact hp'

theorem inner_toLp_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

theorem inner_coordinateProduct {f g : ι → ℝ → ℝ}
    (hF : MemLp (coordinateProduct f) 2 volume) (hG : MemLp (coordinateProduct g) 2 volume)
    (hf : ∀ i, MemLp (f i) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) :
    ⟪hF.toLp (coordinateProduct f), hG.toLp (coordinateProduct g)⟫_ℝ =
      ∏ i, ⟪(hf i).toLp (f i), (hg i).toLp (g i)⟫_ℝ := by
  simp only [inner_toLp_real]
  rw [show (fun x ↦ coordinateProduct f x * coordinateProduct g x) =
      coordinateProduct (fun i t ↦ f i t * g i t) by
    funext x
    exact (Finset.prod_mul_distrib ..).symm]
  exact integral_coordinateProduct _

theorem orthonormal_coordinateProduct {κ : ι → Type*} (f : (i : ι) → κ i → ℝ → ℝ)
    (hc : ∀ i a, Continuous (f i a)) (hf : ∀ i a, MemLp (f i a) 2 volume)
    (ho : ∀ i, Orthonormal ℝ (fun a ↦ (hf i a).toLp (f i a))) :
    Orthonormal ℝ (fun a : (i : ι) → κ i ↦
      (memLp_coordinateProduct (fun i ↦ hc i (a i)) (fun i ↦ hf i (a i))).toLp
        (coordinateProduct (fun i ↦ f i (a i)))) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_coordinateProduct _ _ (fun i ↦ hf i (a i)) (fun i ↦ hf i (b i))]
  have hinner (i : ι) :
      ⟪(hf i (a i)).toLp (f i (a i)), (hf i (b i)).toLp (f i (b i))⟫_ℝ =
      if a i = b i then 1 else 0 := (orthonormal_iff_ite.mp (ho i)) _ _
  simp only [hinner]
  by_cases h : a = b
  · subst b
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

end C187
