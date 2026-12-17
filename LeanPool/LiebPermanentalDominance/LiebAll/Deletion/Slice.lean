/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Mixture
public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Slice

/-!
# Reduction to a Gaussian plane

A zero direction is allowed. It corresponds to perfect correlation,
where one coordinate does not occur in the two linear forms.
-/

public section

namespace Lieb.Deletion

open MeasureTheory Matrix Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem integral_preserved {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β} (hm : MeasurePreserving g μ ν)
    {f : β → ℝ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν) = ∫ x, f (g x) ∂μ := by
  have h : AEStronglyMeasurable f (μ.map g) := by rw [hm.map_eq]; exact hf.aestronglyMeasurable
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable h]

omit [DecidableEq ι] in
theorem slice {w : ι → ℂ} (hw : w ⬝ᵥ star w = 1 ∨ w = 0)
    {F : (ι → ℂ) → ℝ} (hi : Integrable F (stdComplexGaussian ι)) :
    let G := fun z => ∫ ξ : Unit → ℂ, F (perp w z + ξ () • star w) ∂stdComplexGaussian Unit
    Integrable G (stdComplexGaussian ι) ∧
      (∫ z, F z ∂stdComplexGaussian ι) = ∫ z, G z ∂stdComplexGaussian ι := by
  classical
  rcases hw with hw | rfl
  · have hm : MeasurePreserving (replace w).mulVec (stdComplexGaussian (ι ⊕ Unit))
        (stdComplexGaussian ι) := ⟨measurable_mul _, gaussian_map (replace_gram hw)⟩
    have hix := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
    have he := integrable_and_integral_stdComplexGaussian_sum hix
    rw [integral_preserved hm hi]
    simpa only [Function.comp_apply, replace_apply] using he
  · simpa [perp] using hi

/-- Replaces the two distinguished components of z with the specified independent plane
coordinates. -/
@[expose] noncomputable def plane (u v z : ι → ℂ) (w : Plane) :=
  perp v (perp u z) + w.1 • star u + w.2 • star v

omit [DecidableEq ι] in
theorem plane_eq {u v : ι → ℂ} (h : v ⬝ᵥ star u = 0) (z : ι → ℂ) (w : Plane) :
    perp v (perp u z + w.1 • star u) + w.2 • star v = plane u v z w := by
  unfold plane
  unfold perp
  rw [dotProduct_add, dotProduct_smul, h, smul_zero, add_zero]
  abel

omit [DecidableEq ι] in
theorem integral_plane_nonneg {u v : ι → ℂ}
    (hu : u ⬝ᵥ star u = 1 ∨ u = 0) (hv : v ⬝ᵥ star v = 1 ∨ v = 0)
    (h : v ⬝ᵥ star u = 0) {F : (ι → ℂ) → ℝ} (hi : Integrable F (stdComplexGaussian ι))
    (hplane : ∀ z, Integrable (fun w => F (plane u v z w)) noise ∧
      0 ≤ ∫ w, F (plane u v z w) ∂noise) :
    0 ≤ ∫ z, F z ∂stdComplexGaussian ι := by
  obtain ⟨hi', he⟩ := slice hv hi
  rw [he, (slice hu hi').2]
  apply integral_nonneg
  intro z
  let f := fun w => F (plane u v z w)
  have hev : MeasurePreserving (Function.eval ()) (stdComplexGaussian Unit)
      stdComplexGaussianOne := measurePreserving_eval _ _
  have hm : MeasurePreserving (Prod.map (Function.eval ()) (Function.eval ()))
      ((stdComplexGaussian Unit).prod (stdComplexGaussian Unit)) noise := hev.prod hev
  have hf : Integrable f noise := (hplane z).1
  have hfm := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hpos : 0 ≤ ∫ w, f w ∂noise := (hplane z).2
  rw [integral_preserved hm hf] at hpos
  have hrew := integral_prod _ hfm
  simp only [Function.comp_apply, Prod.map_apply] at hrew hpos
  rw [hrew] at hpos
  simpa only [f, ← plane_eq h] using! hpos

end Lieb.Deletion
