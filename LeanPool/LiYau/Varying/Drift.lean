/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Criterion

/-! # Encoding an arbitrary smooth drift as divergence in one more dimension -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (A i))

/-- The vertical drift obtained by subtracting the specified adjoint correction. -/
def vertical (V : ι → VectorForm.Field J E) (i : ι) (x : E) := euclideanCorrection V i x - A i x

include h in
theorem vertical_smooth (V : ι → VectorForm.Field J E) (i : ι) :
    ContDiff ℝ ∞ (vertical (A:=A) V i) := (euclideanCorrection_smooth V i).sub (h i)

/-- The lifted spatial fields and vertical field on the product with the real line. -/
def drift (V : ι → VectorForm.Field J E) (h : ∀ i, ContDiff ℝ ∞ (A i)) :
    ι ⊕ Unit → VectorForm.Field L (E × ℝ) :=
  Sum.elim (fun i => ⟨fun z => ((V i).val z.1,vertical (A:=A) V i z.1 * z.2),
    contMDiff_vectorSpace_iff_contDiff.mpr
      (((contMDiff_vectorSpace_iff_contDiff.mp (V i).property).comp contDiff_fst).prodMk
        (((vertical_smooth h V i).comp contDiff_fst).mul contDiff_snd))⟩)
    (fun _ => ⟨fun _ => (0,1),contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩)

theorem drift_correction (V : ι → VectorForm.Field J E) (z : E × ℝ) (i : ι) :
    euclideanCorrection (drift V h) (.inl i) z = A i z.1 := by
  let f : E → E := fun y => (V i).val y
  let g : E × ℝ → ℝ := fun w => vertical (A:=A) V i w.1 * w.2
  have c : ContDiff ℝ ∞ f := contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have d := c.differentiable (by simp) z.1
  have m := lift_differential (z:=z) d
  have n : DifferentiableAt ℝ g z :=
    (((vertical_smooth h V i).comp contDiff_fst).mul contDiff_snd).differentiable (by simp) _
  let u : E × ℝ := (0,1)
  have j := m.add (n.hasFDerivAt.smul_const u)
  have e : coordinateWord (drift V h) (.leaf (.inl i)) =
      (fun p : E × ℝ => (f p.1,(0:ℝ))) + fun p => g p • u := by
    funext p
    change (f p.1,g p) = (f p.1,0) + g p • ((0:E),(1:ℝ))
    simp
  have q : fderiv ℝ g z u = vertical (A:=A) V i z.1 := by
    have v := ((vertical_smooth h V i).differentiable (by simp) z.1).hasFDerivAt
    have r := (v.comp z hasFDerivAt_fst).mul hasFDerivAt_snd
    change fderiv ℝ (((vertical (A:=A) V i) ∘ Prod.fst) * Prod.snd) z u = _
    rw [r.fderiv]
    simp [u]
  unfold euclideanCorrection
  rw [e,divE_trace j.differentiableAt,j.fderiv]
  change -LinearMap.trace ℝ (E × ℝ) (((fderiv ℝ f z.1).toLinearMap.prodMap
    (0 : ℝ →ₗ[ℝ] ℝ)) + (fderiv ℝ g z).toLinearMap.smulRight u) = _
  rw [map_add,LinearMap.trace_prodMap',map_zero,add_zero,LinearMap.trace_smulRight]
  change -(LinearMap.trace ℝ E (fderiv ℝ f z.1).toLinearMap + fderiv ℝ g z u) = _
  rw [q,← divE_trace d]
  change -(divE f z.1 + (-divE f z.1 - A i z.1)) = _
  ring
end
end LiYau.Varying
