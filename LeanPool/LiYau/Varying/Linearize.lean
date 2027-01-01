/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Secant

/-! # The step-two scaled projection and its derivative -/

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
variable {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ}

open Bochner
variable [Fintype ι]
local notation "H" => (ι → ℝ)
local notation "D" => (ι → ℝ) × E
local notation "K" => 𝓘(ℝ,(ι → ℝ) × E)

/-- The linear map combining horizontal field values with prescribed coefficients. -/
def synthesis (V : ι → VectorForm.Field J E) (x : E) : (ι → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight ((V i).val x : E)

theorem synthesis_apply (V : ι → VectorForm.Field J E) (x : E) (w : ι → ℝ) :
    synthesis V x w = ∑ i, w i • ((V i).val x : E) := by
  rw [synthesis, sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

open scoped Classical in
theorem synthesis_basis (V : ι → VectorForm.Field J E) (x : E) (i : ι) :
    synthesis V x (Pi.single i 1) = ((V i).val x : E) := by
  classical
  simp [synthesis_apply, Pi.single_apply, ite_smul]
  rfl

theorem synthesis_smooth (V : ι → VectorForm.Field J E) :
    ContDiff ℝ ∞ (fun z : E × (ι → ℝ) => synthesis V z.1 z.2) := by
  simp only [synthesis_apply]
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_snd).smul
    ((contMDiff_vectorSpace_iff_contDiff.mp (V i).property).comp contDiff_fst)

/-- The horizontal synthesis map with an auxiliary direction scaled by the parameter. -/
def offset (V : ι → VectorForm.Field J E) (p : E × ℝ) : ((ι → ℝ) × E) →L[ℝ] E :=
  (synthesis V p.1).coprod (p.2 • ContinuousLinearMap.id ℝ E)

theorem offset_apply (V : ι → VectorForm.Field J E) (p : E × ℝ) (z : D) :
    offset V p z = synthesis V p.1 z.1 + p.2 • z.2 := rfl

theorem offset_smooth (V : ι → VectorForm.Field J E) :
    ContDiff ℝ ∞ (fun z : (E × ℝ) × (D) => offset V z.1 z.2) :=
  ((synthesis_smooth V).comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_fst.comp contDiff_snd))).add
      ((contDiff_snd.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))

/-- The affine map centered at the base point with the parameter-scaled offset. -/
def plane (V : ι → VectorForm.Field J E) (p : E × ℝ) (z : D) := p.1 + p.2 • offset V p z

theorem plane_smooth (V : ι → VectorForm.Field J E) : ContDiff ℝ ∞ (plane V).uncurry :=
  (contDiff_fst.comp contDiff_fst).add ((contDiff_snd.comp contDiff_fst).smul (offset_smooth V))

theorem plane_derivative (V : ι → VectorForm.Field J E) (p : E × ℝ) (z : D) :
    HasFDerivAt (plane V p) (p.2 • offset V p) z :=
  ((offset V p).hasFDerivAt.const_smul p.2).const_add _
end
end LiYau.Varying
