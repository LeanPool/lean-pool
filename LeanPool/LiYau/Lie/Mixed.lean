/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdSmooth

/-! # A mixed derivative identity for multiplication in local coordinates -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal.Bracket
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate the relation between the two partial differentials of
multiplication. Symmetry of the second derivative interchanges the two slots. -/
theorem mixed {F : E × E → E} {e : E} (c : ContDiffAt ℝ ∞ F (e, e))
    (i : ∀ w, fderiv ℝ F (e, e) (w, 0) = w)
    {A : E → E} (d : DifferentiableAt ℝ A e)
    (j : (fun z => fderiv ℝ F (e, z) (A z, 0)) =ᶠ[𝓝 e] (fun z => fderiv ℝ F (z, e) (0, A e)))
    (v : E) :
    fderiv ℝ A e v = fderiv ℝ (fun z => fderiv ℝ F (z,e) (0,A e)) e v -
      fderiv ℝ (fun z => fderiv ℝ F (z,e) (0,v)) e (A e) := by
  have b := (c.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have a := (hasFDerivAt_id (𝕜:=ℝ) e).prodMk (hasFDerivAt_const (𝕜:=ℝ) e e)
  have r := (hasFDerivAt_const (𝕜:=ℝ) e e).prodMk (hasFDerivAt_id (𝕜:=ℝ) e)
  have u := (b.hasFDerivAt.comp e r).clm_apply
    (d.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜:=ℝ) (0:E) e))
  have l := (b.hasFDerivAt.comp (f:=fun z => (z,e)) e a).clm_apply (hasFDerivAt_const (𝕜:=ℝ)
    ((0:E),v) e)
  rw [← j.fderiv_eq]
  erw [u.fderiv,l.fderiv]
  let B := fderiv ℝ (fderiv ℝ F) (e,e)
  change _ = (fderiv ℝ F (e,e) (fderiv ℝ A e v,0) + B (0,v) (A e,0)) -
    (fderiv ℝ F (e,e) 0 + B (A e,0) (0,v))
  unfold B
  rw [map_zero,zero_add,i]
  rw [c.isSymmSndFDerivAt (by simp) (0,v) (A e,0),add_sub_cancel_right]

end
end LiYau.Horizontal.Bracket
