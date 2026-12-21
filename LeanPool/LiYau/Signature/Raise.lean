/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Factor

/-! # An extra power of the radius from horizontal cancellation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

variable (h : ScaledMap U fields φ 1) (e : φ 0 = 0)
local notation "P" => F × ℝ

variable {G H : F × ℝ → E → F} {m : ℕ}

/-- The derivative in the spatial input along a horizontal field at fixed parameter. -/
def horizontal (U : ι → VectorForm.Field 𝓘(ℝ, E) E) (i : ι) (G : (P) → E → F)
    (p : P) (x : E) := fderiv ℝ (G p) x ((U i).val x)

omit [Fintype ι] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem smooth_horizontal (U : ι → VectorForm.Field 𝓘(ℝ, E) E) (i : ι)
    (c : ContDiff ℝ ∞ G.uncurry) : ContDiff ℝ ∞ (horizontal U i G).uncurry :=
  (Varying.partial_joint c).clm_apply
    ((contMDiff_vectorSpace_iff_contDiff.mp (U i).property).comp contDiff_snd)

omit [Fintype ι] in
theorem raise_order (b : ∀ x, BracketRank U x) (g : Factor m G)
    (z : ∀ p, G p 0 = 0) (d : ∀ i, Factor (m + 1) (horizontal U i G)) : Factor (m+1) G := by
  obtain ⟨H,c,e⟩ := g
  have v (p : P) : H p 0 = 0 := by
    refine cancel_radius (m:=m) (G:=fun q (_ : E) => H q 0) (H:=fun _ _ => 0)
      (c.comp (contDiff_fst.prodMk contDiff_const)) contDiff_const ?_ p 0
    intro q _
    rw [← e,z,smul_zero]
  have u (y : F) (x : E) : H (y,0) x = 0 := by
    rw [← v (y,0)]
    apply horizontal_const b (Varying.freeze (f:=H) (y,0) c) _ x
    intro i w
    obtain ⟨R,j,l⟩ := d i
    have a (p : P) (x : E) : p.2^m • horizontal U i H p x = p.2^m • (p.2 • R p x) := by
      rw [smul_smul,← pow_succ,← l]
      have r : G p = p.2^m • H p := funext (e p)
      unfold horizontal
      rw [r,(((Varying.freeze (f:=H) p c).differentiable
        (by simp) x).hasFDerivAt.const_smul _).fderiv]
      rfl
    have t := cancel_radius (m:=m) (H:=fun p x => p.2 • R p x) (smooth_horizontal U i c)
      ((contDiff_snd.comp contDiff_fst).smul j) a (y,0) w
    simpa [horizontal] using t
  obtain ⟨R,r,j⟩ := factor_one c u
  refine ⟨R,r,fun p x => ?_⟩
  rw [e,j,pow_one,smul_smul,pow_succ]

end
end LiYau.Signature
