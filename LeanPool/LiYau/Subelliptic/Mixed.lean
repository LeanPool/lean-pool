/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Space

/-! # Mixed derivatives of a two-variable test kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer

theorem smoothL (V : VF E) : ContDiff ℝ ∞ (left V) :=
  (V.property.comp contDiff_fst).prodMk contDiff_const

theorem smoothR (V : VF E) : ContDiff ℝ ∞ (right V) :=
  contDiff_const.prodMk (V.property.comp contDiff_snd)

theorem smoothK {U : (B) → (B)} (u : ContDiff ℝ ∞ U) (c : ContDiff ℝ ∞ (a r)) :
    ContDiff ℝ ∞ (derivK U a r) := (c.fderiv_right (by simp)).clm_apply u

open VectorField

theorem independent (V W : VF E) : lieBracket ℝ (left V) (right W) z = 0 := by
  have l := ((V.property.differentiable (by simp) z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : E) z)
  have t := (hasFDerivAt_const (𝕜 := ℝ) (0 : E) z).prodMk
    ((W.property.differentiable (by simp) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ)))
  unfold lieBracket
  unfold left right
  simp only [Function.comp_def] at l t
  rw [l.fderiv,t.fderiv]
  simp

theorem mixed (V W : VF E) (c : ContDiff ℝ ∞ (a r)) :
    derivK (left V) (derivK (right W) a) r z =
      derivK (right W) (derivK (left V) a) r z := by
  have j := fderiv_apply_lieBracket (c.contDiffAt (x := z)) (by simp)
    ((smoothL V).differentiable (by simp) z) ((smoothR W).differentiable (by simp) z)
  rw [independent,map_zero] at j
  exact sub_eq_zero.mp j.symm

theorem diag_eq (V : VF E) (a : A) :
    diag V a = derivK (left V) a + derivK (right V) a := by
  funext r z
  have e : shift V z = left V z + right V z := by simp [shift,left,right,Prod.mk_add_mk]
  simp [diag,derivK,e]

/-- Lift a coefficient to the kernel variables by evaluation in the second coordinate. -/
def coeff (q : Coeff E) : A := fun _ z => q.val z.2

theorem smoothC (q : Coeff E) : ContDiff ℝ ∞ (coeff q r) := q.property.comp contDiff_snd

theorem mulL (V : VF E) (q : Coeff E) (c : ContDiff ℝ ∞ (a r)) :
    derivK (left V) (coeff q * a) r z = coeff q r z * derivK (left V) a r z := by
  have t := (q.property.differentiable (by simp) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ))
  change HasFDerivAt (coeff q r) _ z at t
  simp [derivK,fderiv_mul t.differentiableAt (c.differentiable (by simp) z),
    t.fderiv,left]

theorem addK (U : (B) → (B)) (c : ContDiff ℝ ∞ (a r)) (d : ContDiff ℝ ∞ (b r)) :
    derivK U (a+b) r z = derivK U a r z + derivK U b r z := by
  simp [derivK,fderiv_add (c.differentiable (by simp) z) (d.differentiable (by simp) z)]

theorem subK (U : (B) → (B)) (c : ContDiff ℝ ∞ (a r)) (d : ContDiff ℝ ∞ (b r)) :
    derivK U (a-b) r z = derivK U a r z - derivK U b r z := by
  simp [derivK,fderiv_sub (c.differentiable (by simp) z) (d.differentiable (by simp) z)]

end Localizer
end
end LiYau.Subelliptic
