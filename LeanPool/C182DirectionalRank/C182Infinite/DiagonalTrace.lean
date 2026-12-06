/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Infinite.FiniteJoin

/-! # Diagonal Trace -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal NNReal Topology CStarAlgebra ComplexOrder InnerProductSpace InnerProduct

namespace C182Infinite

open U22V C182Aperture C182Ratio C182TriadOp

section Abstract

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hsEnergy_basis_independent (e : HilbertBasis I ℂ H) (f : HilbertBasis J ℂ H)
    (W : End H) : hsEnergy e W = hsEnergy f W :=
  (hsEnergy_adjoint e f W).symm.trans (hsEnergy_adjoint f f W)

theorem regularizedTrace_basis_independent (e : HilbertBasis I ℂ H) (f : HilbertBasis J ℂ H)
    (B : End H) : regularizedTrace e B = regularizedTrace f B :=
  congrArg ENNReal.toReal (hsEnergy_basis_independent e f _)

/-- Apply the real function `x ↦ x - 1 - log x` to `B` by continuous functional calculus. -/
def logDefect (B : End H) : End H := cfc (fun x : ℝ => x-1-Real.log x) B

/-- The positive square is exactly the ordinary real functional-calculus
operator B−I−log B, defined without any general trace or determinant API. -/
theorem logWeight_square_eq_cfc (B : End H) (hB : IsSelfAdjoint B)
    (hp : ∀ x ∈ spectrum ℝ B, 0 < x) :
    (logWeight B).adjoint * logWeight B = logDefect B := by
  unfold logDefect
  let f (x : ℝ) := Real.sqrt (logReg x)
  let g (x : ℝ) := x-1
  have hf : ContinuousOn f (spectrum ℝ B) := fun x hx =>
    (Real.continuous_sqrt.continuousAt.comp (logReg_continuousAt (hp x hx))).continuousWithinAt
  have hg : ContinuousOn g (spectrum ℝ B) :=
    (continuous_id.sub continuous_const).continuousOn
  have hh : cfc g B = B-1 := by
    change cfc (fun x : ℝ => x-1) B = _
    rw [cfc_sub (fun x : ℝ => x) (fun _ => (1:ℝ)) B continuous_id.continuousOn continuousOn_const,
      cfc_id' ℝ B hB,cfc_const_one ℝ B hB]
  have hw : logWeight B = cfc (fun x => f x*g x) B := by
    rw [cfc_mul f g B hf hg,hh]
    rfl
  have hfg : ContinuousOn (fun x => f x*g x) (spectrum ℝ B) := hf.mul hg
  rw [← ContinuousLinearMap.star_eq_adjoint,(logWeight_selfAdjoint B).star_eq,
    hw,← pow_two,← cfc_pow (fun x => f x*g x) 2 B hfg hB]
  apply cfc_congr
  intro x hx
  change (Real.sqrt (logReg x)*(x-1))^2 = x-1-Real.log x
  rw [mul_pow,Real.sq_sqrt (logReg_nonneg (hp x hx)),logReg_mul_square (hp x hx)]

theorem regularizedTrace_eq_summable_diagonal (e : HilbertBasis I ℂ H) (B : End H)
    (hB : IsSelfAdjoint B) (hp : ∀ x ∈ spectrum ℝ B, 0 < x) (hA : hsEnergy e (B - 1) ≠ ⊤) :
    let D := logDefect B
    Summable (fun i => (⟪e i,D (e i)⟫_ℂ).re) ∧
      regularizedTrace e B = ∑' i, (⟪e i,D (e i)⟫_ℂ).re := by
  dsimp only
  have hW := logWeight_finite e B hA
  have hs := hsEnergy_summable e hW
  have hi (i : I) : (⟪e i,(logDefect B) (e i)⟫_ℂ).re =
      ‖(logWeight B) (e i)‖^2 := by
    rw [← logWeight_square_eq_cfc B hB hp]
    change (⟪e i,(logWeight B).adjoint (logWeight B (e i))⟫_ℂ).re = _
    rw [adjoint_inner_right,norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  simp_rw [hi]
  refine ⟨hs,?_⟩
  unfold regularizedTrace
  rw [hsEnergy_summable_toReal e _ hs,ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]

end Abstract

end C182Infinite
