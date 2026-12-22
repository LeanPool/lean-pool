/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowFlow

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowCoupled

/-! # The coupled estimates applied to the literal C.5 trajectories -/

@[expose] public section

noncomputable section
open Matrix Set Finset
open scoped Matrix.Norms.Operator BigOperators

namespace C153.RegularFastSlow
open C153.RegularTwoState

/-- The bound for coupling the transformed slow state into the fast equation. -/
def fastCouplingBound (C : Mat) (V : Vec) : ℝ :=
  (∑ j : Fin 2, ‖V j‖) * ‖C‖

/-- The bound for feedback from the fast coordinate into the slow equation. -/
def slowCouplingBound (C : Mat) (U V : Vec) : ℝ :=
  ‖(reduced C U V) *ᵥ shear U V‖

theorem fastCouplingBound_nonneg (C : Mat) (V : Vec) : 0 ≤ fastCouplingBound C V := by
  unfold fastCouplingBound
  positivity

theorem slowCouplingBound_nonneg (C : Mat) (U V : Vec) : 0 ≤ slowCouplingBound C U V :=
  norm_nonneg _

theorem fast_forcing_bound (C : Mat) (V x : Vec) :
    ‖-(V ⬝ᵥ (C *ᵥ x))‖ ≤ fastCouplingBound C V * ‖x‖ := by
  rw [norm_neg]
  calc
    _ ≤ (∑ j : Fin 2, ‖V j‖) * ‖C *ᵥ x‖ := norm_dotProduct_bound V _
    _ ≤ (∑ j : Fin 2, ‖V j‖) * (‖C‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec C x)
        (Finset.sum_nonneg fun j _ => norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

theorem slow_forcing_bound_eq (C : Mat) (U V : Vec) (r : ℂ) :
    ‖-(r • ((reduced C U V) *ᵥ shear U V))‖ = slowCouplingBound C U V * ‖r‖ := by
  rw [norm_neg, norm_smul, mul_comm]
  rfl

/-- Quantitative bounds for the actual transformed block exponential. -/
theorem literal_coupled_bounds (D : ℂ) (C : Mat) (U V : Vec) (q₀ : FullVec) (T : ℝ)
    (hα : pivot U V ≠ 0) (hT : 0 ≤ T) (hγ : 0 < (fastCoeff D C U V).re)
    (hLarge : 2 * ((Real.exp (T * ‖reduced C U V‖)) ^ 2 * slowCouplingBound C U V * T *
       fastCouplingBound C V) ≤ (fastCoeff D C U V).re) :
    let G := reduced C U V
    let d := (fastCoeff D C U V).re
    let B := fastCouplingBound C V
    let H := slowCouplingBound C U V
    let r := R D C U V q₀
    let s := S D C U V q₀
    let b := slowBound G T H d (r 0) (s 0)
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖s t‖ ≤ b ∧
      ‖r t‖ ≤ Real.exp (-d*t)*‖r 0‖ + B*b/d ∧
      ‖s t - NormedSpace.exp (t • G) *ᵥ s 0‖ ≤
        (Real.exp (T*‖G‖))^2 * H * ((‖r 0‖+t*(B*b))/d) := by
  let r := R D C U V q₀
  let s := S D C U V q₀
  let f := fun t : ℝ => -(V ⬝ᵥ (C *ᵥ s t))
  let g := fun t : ℝ => -(r t • ((reduced C U V) *ᵥ shear U V))
  have hr (t : ℝ) : HasDerivAt r (-(fastCoeff D C U V) * r t + f t) t := by
    simpa only [r, s, f, sub_eq_add_neg] using (actual_transformed_ODE D C U V q₀ hα t).1
  have hs (t : ℝ) : HasDerivAt s ((reduced C U V) *ᵥ s t + g t) t := by
    simpa only [r, s, g, sub_eq_add_neg] using (actual_transformed_ODE D C U V q₀ hα t).2
  have hcr : Continuous r := continuous_iff_continuousAt.mpr (fun t => (hr t).continuousAt)
  have hcs : Continuous s := continuous_iff_continuousAt.mpr (fun t => (hs t).continuousAt)
  have hf : Continuous f :=
    (continuous_const.dotProduct (continuous_const.matrix_mulVec hcs)).neg
  have hg : Continuous g := (hcr.smul continuous_const).neg
  exact coupled_variation_absorption (reduced C U V) (fastCoeff D C U V) r f s g T
    (fastCouplingBound C V) (slowCouplingBound C U V) hT (fastCouplingBound_nonneg _ _)
    (slowCouplingBound_nonneg _ _ _) hγ hLarge hr hf hs hg
    (fun t _ => fast_forcing_bound C V (s t))
    (fun t _ => (slow_forcing_bound_eq C U V (r t)).le)

/-- Physical chart version: the damping threshold follows from a bound on
the actual trace plus the bounded slow correction, not a decay hypothesis. -/
theorem literal_fast_bound_from_trace (D : ℂ) (C : Mat) (U V : Vec)
    (q₀ : FullVec) (T d M : ℝ) (hα : pivot U V ≠ 0) (hT : 0 ≤ T)
    (htrace : (regularGenerator D C U V).trace.re ≤ -d)
    (hslow : ‖C.trace - V ⬝ᵥ (C *ᵥ shear U V)‖ ≤ M) (hpos : 0 < d - M)
    (hLarge : 2 * ((Real.exp (T * ‖reduced C U V‖)) ^ 2 * slowCouplingBound C U V * T *
      fastCouplingBound C V) ≤ d - M) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖R D C U V q₀ t‖ ≤
      Real.exp (-(fastCoeff D C U V).re*t)*‖R D C U V q₀ 0‖ +
      fastCouplingBound C V *
        slowBound (reduced C U V) T (slowCouplingBound C U V) (fastCoeff D C U V).re
          (R D C U V q₀ 0) (S D C U V q₀ 0) / (fastCoeff D C U V).re := by
  have hd := fast_real_part_from_trace D C U V d M htrace hslow
  intro t ht
  exact (literal_coupled_bounds D C U V q₀ T hα hT (hpos.trans_le hd)
    (hLarge.trans hd) t ht).2.1

end C153.RegularFastSlow
