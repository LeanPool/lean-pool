/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-! # HS Energy -/

@[expose] public section
noncomputable section

open Filter Function ContinuousLinearMap
open scoped Topology ENNReal NNReal InnerProductSpace InnerProduct

namespace C182Infinite

variable {H F G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {I J : Type*}

/-- Extended squared Hilbert–Schmidt energy with explicitly chosen source
basis. Its value is real and finite precisely for summable squared energies. -/
def hsEnergy (e : HilbertBasis I ℂ H) (T : H →L[ℂ] F) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖T (e i)‖ ^ 2)

theorem summable_parseval (e : HilbertBasis I ℂ H) (x : H) :
    HasSum (fun i => ‖⟪e i,x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (e.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, e.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

theorem extended_parseval (e : HilbertBasis I ℂ H) (x : H) :
    (∑' i, ENNReal.ofReal (‖⟪e i,x⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_parseval e x).summable,
    (summable_parseval e x).tsum_eq]

/-- The right-ideal step uses Tonelli of the actual matrix coefficient energies,
never an assumed trace-class or Schatten API. -/
theorem hsEnergy_adjoint [CompleteSpace H] [CompleteSpace F] (e : HilbertBasis I ℂ H) (f :
    HilbertBasis J ℂ F) (T : H →L[ℂ] F) :
    hsEnergy f T.adjoint = hsEnergy e T := by
  unfold hsEnergy
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪e i,T.adjoint (f j)⟫_ℂ‖ ^ 2) := by
      simp_rw [extended_parseval e]
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖⟪f j,T (e i)⟫_ℂ‖ ^ 2) := by
      have coeff (i : I) (j : J) : ‖⟪e i,T.adjoint (f j)⟫_ℂ‖ = ‖⟪f j,T (e i)⟫_ℂ‖ := by
        rw [adjoint_inner_right]
        exact norm_inner_symm (𝕜 := ℂ) _ _
      simp_rw [coeff]
      exact tsum_comm
    _ = _ := by simp_rw [extended_parseval f]

theorem hsEnergy_comp_left (e : HilbertBasis I ℂ H) (A : F →L[ℂ] G) (T : H →L[ℂ] F) :
    hsEnergy e (A.comp T) ≤ ENNReal.ofReal (‖A‖ ^ 2) * hsEnergy e T := by
  unfold hsEnergy
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (‖A (T (e i))‖ ^ 2) ≤ ENNReal.ofReal (‖A‖^2) * ENNReal.ofReal (‖T (e i)‖^2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)

theorem hsEnergy_comp_right [CompleteSpace H] [CompleteSpace F] [CompleteSpace G] (e :
    HilbertBasis I ℂ H) (f : HilbertBasis J ℂ F)
    (T : F →L[ℂ] G) (A : H →L[ℂ] F)
    {K : Type*} (g : HilbertBasis K ℂ G) :
    hsEnergy e (T.comp A) ≤ ENNReal.ofReal (‖A‖ ^ 2) * hsEnergy f T := by
  rw [← hsEnergy_adjoint e g,adjoint_comp]
  have h := hsEnergy_comp_left g A.adjoint T.adjoint
  rwa [hsEnergy_adjoint f g T,LinearIsometryEquiv.norm_map] at h

theorem hsEnergy_add_le (e : HilbertBasis I ℂ H) (T U : H →L[ℂ] F) :
    hsEnergy e (T+U) ≤ 2*hsEnergy e T + 2*hsEnergy e U := by
  unfold hsEnergy
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro i
  have h : ‖(T+U) (e i)‖ ^ 2 ≤ 2*‖T (e i)‖^2 + 2*‖U (e i)‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (T (e i)) (U (e i))) 2).trans ?_
    nlinarith [sq_nonneg (‖T (e i)‖-‖U (e i)‖)]
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.ofReal_add (by positivity : (0:ℝ) ≤ 2*‖T (e i)‖^2)
    (by positivity : (0:ℝ) ≤ 2*‖U (e i)‖^2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] using hh

theorem hsEnergy_neg (e : HilbertBasis I ℂ H) (T : H →L[ℂ] F) :
    hsEnergy e (-T) = hsEnergy e T := by simp [hsEnergy]

theorem hsEnergy_summable_toReal (e : HilbertBasis I ℂ H) (T : H →L[ℂ] F)
    (h : Summable fun i => ‖T (e i)‖ ^ 2) :
    hsEnergy e T = ENNReal.ofReal (∑' i, ‖T (e i)‖^2) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h).symm

/-- Control of the ordinary operator norm follows by Parseval on the output
and the already proved exact adjoint-energy symmetry. -/
theorem opNorm_sq_le_hsEnergy [CompleteSpace H] [CompleteSpace F] (e : HilbertBasis I ℂ H) (f :
    HilbertBasis J ℂ F)
    (T : H →L[ℂ] F) : ENNReal.ofReal (‖T‖^2) ≤ hsEnergy e T := by
  by_cases ht : hsEnergy e T = ⊤
  · simp [ht]
  let c := (hsEnergy e T).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hcE : ENNReal.ofReal c = hsEnergy e T := ENNReal.ofReal_toReal ht
  have hbound (x : H) : ‖T x‖ ≤ Real.sqrt c * ‖x‖ := by
    have h : ENNReal.ofReal (‖T x‖ ^ 2) ≤ (hsEnergy f T.adjoint) * ENNReal.ofReal (‖x‖^2) := by
      rw [← extended_parseval f,hsEnergy,← ENNReal.tsum_mul_right]
      apply tsum_le_tsum
      intro j
      change ENNReal.ofReal (‖⟪f j,T x⟫_ℂ‖^2) ≤ ENNReal.ofReal (‖T.adjoint (f
          j)‖^2) * ENNReal.ofReal (‖x‖^2)
      rw [← adjoint_inner_left T,← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) _ _) 2)
    rw [hsEnergy_adjoint e f,← hcE,← ENNReal.ofReal_mul hc] at h
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt hc]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (sq_nonneg _))).mp h
  rw [← hcE]
  exact ENNReal.ofReal_le_ofReal (by
    have h := pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_bound T (Real.sqrt_nonneg c) hbound) 2
    rwa [Real.sq_sqrt hc] at h)

end C182Infinite
