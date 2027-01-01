/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Regular
import LeanPool.FPPFluctuations.Lattice.ScTight.Representative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Uniform derivative bounds and reversal of the two penalties (pl:1110, 1165–1167). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter Set
open scoped NNReal Topology

theorem upper_det_penalty_reflect (μ : PtNorm 1) (mode : ScPenaltyChoice) (lam p wQ s : ℝ) :
    upperPenalty μ mode lam p wQ 1 s = upperPenalty μ mode lam p wQ 0 (-s) := by
  cases mode <;> simp [upperPenalty, scPenSym, scPenAsym]

private theorem upper_det_sqrt_deriv {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (lam ^ 2 + x ^ 2)) (s / Real.sqrt (lam ^ 2 + s ^ 2)) s := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg s)
  have he := HasDerivAt.sqrt (((hasDerivAt_id s).pow 2).const_add (lam ^ 2)) hp.ne'
  convert he using 1
  · funext x
    simp
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [(Real.sqrt_pos.mpr hp).ne']

private theorem upper_det_deriv_bound (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam p r : ℝ) (hlam : 0 < lam) (i : Fin 2) (s : ℝ) :
    |deriv (upperPenalty μ mode lam p r i) s| ≤ match mode with
      | .symm M => |M|
      | .asymm δ => |r| * (|μ.val (pt2 0 1) - δ| + |p|) := by
  have h := upper_det_sqrt_deriv hlam s
  have hp := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg s))
  have hs : |s / Real.sqrt (lam ^ 2 + s ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one₀ hp, ← Real.sqrt_sq_eq_abs s]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg lam))
  cases mode with
  | symm M =>
      change |deriv (scPenSym M lam) s| ≤ |M|
      unfold scPenSym
      rw [(h.const_mul M).deriv, abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (abs_nonneg M)
  | asymm δ =>
      let e : ℝ := if i = 0 then 1 else -1
      have he : |e| = 1 := by dsimp only [e]; split <;> norm_num
      let m := μ.val (pt2 0 1)
      change |deriv (scPenAsym m δ lam p r e) s| ≤ |r| * (|m - δ| + |p|)
      have hsub : HasDerivAt (fun y => (m - δ) * Real.sqrt (lam ^ 2 + y ^ 2) - e * p * y)
          ((m - δ) * (s / Real.sqrt (lam ^ 2 + s ^ 2)) - e * p) s :=
        (h.const_mul (m - δ)).sub (hasDerivAt_const_mul (e * p))
      unfold scPenAsym
      rw [(hsub.const_mul r).deriv, abs_mul]
      apply mul_le_mul_of_nonneg_left ((abs_sub _ _).trans _) (abs_nonneg r)
      rw [abs_mul, abs_mul e, he, one_mul]
      simpa only [mul_one] using add_le_add_left
        (mul_le_mul_of_nonneg_left hs (abs_nonneg (m - δ))) |p|

private theorem upper_det_bounded_of_eventually {f : ℕ → ℝ} {M : ℝ}
    (h : ∀ᶠ j in atTop, |f j| ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, |f j| ≤ B := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
  let S := ∑ j ∈ Finset.range j₀, |f j|
  refine ⟨max 0 (max M S), le_max_left _ _, fun j => ?_⟩
  by_cases hj : j₀ ≤ j
  · exact (hj₀ j hj).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.mpr (lt_of_not_ge hj))).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem upper_det_penalty_deriv_uniform (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam : ℝ) (hlam : 0 < lam) (p r : ℕ → ℝ)
    (hbound : match mode with
      | .symm _ => True
      | .asymm _ => ∃ C : ℝ, ∀ᶠ j in atTop, |p j| ≤ C ∧ |r j| ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (j : ℕ) (i : Fin 2) (s : ℝ),
      |deriv (upperPenalty μ mode lam (p j) (r j) i) s| ≤ M := by
  cases mode with
  | symm K =>
      exact ⟨max 1 |K|, le_max_left _ _, fun j i s =>
        (upper_det_deriv_bound μ (.symm K) lam (p j) (r j) hlam i s).trans (le_max_right _ _)⟩
  | asymm δ =>
      obtain ⟨C, hC⟩ := hbound
      obtain ⟨B, hB, hp⟩ := upper_det_bounded_of_eventually (hC.mono fun _ h => h.1)
      obtain ⟨D, _, hr⟩ := upper_det_bounded_of_eventually (hC.mono fun _ h => h.2)
      let m := μ.val (pt2 0 1)
      refine ⟨max 1 (D * (|m - δ| + B)), le_max_left _ _, fun j i s => ?_⟩
      exact (upper_det_deriv_bound μ (.asymm δ) lam (p j) (r j) hlam i s).trans
        ((mul_le_mul (hr j) (add_le_add (le_refl |m - δ|) (hp j)) (by positivity)
          ((abs_nonneg _).trans (hr j))).trans (le_max_right _ _))

end FPPCurvature
