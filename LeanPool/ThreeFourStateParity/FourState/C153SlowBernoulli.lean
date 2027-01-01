/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153DefectConv

public import Mathlib.Analysis.Real.Pi.Bounds
/-! # A genuine Bernoulli sublaw inside the stationary slow time-one endpoint -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

/-- Total mass, also for signed integer masses. -/
def totalLinear : Mass →L[ℝ] ℝ := lp.tsumCLM ℝ ℤ ℝ

@[simp] theorem totalLinear_apply (f : Mass) : totalLinear f = ∑' x : ℤ, f x := rfl

theorem norm_eq_total_of_nonneg (f : Mass) (hf : ∀ x, 0 ≤ f x) :
    ‖f‖ = totalLinear f := by
  rw [← (hasSum_norm_mass f).tsum_eq]
  simp only [totalLinear_apply, Real.norm_eq_abs, abs_of_nonneg (hf _)]

theorem total_atom (x : ℤ) : totalLinear (atom x) = 1 := by
  rw [← norm_eq_total_of_nonneg (atom x) (fun y ↦ by simp [atom_apply]; split_ifs <;> norm_num)]
  exact norm_atom _

theorem pathMass_nonneg {ι : Type*} (P : PathLaw ι) (x : ℤ) : 0 ≤ P.pushMass x := by
  rw [← (P.pushMass_at x).tsum_eq]
  refine tsum_nonneg fun i ↦ mul_nonneg (P.nonneg _) ?_
  rw [atom_apply]
  split_ifs <;> norm_num

theorem total_pathMass {ι : Type*} (P : PathLaw ι) : totalLinear P.pushMass = 1 := by
  have h := P.pushMass_hasSum.mapL totalLinear
  simp only [map_smul, total_atom, smul_eq_mul, mul_one] at h
  exact h.unique P.total

theorem slow_one_eq_push : slowLaw 1 = (PathLaw.poisson slowRate).pushMass := by
  rw [PathLaw.pushMass_poisson, slowLaw, mul_one]

theorem slow_one_nonneg (x : ℤ) : 0 ≤ slowLaw 1 x := by
  rw [slow_one_eq_push]; exact pathMass_nonneg _ _

theorem total_slow_one : totalLinear (slowLaw 1) = 1 := by
  rw [slow_one_eq_push, total_pathMass]

/-- The literal paper value of the low atom used in (D.3). -/
def a₀ : ℝ := Real.exp (-Real.pi) * (1 + Real.pi / 2)

/-- Mass of the half-Bernoulli component of the paper's slow law. -/
def b₀ : ℝ := 2 * a₀

theorem a₀_pos : 0 < a₀ := by
  unfold a₀
  have h := Real.pi_pos
  positivity

theorem b₀_pos : 0 < b₀ := by unfold b₀; exact mul_pos (by norm_num) a₀_pos

private theorem slow_lower_finite (s : Finset (ℕ × Bool)) (x : ℤ) :
    (∑ i ∈ s, (PathLaw.poisson slowRate).weight i *
      atom ((PathLaw.poisson slowRate).value i : ℤ) x) ≤ slowLaw 1 x := by
  rw [slow_one_eq_push]
  have h := (PathLaw.poisson slowRate).pushMass_at x
  rw [← h.tsum_eq]
  apply (h.summable.sum_le_tsum s (fun i _ ↦ mul_nonneg ((PathLaw.poisson slowRate).nonneg i) ?_))
  rw [atom_apply]
  split_ifs <;> norm_num

theorem slow_zero_lower : a₀ ≤ slowLaw 1 0 := by
  have h := slow_lower_finite ({(0, false), (0, true), (1, true)} : Finset (ℕ × Bool)) 0
  have he : (∑ i ∈ ({(0, false), (0, true), (1, true)} : Finset (ℕ × Bool)),
      (PathLaw.poisson slowRate).weight i *
        atom ((PathLaw.poisson slowRate).value i : ℤ) 0) = a₀ := by
    have hr : (slowRate : ℝ) = Real.pi := rfl
    norm_num [PathLaw.poisson, hr, poissonNat, SlowParity.displacement, atom_apply, a₀]
    ring
  exact he.ge.trans h

theorem slow_one_strict : a₀ < slowLaw 1 1 := by
  have h := slow_lower_finite ({(1, false), (2, false), (2, true)} : Finset (ℕ × Bool)) 1
  have he : (∑ i ∈ ({(1, false), (2, false), (2, true)} : Finset (ℕ × Bool)),
      (PathLaw.poisson slowRate).weight i * atom ((PathLaw.poisson slowRate).value i : ℤ) 1) =
        Real.exp (-Real.pi) * (Real.pi / 2 + Real.pi ^ 2 / 2) := by
    have hr : (slowRate : ℝ) = Real.pi := rfl
    norm_num [PathLaw.poisson, hr, poissonNat, SlowParity.displacement, atom_apply]
    ring
  apply lt_of_lt_of_le _ (he.ge.trans h)
  unfold a₀
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

theorem b₀_lt_one : b₀ < 1 := by
  have hs : (∑ x ∈ ({0, 1} : Finset ℤ), slowLaw 1 x) ≤ 1 := by
    have h := (hasSum_norm_mass (slowLaw 1)).summable
    have hnorm : ‖slowLaw 1‖ = 1 :=
      (norm_eq_total_of_nonneg _ slow_one_nonneg).trans total_slow_one
    have hsum : HasSum (fun x : ℤ ↦ slowLaw 1 x) 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (slow_one_nonneg _), hnorm] using
        hasSum_norm_mass (slowLaw 1)
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun i _ ↦ slow_one_nonneg i)
  norm_num at hs
  unfold b₀
  linarith only [slow_zero_lower, slow_one_strict, hs]

/-- The honest half-Bernoulli integer mass on the two atoms 0 and 1. -/
def halfBernoulli : Mass := (1 / 2 : ℝ) • (atom 0 + atom 1)

theorem total_halfBernoulli : totalLinear halfBernoulli = 1 := by
  unfold halfBernoulli
  rw [map_smul, map_add, total_atom, total_atom, smul_eq_mul]
  norm_num

/-- The other probability law left after taking the half-Bernoulli component. -/
def slowResidual : Mass := (1 - b₀)⁻¹ • (slowLaw 1 - b₀ • halfBernoulli)

theorem residual_nonneg (x : ℤ) : 0 ≤ slowResidual x := by
  have hC : 0 < 1 - b₀ := sub_pos.mpr b₀_lt_one
  simp only [slowResidual, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hC.le) (sub_nonneg.mpr ?_)
  have hx : b₀ * (1 / 2 : ℝ) = a₀ := by unfold b₀; ring
  rw [halfBernoulli]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ← mul_assoc, hx,
    atom_apply]
  by_cases h0 : x = 0
  · subst x
    simpa using slow_zero_lower
  · by_cases h1 : x = 1
    · subst x
      simpa using slow_one_strict.le
    · simpa [h0, h1] using slow_one_nonneg x

theorem norm_slowResidual : ‖slowResidual‖ = 1 := by
  rw [norm_eq_total_of_nonneg _ residual_nonneg]
  have hC : 1 - b₀ ≠ 0 := ne_of_gt (sub_pos.mpr b₀_lt_one)
  simp only [slowResidual, map_smul, map_sub, total_slow_one, total_halfBernoulli, smul_eq_mul,
    mul_one, inv_mul_cancel₀ hC]

theorem slow_bern_split :
    slowLaw 1 = b₀ • halfBernoulli + (1 - b₀) • slowResidual := by
  rw [slowResidual, smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr b₀_lt_one)), one_smul]
  abel

end C153.FastDefect
