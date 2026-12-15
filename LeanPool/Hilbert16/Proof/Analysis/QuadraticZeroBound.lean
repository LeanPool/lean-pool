/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith

/-! # A quadratic bound at a double zero
Source: Hilbert16 manuscript §2.3, lines 232 and 244–250, endpoint variation;
DAG node G06A_QuadraticZeroBound. This supplies the vector-valued Taylor estimate.
-/

@[expose] public section

open Set
open scoped ContDiff
namespace Hilbert16
/-- A C² curve with zero value and derivative at zero is bounded quadratically.
Source: G06A_FixedJetBranchBound proof steps 4–5.
Proof: restrict to radius a/2 and bound the continuous second derivative by M.
The convex mean-value bound applied first to f' gives ||f'(t)||≤M|t|.
Applied to f on [-|r|,|r|], it then gives ||f(r)||≤M|r|². This includes r=0
and negative r. No completeness assumption or scalar mean-value equality is used.
-/
theorem quadraticZeroBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) (ha : 0 < a)
    (hf : ContDiffOn ℝ 2 f (Ioo (-a) a)) (hf0 : f 0 = 0)
    (hd0 : deriv f 0 = 0) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < a ∧ 0 ≤ M ∧
      ∀ r : ℝ, |r| ≤ δ → ‖f r‖ ≤ M * r ^ 2 := by
  let δ := a / 2
  have hδ : 0 < δ := half_pos ha
  have hδa : δ < a := half_lt_self ha
  have hsub : Icc (-δ) δ ⊆ Ioo (-a) a := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg : ContDiffOn ℝ 1 (deriv f) (Ioo (-a) a) :=
    hf.deriv_of_isOpen isOpen_Ioo (by decide)
  have hcont := hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
  have hz : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hz)
  have hdf (t) (ht : t ∈ Ioo (-a) a) : HasDerivAt f (deriv f t) t :=
    (hf.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by decide) |>.hasDerivAt
  have hdg (t) (ht : t ∈ Ioo (-a) a) :
      HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (hg.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt_one.hasDerivAt
  have hinc (t : ℝ) (ht : |t| ≤ δ) : ‖deriv f t‖ ≤ M * |t| := by
    have h := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hdg x (hsub hx)).hasDerivWithinAt) hM hz (abs_le.mp ht)
    simpa [hd0, Real.norm_eq_abs] using h
  refine ⟨δ, M, hδ, hδa, hM0, ?_⟩
  intro r hr
  have hsmall : Icc (-|r|) |r| ⊆ Icc (-δ) δ := by
    intro t ht
    exact abs_le.mp ((abs_le.mpr ht).trans hr)
  have h := (convex_Icc (-|r|) |r|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hdf x (hsub (hsmall hx))).hasDerivWithinAt)
    (fun x hx ↦ (hinc x ((abs_le.mpr hx).trans hr)).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hM0))
    (show (0 : ℝ) ∈ Icc (-|r|) |r| from ⟨by simp, abs_nonneg r⟩)
    (abs_le.mp (le_refl |r|))
  simpa [hf0, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using h
end Hilbert16
