/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalNearbyJoin
public import LeanPool.FixedTargetFourierLimits.ExpSpectralMapping
public import LeanPool.FixedTargetFourierLimits.QuotientSector
public import LeanPool.FixedTargetFourierLimits.AliasLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Physical Root Convergence for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Matrix Polynomial
open scoped Topology

namespace C153.PhysicalRootConvergence

/-- At one fixed root of unity, vanishing errors in the first `q` actual
endpoints give genuine roots of the time-one and tilted-generator
characteristic polynomials. The physical preparation is the model's own
normalized one-time preparation; models and rates may vary with `j`.
The strict margin selects the target logarithm without an eigenbranch. -/
theorem physical_fixed_root_convergence {q R n : ℕ} [NeZero n] (hq : 0 < q)
    (m : ℕ → C153.FiniteSampleCH.Model q R)
    (z T ell : ℂ) (hz : ‖z‖ = 1) (hzn : z ^ n = 1)
    (hT : Complex.exp ell = T)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (herrors : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ‖T ^ k - (m j).endpoint z k‖ ≤ e j)
    (hmargin : (Fintype.card (ZMod n × Fin q) + 1 : ℝ) * (-ell.re) +
      |ell.im| < 2 * Real.pi) :
    ∃ μ lam : ℕ → ℂ,
      (∀ j, (NormedSpace.exp ((m j).tilted z)).charpoly.IsRoot (μ j)) ∧
      (∀ j, ‖μ j - T‖ ^ q ≤ ((2 : ℝ) ^ q - 1) * e j) ∧
      (∀ j, ((m j).tilted z).charpoly.IsRoot (lam j)) ∧
      (∀ j, Complex.exp (lam j) = μ j) ∧
      Tendsto μ atTop (𝓝 T) ∧ Tendsto lam atTop (𝓝 ell) := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hnear (j : ℕ) : ∃ μ : ℂ,
      (NormedSpace.exp ((m j).tilted z)).charpoly.IsRoot μ ∧
      ‖μ - T‖ ^ q ≤ ((2 : ℝ) ^ q - 1) * e j :=
    C153.PhysicalNearbyJoin.physical_nearby_eigenvalue hq (m j) z T hz (e j)
      (he j) (happrox j)
  choose μ hμroot hdist using hnear
  have hlift (j : ℕ) : ∃ lam : ℂ,
      ((m j).tilted z).charpoly.IsRoot lam ∧ Complex.exp lam = μ j := by
    have hmem : μ j ∈ (NormedSpace.exp ((m j).tilted z)).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr (hμroot j)
    obtain ⟨lam, hlammem, hexp⟩ :=
      C153.ExpSpectralMapping.matrix_exp_root_lifts ((m j).tilted z) (μ j) hmem
    exact ⟨lam, (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hlammem,
      hexp⟩
  choose lam hlamroot hexp using hlift
  have hbound : Tendsto (fun j => ((2 : ℝ) ^ q - 1) * e j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul herrors)
  have hpow0 : Tendsto (fun j => ‖μ j - T‖ ^ q) atTop (𝓝 0) :=
    squeeze_zero (fun j => pow_nonneg (norm_nonneg _) _) hdist hbound
  have hnorm0 : Tendsto (fun j => ‖μ j - T‖) atTop (𝓝 0) := by
    have hr := (Real.continuous_rpow_const (q := ((q : ℝ)⁻¹))
      (by positivity)).tendsto 0 |>.comp hpow0
    convert hr using 1
    · ext j
      exact (Real.pow_rpow_inv_natCast (norm_nonneg _) (Nat.ne_of_gt hq)).symm
    · have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hi : 0 < ((q : ℝ)⁻¹) := inv_pos.mpr hqR
      rw [Real.zero_rpow hi.ne']
  have hμt : Tendsto μ atTop (𝓝 T) := by
    apply tendsto_sub_nhds_zero_iff.mp
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hsector (j : ℕ) : |(lam j).im| ≤
      (Fintype.card (ZMod n × Fin q) + 1 : ℝ) * (-(lam j).re) :=
    C153.QuotientSector.tilted_root_of_unity_charpoly_sector (m j) z (lam j)
      hzn (hlamroot j)
  refine ⟨μ, lam, hμroot, hdist, hlamroot, hexp, hμt, ?_⟩
  apply C153.AliasLimit.tendsto_of_exp_tendsto_and_sector
    (Fintype.card (ZMod n × Fin q) + 1 : ℝ) ell μ lam
    (by positivity) hmargin
  · simpa only [hT] using hμt
  · exact hexp
  · exact hsector

end C153.PhysicalRootConvergence
