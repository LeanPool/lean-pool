/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Smoothness and coordinate derivatives of the three source factors

Source: §2.1, lines 178–193, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G01E_ChebyshevFactorDerivatives`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevData
open scoped ContDiff

/-- The exact factors are smooth and have the expected coordinate gradients.
Source: §2.1, lines 178–193. Polynomial evaluation is smooth; compose its derivative
with the two coordinate projections and differentiate sums, squares and constants.
No height estimate or simplicity assumption is needed for these identities. -/
theorem factor_derivatives (s : ℕ) :
    ContDiff ℝ ∞ (A s) ∧ ContDiff ℝ ∞ (B s) ∧ ContDiff ℝ ∞ C ∧
    ∀ p : ℝ × ℝ,
      (fderiv ℝ (A s) p (1, 0), fderiv ℝ (A s) p (0, 1)) =
        (deriv (q s) p.1, 2 * p.2) ∧
      (fderiv ℝ (B s) p (1, 0), fderiv ℝ (B s) p (0, 1)) =
        (deriv (q s) p.1, deriv (H s) p.2) ∧
      (fderiv ℝ C p (1, 0), fderiv ℝ C p (0, 1)) = (0, -1) := by
  have hpoly (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ ↦ P.eval x) := by
    exact P.contDiff_aeval (𝕜 := ℝ) ∞
  have hq : ContDiff ℝ ∞ (q s) := by
    exact ((hpoly (T s)).div_const 2).pow 2
  have hH : ContDiff ℝ ∞ (H s) :=
    (contDiff_id.pow 2).add (contDiff_const.mul (hpoly (R s)))
  refine ⟨((hq.comp contDiff_fst).add (contDiff_snd.pow 2)).sub contDiff_const,
    ((hq.comp contDiff_fst).add (hH.comp contDiff_snd)).sub contDiff_const,
    contDiff_const.sub contDiff_snd, ?_⟩
  intro p
  have hqx := ((hq.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := p.1)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hHy := ((hH.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := p.2)).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have hsq := ((hasDerivAt_id p.2).pow 2).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hA := (hqx.add hsq).sub_const 1
  have hB := (hqx.add hHy).sub_const 1
  have hC := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub bottomLevel
  change HasFDerivAt (A s) _ p at hA
  change HasFDerivAt (B s) _ p at hB
  change HasFDerivAt C _ p at hC
  rw [hA.fderiv, hB.fderiv, hC.fderiv]
  simp

end Hilbert16.ChebyshevData
