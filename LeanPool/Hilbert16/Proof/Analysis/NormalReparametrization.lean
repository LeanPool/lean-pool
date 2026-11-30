/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Normal derivatives under a moving radial coordinate
Source: Hilbert16 manuscript §2.3, endpoint variation, lines 244–250.
DAG node G06A_NormalReparametrization.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
/-- A zero radial derivative cancels a parameter-dependent radial displacement.
Source: G06A_FixedJetBranchBound proof step 8.
Proof: differentiate the joint scalar map along q↦(q,rho(q)). Linearity splits
its differential on (v,D rho v) into its values on (v,0) and (0,D rho v).
The second vector is D rho v times (0,1), whose differential is the zero
radial derivative. The first term is the fixed-radial-coordinate derivative.
-/
theorem normalReparametrization {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (H : Q × ℝ → ℝ) (ρ : Q → ℝ)
    (hH : DifferentiableAt ℝ H (0, ρ 0)) (hρ : DifferentiableAt ℝ ρ 0)
    (hr : deriv (fun r ↦ H (0, r)) (ρ 0) = 0) :
    DifferentiableAt ℝ (fun q ↦ H (q,ρ q)) 0 ∧
      fderiv ℝ (fun q ↦ H (q,ρ q)) 0 =
        fderiv ℝ (fun q ↦ H (q,ρ 0)) 0 := by
  have hm := hH.hasFDerivAt.comp (0 : Q) ((hasFDerivAt_id (0 : Q)).prodMk hρ.hasFDerivAt)
  have hf := hH.hasFDerivAt.comp (0 : Q)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Q) (ρ 0))
  have hd := hH.hasFDerivAt.comp_hasDerivAt (ρ 0)
    ((hasDerivAt_const (ρ 0) (0 : Q)).prodMk (hasDerivAt_id (ρ 0)))
  have hz : fderiv ℝ H (0,ρ 0) (0,1) = 0 := hd.deriv.symm.trans hr
  refine ⟨hm.differentiableAt, ?_⟩
  simp only [Function.comp_def, id_eq] at hm hf
  rw [hm.fderiv, hf.fderiv]
  ext v
  change fderiv ℝ H (0,ρ 0) (v,fderiv ℝ ρ 0 v) = fderiv ℝ H (0,ρ 0) (v,0)
  have he : (v,fderiv ℝ ρ 0 v) = (v,0) + (fderiv ℝ ρ 0 v) • ((0 : Q),(1 : ℝ)) := by simp
  rw [he, map_add, map_smul, hz, smul_zero, add_zero]
end Hilbert16
