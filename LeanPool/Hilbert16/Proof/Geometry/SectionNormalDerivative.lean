/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData

/-!
# The nonzero normal derivative on the signed section

Source: §2.3, lines 243–247, of `Hilbert16_PowerLowerBound_Proof.tex`.
This proves the nonzero conversion factor between normal displacement and the actual
signed section coordinate, for either orientation of the section.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)

/-- The section derivative of the defining function is nonzero.
Source: §2.3, lines 243–247; G06A step 9. At the reference crossing the cofactor
identity says that `dF` annihilates the velocity. If it also annihilated the section
tangent, the nonzero determinant of these two vectors would force `dF = 0` by
Cramer's identity, contradicting regularity of the defining function. The chain
rule identifies its value on the section tangent with the displayed derivative. -/
theorem sectionNormalDerivative_ne_zero {I : Type*} [Fintype I]
    (D : ConnectionData I) :
    deriv (fun s ↦ D.F (D.crossSection.parametrization s)) 0 ≠ 0 := by
  obtain ⟨r, hr, heq⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, D.curve r = D.gamma 0 := by
    have hmem : D.gamma 0 ∈ range D.gamma := mem_range_self 0
    rw [D.gamma_range] at hmem
    exact hmem
  have hdom : D.gamma 0 ∈ D.domain := by
    rw [← heq]
    exact D.curve_mem_domain r (D.interval_subset_arcDomain ⟨hr.1.le, hr.2.le⟩)
  have hF : DifferentiableAt ℝ D.F (D.gamma 0) :=
    (D.F_smooth.contDiffAt (D.domain_open.mem_nhds hdom)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ D.crossSection.parametrization 0 :=
    (D.crossSection.parametrization_smooth.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos D.crossSection.radius_pos,
        D.crossSection.radius_pos⟩)).differentiableAt (by simp)
  have hFzero : D.F (D.gamma 0) = 0 := by
    rw [← heq]
    exact D.F_zero r ⟨hr.1.le, hr.2.le⟩
  have hL : fderiv ℝ D.F (D.gamma 0) ≠ 0 := by
    rw [← heq]
    exact D.F_regular r ⟨hr.1.le, hr.2.le⟩
  have hLu : fderiv ℝ D.F (D.gamma 0) (D.X0 (D.gamma 0)) = 0 := by
    rw [D.cofactor_identity _ hdom, hFzero, mul_zero]
  have hchain : deriv (fun s ↦ D.F (D.crossSection.parametrization s)) 0 =
      fderiv ℝ D.F (D.gamma 0) (deriv D.crossSection.parametrization 0) := by
    have hF' : DifferentiableAt ℝ D.F (D.crossSection.parametrization 0) := by
      simpa only [D.section_zero] using hF
    simpa only [D.section_zero, Function.comp_def] using
      (hF'.hasFDerivAt.comp_hasDerivAt 0 hS.hasDerivAt).deriv
  rw [hchain]
  intro hLv
  apply hL
  ext w
  let u := D.X0 (D.gamma 0)
  let v := deriv D.crossSection.parametrization 0
  let det := u 0 * v 1 - u 1 * v 0
  have hdet : det ≠ 0 := D.section_transverse
  have hspan : det • w = (w 0 * v 1 - w 1 * v 0) • u +
      (u 0 * w 1 - u 1 * w 0) • v := by
    ext i
    fin_cases i <;> simp [det, Pi.smul_apply, Pi.add_apply] <;> ring
  have h := congrArg (fderiv ℝ D.F (D.gamma 0)) hspan
  simp only [map_smul, map_add, hLu, hLv, smul_eq_mul, mul_zero, add_zero, u, v] at h
  exact (mul_eq_zero.mp h).resolve_left hdet

end Hilbert16.Melnikov
