/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionFieldSmooth

/-!
# The divided connection family has fixed saddle jets

Source: §2.3, lines 229–243. These are the algebraic and smoothness hypotheses for
applying the local connection theorem in the original X0 time.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
open Hilbert16Target (Plane)
variable {I : Type*} [Fintype I]

/-- The concentration factor is at least one on the field domain (§2.3). -/
theorem timeFactor_one_le (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    {z : Plane} (hz : z ∈ D.domain) : 1 ≤ D.timeFactor T z := by
  exact le_add_of_nonneg_right (mul_nonneg hT (D.Z_nonneg z hz))

/-- Positivity includes the endpoint case T=0 (§2.3). -/
theorem timeFactor_pos (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    {z : Plane} (hz : z ∈ D.domain) : 0 < D.timeFactor T z :=
  zero_lt_one.trans_le (D.timeFactor_one_le T hT hz)

/-- Division by the concentration factor is smooth on the field domain (§2.3). -/
theorem dividedField_joint_smooth (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (U : Set (I → ℝ)) :
    ContDiffOn ℝ ∞ (fun p : (I → ℝ) × Plane ↦ D.dividedField T p.1 p.2)
      (U ×ˢ D.domain) := by
  have hZ := D.Z_smooth.comp (contDiffOn_snd (s := U ×ˢ D.domain))
    (fun _ hp ↦ hp.2)
  exact ((contDiffOn_const.add (contDiffOn_const.mul hZ)).inv
    (fun p hp ↦ (D.timeFactor_pos T hT hp.2).ne')).smul (D.field_joint_smooth T U)

/-- At zero perturbation the divided field equals X0 on its domain (§2.3, line 243). -/
theorem dividedField_zero (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    {z : Plane} (hz : z ∈ D.domain) : D.dividedField T 0 z = D.X0 z := by
  simp [dividedField, field, smul_smul, (D.timeFactor_pos T hT hz).ne']

/-- Explicit normalized perturbation formula, only where the divisor is positive (§2.3). -/
theorem dividedField_eq (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (q : I → ℝ) {z : Plane} (hz : z ∈ D.domain) :
    D.dividedField T q z = D.X0 z + (D.timeFactor T z)⁻¹ • ∑ b, q b • D.Y b z := by
  simp only [dividedField, field, smul_add, smul_smul,
    inv_mul_cancel₀ (D.timeFactor_pos T hT hz).ne', one_smul]

/-- A zero perturbation jet stays zero after division by h_T. Source: §2.3, lines 229–243.
The finite perturbation sum has zero value and derivative at z. In the product rule
for its product with h_T inverse, both summands vanish. The remaining jet is X0's. -/
theorem dividedField_fixed_jet (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (q : I → ℝ) {z : Plane} (hz : z ∈ D.domain)
    (hX : D.X0 z = 0) (hY : ∀ b, D.Y b z = 0)
    (hDY : ∀ b, fderiv ℝ (D.Y b) z = 0) :
    D.dividedField T q z = 0 ∧ fderiv ℝ (D.dividedField T q) z = fderiv ℝ D.X0 z := by
  classical
  have hdom := D.domain_open.mem_nhds hz
  have hXd := (D.X0_smooth.contDiffAt hdom).differentiableAt (by simp)
  have hZd := (D.Z_smooth.contDiffAt hdom).differentiableAt (by simp)
  have hsum : HasFDerivAt (fun x ↦ ∑ b, q b • D.Y b x)
      (0 : Plane →L[ℝ] Plane) z := by
    have hb (b : I) : HasFDerivAt (fun x ↦ q b • D.Y b x)
        (0 : Plane →L[ℝ] Plane) z := by
      have hd := ((D.Y_smooth b).contDiffAt hdom).differentiableAt (by simp)
      convert hd.hasFDerivAt.const_smul (q b) using 1
      simp only [hDY b, smul_zero]
    simpa using HasFDerivAt.sum (u := Finset.univ) (fun b _ ↦ hb b)
  have hinv : DifferentiableAt ℝ (fun x ↦ (D.timeFactor T x)⁻¹) z :=
    ((differentiableAt_const (1 : ℝ)).add
      ((differentiableAt_const T).mul hZd)).inv
      (D.timeFactor_pos T hT hz).ne'
  have hprod : HasFDerivAt (fun x ↦ (D.timeFactor T x)⁻¹ • ∑ b, q b • D.Y b x)
      (0 : Plane →L[ℝ] Plane) z := by
    simpa [hY] using hinv.hasFDerivAt.smul hsum
  have heq : D.dividedField T q =ᶠ[𝓝 z]
      (fun x ↦ D.X0 x + (D.timeFactor T x)⁻¹ • ∑ b, q b • D.Y b x) :=
    Filter.eventually_of_mem hdom (fun x hx ↦ D.dividedField_eq T hT q hx)
  constructor
  · rw [D.dividedField_eq T hT q hz]
    simp [hX, hY]
  · exact (by simpa only [add_zero] using
      ((hXd.hasFDerivAt.add hprod).congr_of_eventuallyEq heq).fderiv)

/-- The reference orbit stays inside the smooth field domain (§2.3). -/
theorem gamma_mem_domain (D : ConnectionData I) (t : ℝ) : D.gamma t ∈ D.domain := by
  have hm : D.gamma t ∈ range D.gamma := mem_range_self t
  rw [D.gamma_range] at hm
  obtain ⟨r, hr, he⟩ := hm
  rw [← he]
  exact D.curve_mem_domain r (D.interval_subset_arcDomain ⟨hr.1.le, hr.2.le⟩)

/-- The labeled endpoints are distinct because the closed arc is embedded (§2.2–§2.3). -/
theorem pointMinus_ne_pointPlus (D : ConnectionData I) : D.pointMinus ≠ D.pointPlus := by
  intro h
  have := D.curve_injective (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) h
  norm_num at this

/-- The complete reference orbit solves the zero-parameter divided field (§2.3, line 243). -/
theorem gamma_divided_integralCurve (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    IsIntegralCurve D.gamma (fun _ ↦ D.dividedField T 0) := by
  intro t
  change HasDerivAt D.gamma (D.dividedField T 0 (D.gamma t)) t
  rw [D.dividedField_zero T hT (D.gamma_mem_domain t)]
  exact D.gamma_integralCurve t

/-- Both endpoint values and first jets are independent of the splitting parameters (§2.3). -/
theorem dividedField_endpoint_jets (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (q : I → ℝ) :
    (D.dividedField T q D.pointMinus = 0 ∧
      fderiv ℝ (D.dividedField T q) D.pointMinus = fderiv ℝ D.X0 D.pointMinus) ∧
    (D.dividedField T q D.pointPlus = 0 ∧
      fderiv ℝ (D.dividedField T q) D.pointPlus = fderiv ℝ D.X0 D.pointPlus) := by
  constructor
  · exact D.dividedField_fixed_jet T hT q
      (D.curve_mem_domain 0 (D.interval_subset_arcDomain (by norm_num)))
      D.X0_minus D.Y_minus D.Y_deriv_minus
  · exact D.dividedField_fixed_jet T hT q
      (D.curve_mem_domain 1 (D.interval_subset_arcDomain (by norm_num)))
      D.X0_plus D.Y_plus D.Y_deriv_plus

/-- The unchanged endpoint jets have one negative and one positive eigenvalue (§2.2–§2.3). -/
theorem dividedField_saddles (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    ∀ p ∈ ({D.pointMinus, D.pointPlus} : Set Plane), ∃ mu lam : ℝ,
      mu < 0 ∧ 0 < lam ∧
      Module.End.HasEigenvalue (fderiv ℝ (D.dividedField T 0) p).toLinearMap mu ∧
      Module.End.HasEigenvalue (fderiv ℝ (D.dividedField T 0) p).toLinearMap lam := by
  intro p hp
  rcases (Set.mem_insert_iff.mp hp) with rfl | hp
  · rw [(D.dividedField_endpoint_jets T hT 0).1.2]
    refine ⟨-D.muMinus, D.lambdaMinus, neg_neg_of_pos D.muMinus_pos,
      D.lambdaMinus_pos, D.normal_minus, ?_⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr D.tangent_minus, D.curve_regular 0 (by norm_num)⟩
  · have hp' : p = D.pointPlus := Set.mem_singleton_iff.mp hp
    subst p
    rw [(D.dividedField_endpoint_jets T hT 0).2.2]
    refine ⟨-D.muPlus, D.lambdaPlus, neg_neg_of_pos D.muPlus_pos,
      D.lambdaPlus_pos, ?_, D.normal_plus⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr D.tangent_plus, D.curve_regular 1 (by norm_num)⟩

end Hilbert16.Melnikov.ConnectionData
