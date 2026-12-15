/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionFieldSmooth

/-!
# Fixed endpoint linearization after positive time division

Source: §2.3, lines 232–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
The perturbations vanish to first order, so the divided family has the same complete
first jet at either saddle for every parameter. Reversing time at the outgoing end
puts the reference tangent in the stable coordinate in both cases.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
open Hilbert16Target (Plane)
variable {I : Type*} [Fintype I]

/-- Positive time division is jointly smooth and preserves the complete first jet
at either endpoint. Source: §2.3, lines 232–243. Expand the divided field as X0 plus
the inverse time factor times the perturbation sum. The sum and its derivative
vanish at the endpoint, so the product rule kills both additional terms. -/
theorem dividedField_endpoint_jet (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (stable : Bool) :
    let p := if stable then D.pointPlus else D.pointMinus
    ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ D.dividedField T z.1 z.2)
      (univ ×ˢ D.domain) ∧
    p ∈ D.domain ∧ ∀ q : I → ℝ,
      D.dividedField T q p = 0 ∧ fderiv ℝ (D.dividedField T q) p = fderiv ℝ D.X0 p := by
  classical
  let p := if stable then D.pointPlus else D.pointMinus
  have hpos (z : Plane) (hz : z ∈ D.domain) : 0 < D.timeFactor T z := by
    dsimp [timeFactor]
    have := mul_nonneg hT (D.Z_nonneg z hz)
    linarith
  have hp : p ∈ D.domain := by
    cases stable <;> exact D.curve_mem_domain _ (D.interval_subset_arcDomain (by constructor
      <;> norm_num))
  have hXp : D.X0 p = 0 := by cases stable <;> first | exact D.X0_minus | exact D.X0_plus
  have hYp (b : I) : D.Y b p = 0 := by
    cases stable <;> first | exact D.Y_minus b | exact D.Y_plus b
  have hdYp (b : I) : fderiv ℝ (D.Y b) p = 0 := by
    cases stable <;> first | exact D.Y_deriv_minus b | exact D.Y_deriv_plus b
  have hZ : ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ D.timeFactor T z.2)
      (univ ×ˢ D.domain) :=
    contDiffOn_const.add (contDiffOn_const.mul
      (D.Z_smooth.comp contDiffOn_snd (fun _ hz ↦ hz.2)))
  refine ⟨(hZ.inv (fun z hz ↦ (hpos z.2 hz.2).ne')).smul
    (D.field_joint_smooth T univ), hp, ?_⟩
  intro q
  change D.dividedField T q p = 0 ∧ _
  have hsum : HasFDerivAt (fun z ↦ ∑ b, q b • D.Y b z) (0 : Plane →L[ℝ] Plane) p := by
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ ↦
      (((D.Y_smooth b).contDiffAt (D.domain_open.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt.const_smul (q b))
    simpa only [hdYp, smul_zero, Finset.sum_const_zero, Pi.smul_apply] using hs
  have htime : DifferentiableAt ℝ (fun z ↦ (D.timeFactor T z)⁻¹) p :=
    (((contDiffOn_const.add (contDiffOn_const.mul D.Z_smooth)).inv
      (fun z hz ↦ (hpos z hz).ne')).contDiffAt
        (D.domain_open.mem_nhds hp)).differentiableAt (by simp)
  have hprod := htime.hasFDerivAt.smul hsum
  have hprod0 : HasFDerivAt
      (fun z ↦ (D.timeFactor T z)⁻¹ • ∑ b, q b • D.Y b z)
      (0 : Plane →L[ℝ] Plane) p := by
    simpa [hYp] using hprod
  have heq : D.dividedField T q =ᶠ[𝓝 p]
      (fun z ↦ D.X0 z + (D.timeFactor T z)⁻¹ • ∑ b, q b • D.Y b z) := by
    filter_upwards [D.domain_open.mem_nhds hp] with z hz
    simp [dividedField, field, smul_add, smul_smul, (hpos z hz).ne']
  have hd := (((D.X0_smooth.contDiffAt (D.domain_open.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.add hprod0).congr_of_eventuallyEq heq
  exact ⟨by simp [dividedField, field, hXp, hYp], by simpa using hd.fderiv⟩

/-- A single constant frame diagonalizes every divided endpoint jet. The forward
stable field is used at the incoming endpoint and the reversed field at the outgoing
endpoint. Source: §2.3, lines 232–249; fixed-jet preparation for endpoint graphs.

Proof: the tangent eigenvector is nonzero by regularity of the closed arc. Choose
an opposite eigenvector from the supplied eigenvalue. Eigenvectors for distinct
real eigenvalues are independent and form a basis of the plane. The divided jet
identity makes this basis independent of the perturbation parameter. -/
theorem endpoint_constant_frame (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (stable : Bool) :
    let p := if stable then D.pointPlus else D.pointMinus
    let ε : ℝ := if stable then 1 else -1
    ∃ (mu lam : ℝ) (L : (ℝ × ℝ) ≃L[ℝ] Plane),
      0 < mu ∧ 0 < lam ∧ p ∈ D.domain ∧
      ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ ε • D.dividedField T z.1 z.2)
        (univ ×ˢ D.domain) ∧
      (∀ q : I → ℝ, ε • D.dividedField T q p = 0) ∧
      ∀ (q : I → ℝ) (z : ℝ × ℝ),
        fderiv ℝ (fun x ↦ ε • D.dividedField T q x) p (L z) =
          L (-mu * z.1, lam * z.2) := by
  classical
  let p := if stable then D.pointPlus else D.pointMinus
  let ε : ℝ := if stable then 1 else -1
  obtain ⟨hsmooth, hp, hjet⟩ := D.dividedField_endpoint_jet T hT stable
  change p ∈ D.domain at hp
  have hspec : ∃ (mu lam : ℝ) (s u : Plane),
      0 < mu ∧ 0 < lam ∧ s ≠ 0 ∧ u ≠ 0 ∧
      ε • fderiv ℝ D.X0 p s = (-mu) • s ∧
      ε • fderiv ℝ D.X0 p u = lam • u := by
    cases stable
    · obtain ⟨u, hu, hu0⟩ := D.normal_minus.exists_hasEigenvector
      have heu := Module.End.mem_eigenspace_iff.mp hu
      change fderiv ℝ D.X0 (D.curve 0) u = (-D.muMinus) • u at heu
      refine ⟨D.lambdaMinus, D.muMinus, deriv D.curve 0, u,
        D.lambdaMinus_pos, D.muMinus_pos, D.curve_regular 0 (by constructor <;> norm_num),
        hu0, ?_, ?_⟩
      · simp [ε, p, pointMinus, D.tangent_minus]
      · change (-1 : ℝ) • fderiv ℝ D.X0 (D.curve 0) u = D.muMinus • u
        rw [heu]
        simp
    · obtain ⟨u, hu, hu0⟩ := D.normal_plus.exists_hasEigenvector
      refine ⟨D.muPlus, D.lambdaPlus, deriv D.curve 1, u,
        D.muPlus_pos, D.lambdaPlus_pos, D.curve_regular 1 (by constructor <;> norm_num),
        hu0, ?_, ?_⟩
      · simpa [ε, p, pointPlus] using D.tangent_plus
      · simpa [ε, p, pointPlus] using Module.End.mem_eigenspace_iff.mp hu
  obtain ⟨mu, lam, s, u, hmu, hlam, hs, hu, hes, heu⟩ := hspec
  let A : Plane →L[ℝ] Plane := ε • fderiv ℝ D.X0 p
  let rates : Fin 2 → ℝ := ![-mu, lam]
  let vectors : Fin 2 → Plane := ![s, u]
  have hind : LinearIndependent ℝ vectors := by
    apply Module.End.eigenvectors_linearIndependent' A.toLinearMap rates
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [rates] <;> linarith
    · intro i
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hes, hs⟩
      · exact ⟨Module.End.mem_eigenspace_iff.mpr heu, hu⟩
  let basis := basisOfPiSpaceOfLinearIndependent hind
  let L : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    basis.equivFun.symm.toContinuousLinearEquiv
  have hL (z : ℝ × ℝ) : L z = z.1 • s + z.2 • u := by
    simp [L, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, basis, vectors]
  refine ⟨mu, lam, L, hmu, hlam, hp, hsmooth.const_smul ε,
    fun q ↦ by simp only [(hjet q).1, smul_zero], ?_⟩
  intro q z
  have hd : DifferentiableAt ℝ (D.dividedField T q) p :=
    ((hsmooth.contDiffAt ((isOpen_univ.prod D.domain_open).mem_nhds
      ⟨mem_univ q, hp⟩)).comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  rw [fderiv_fun_const_smul hd, (hjet q).2]
  change A (L z) = L (-mu * z.1, lam * z.2)
  rw [hL, map_add, map_smul, map_smul, show A s = (-mu) • s from hes,
    show A u = lam • u from heu, hL]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

end Hilbert16.Melnikov.ConnectionData
