/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B158.NativeMinorant
public import Mathlib.Analysis.Matrix.Spectrum

/-! The native middle-passage geometric kernel has a positive-rate
spectral representation. No eigenvalue sign is assumed: any nondecaying
mode with a nonzero squared coefficient would violate the true exit budget. -/

@[expose] public section
namespace U12B158
open A62U12.Flow A62U12.Ideal A62U12.Path Matrix NormedSpace Set MeasureTheory
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section


variable {B : Type*} [Fintype B] [DecidableEq B]

theorem symmetric_exp_quadratic (S : Mat B) (hS : S.IsSymm) (v : B → ℝ) :
    ∃ a e : B → ℝ,
      (∀ i, 0 ≤ a i) ∧ ∀ t : ℝ, v ⬝ᵥ (propM S t *ᵥ v) = ∑ i, a i * Real.exp (e i * t) := by
  let h : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  let U := h.eigenvectorUnitary
  let W : Mat B := U
  let e := h.eigenvalues
  let a (i : B) : ℝ := ((Wᵀ *ᵥ v) i) ^ 2
  refine ⟨a, e, fun _ => sq_nonneg _, ?_⟩
  intro t
  have sd : S = W * diagonal e * star W := by
    have u := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at u
    exact u
  have dr : diagonal (fun i => t * e i) = t • diagonal e := by
    change diagonal (t • e) = _
    exact Matrix.diagonal_smul t e
  have shift : t • S = W * diagonal (fun i => t * e i) * star W := by
    rw [sd, dr, mul_smul_comm, smul_mul_assoc]
  have ex : propM S t = W * diagonal (fun i => Real.exp (e i * t)) * Wᵀ := by
    unfold propM
    rw [shift]
    have xx := Matrix.exp_units_conj (Unitary.toUnits U) (diagonal (fun i => t * e i))
    change
      exp (W * diagonal (fun i => t * e i) * star W) =
        W * exp (diagonal (fun i => t * e i)) * star W at xx
    rw [xx, Matrix.exp_diagonal]
    have starW : star W = Wᵀ := by ext i j; rfl
    rw [starW]
    have ee : (exp (fun i : B => t * e i) : B → ℝ) = (fun i => Real.exp (e i * t)) := by
      funext i
      rw [Real.exp_eq_exp_ℝ]
      have ev :=
        NormedSpace.map_exp (Pi.evalRingHom (fun _ : B => ℝ) i) (continuous_apply i)
          (fun i => t * e i)
      simpa only [Pi.evalRingHom_apply, mul_comm] using ev
    rw [ee]
  rw [ex, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ←
    Matrix.mulVec_transpose]
  change (Wᵀ *ᵥ v) ⬝ᵥ (diagonal (fun i => Real.exp (e i * t)) *ᵥ (Wᵀ *ᵥ v)) = _
  unfold dotProduct a
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

variable {E : Type*} [Fintype E] (P : Passage B E)

theorem effective_root_modes (w : B → ℝ) :
    ∃ a e : B→ℝ,(∀ i,0≤a i) ∧
      ∀ t : ℝ,rootDensity P w t=∑ i,a i*Real.exp (e i*t) := by
  obtain ⟨a,e,nn,eq⟩ := symmetric_exp_quadratic (killedRoot P) (killedRoot_symmetric P) w
  refine ⟨a,e,nn,fun t=>?_⟩
  rw [←eq,Matrix.dot_mulVec_eq_sum_sum]
  unfold rootDensity
  exact Finset.sum_comm

theorem native_positive_rate_minorant (g : B → E → ℝ) (gg : ∀ i j, g i j ∈ Icc 0 1)
    (w : B → ℝ) (w0 : ∀ i, 0 ≤ w i) (wle : ∀ i, w i ≤ pairedWeight P g i) :
    ∃ a lam : B→ℝ,(∀ i,0≤a i) ∧ (∀ i,0<lam i) ∧
      (∀ t : ℝ,rootDensity P w t=∑ i,a i*Real.exp (-lam i*t)) ∧
      ∀ t≥0,rootDensity P w t≤successDensity P g t := by
  obtain ⟨a,e,nn,eq⟩ := effective_root_modes P w
  have decr (i : B) (bad : 0≤e i) : a i=0 := by
    by_contra! non
    have p : 0<a i := lt_of_le_of_ne (nn i) (Ne.symm non)
    let T := ((∑ j,P.a j)+1)/a i
    have T0 : 0≤T := div_nonneg (add_nonneg (Finset.sum_nonneg fun j _=>P.a0 j) zero_le_one) p.le
    have hh (t : ℝ) (ht : t∈Icc 0 T) : a i≤successDensity P g t := by
      refine (le_mul_of_one_le_right (nn i) (Real.one_le_exp_iff.mpr
        (mul_nonneg bad ht.1))).trans ?_
      have le := Finset.single_le_sum (f:=fun j=>a j*Real.exp (e j*t))
        (fun j _=>mul_nonneg (nn j) (Real.exp_pos _).le) (Finset.mem_univ i)
      exact (le.trans_eq (eq t).symm).trans (root_density_domination P g
        (fun i j=>(gg ..).1) w w0 wle ht.1)
    have cc : Continuous (successDensity P g) :=
      continuous_iff_continuousAt.mpr fun t=>(success_derivative P g t).continuousAt
    have u := intervalIntegral.integral_mono_on (μ:=volume) T0
      (continuous_const.intervalIntegrable 0 T) (cc.intervalIntegrable 0 T) hh
    have lo := u.trans (finite_gate_budget P g gg T T0)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lo
    have eT : T*a i=(∑ j,P.a j)+1 := div_mul_cancel₀ _ p.ne'
    rw [eT] at lo
    linarith only [lo]
  let lam (i : B) := if e i<0 then -e i else 1
  refine ⟨a,lam,nn,fun i=>?_,fun t=>?_,fun t t0=>root_density_domination P g
    (fun i j=>(gg ..).1) w w0 wle t0⟩
  · unfold lam
    split
    · exact neg_pos.mpr (by assumption)
    · exact zero_lt_one
  · rw [eq]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases z : e i<0
    · simp [lam,z]
    · simp [decr i (le_of_not_gt z)]

end
end U12B158
