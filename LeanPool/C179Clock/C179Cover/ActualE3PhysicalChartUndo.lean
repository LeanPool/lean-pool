/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2AmbientNormalForm
public import LeanPool.C179Clock.C179Cover.ActualE3OrthogonalBlockLifts
public import LeanPool.C179Clock.C179Cover.ActualE3NativeDeckFaithfulness
public import LeanPool.C179Clock.C179Cover.ActualNativeLorentzRowsDet
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual E3 Physical Chart Undo. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem c179_E3_J_square : c179LorentzJ * c179LorentzJ = 1 := by
  change Matrix.diagonal (![1,-1,-1] : Fin 3 → ℝ) * Matrix.diagonal ![1,-1,-1] = 1
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 => (![1,-1,-1] : Fin 3 → ℝ) i * (![1,-1,-1] : Fin 3 → ℝ) i) =
      fun _ => (1 : ℝ) := by
    funext i
    fin_cases i <;> norm_num
  rw [h, Matrix.diagonal_one]

theorem c179_E3_native_inverse_is_star (g : PGL(2, ℝ)) :
    actualDeckMatrix g⁻¹ = c179LorentzJ * (actualDeckMatrix g)ᵀ * c179LorentzJ := by
  let M := actualDeckMatrix g
  let N := actualDeckMatrix g⁻¹
  have hNM : N*M=1 := by
    change actualDeckMatrix g⁻¹*actualDeckMatrix g=1
    rw [← actual_deck_mul,inv_mul_cancel,actual_deck_one]
  have hRow : M*c179LorentzJ*Mᵀ=c179LorentzJ := c179_actual_deck_row_lorentz_matrix g
  change N = c179LorentzJ*Mᵀ*c179LorentzJ
  symm
  calc
    _ = (N*M)*(c179LorentzJ*Mᵀ)*c179LorentzJ := by rw [hNM,one_mul]
    _ = N*(M*c179LorentzJ*Mᵀ)*c179LorentzJ := by simp only [mul_assoc]
    _ = N*c179LorentzJ*c179LorentzJ := by rw [hRow]
    _ = N := by rw [mul_assoc,c179_E3_J_square,mul_one]

private theorem c179_E3_native_transpose_label (j g : PGL(2, ℝ))
    (hj : actualDeckMatrix j = c179LorentzJ) :
    (actualDeckMatrix g)ᵀ = actualDeckMatrix (j*g⁻¹*j) := by
  calc
    _ = (c179LorentzJ*c179LorentzJ)*(actualDeckMatrix g)ᵀ*(c179LorentzJ*c179LorentzJ) := by
      rw [c179_E3_J_square,one_mul,mul_one]
    _ = c179LorentzJ*(c179LorentzJ*(actualDeckMatrix g)ᵀ*c179LorentzJ)*c179LorentzJ := by
      simp only [mul_assoc]
    _ = _ := by rw [← c179_E3_native_inverse_is_star,actual_deck_mul,actual_deck_mul,hj]

private theorem c179_E3_time_block_star_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    c179LorentzJ * (c179E2TimeBlock A)ᵀ * c179LorentzJ = (c179E2TimeBlock A)ᵀ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c179LorentzJ,c179E2TimeBlock,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.diagonal_apply,Matrix.transpose_apply,Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply]

private theorem c179_E3_block_transpose_is_inverse (q : PGL(2, ℝ))
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hq : actualDeckMatrix q = c179E2TimeBlock B) :
    (actualDeckMatrix q)ᵀ = actualDeckMatrix q⁻¹ := by
  have h := c179_E3_native_inverse_is_star q
  rw [hq,c179_E3_time_block_star_transpose] at h
  rw [hq]
  exact h.symm

private theorem c179_E3_inverse_fix_i (p : PGL(2, ℝ))
    (hp : p • UpperHalfPlane.I = UpperHalfPlane.I) :
    p⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I := by
  calc
    _ = p⁻¹ • (p • UpperHalfPlane.I) :=
      congrArg (fun x : ℍ => p⁻¹ • x) hp.symm
    _ = _ := inv_smul_smul p UpperHalfPlane.I

private theorem c179_E3_port_transfer (u v : ℍ) (p : PGL(2, ℝ))
    (hp : p • UpperHalfPlane.I = UpperHalfPlane.I) :
    (c179PhysicalPortPGL u * p * (c179PhysicalPortPGL v)⁻¹) • v = u := by
  let b := c179PhysicalPortPGL v
  have hV : b⁻¹ • v = UpperHalfPlane.I := by
    calc
      _ = b⁻¹ • (b • UpperHalfPlane.I) :=
        congrArg (fun x : ℍ => b⁻¹ • x) (c179_physical_port_PGL_smul_i v).symm
      _ = _ := inv_smul_smul b UpperHalfPlane.I
  change (c179PhysicalPortPGL u*p*b⁻¹) • v = u
  rw [mul_smul,mul_smul,hV,hp,c179_physical_port_PGL_smul_i]

private theorem c179_E3_undo_calibrated_deck
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix) (u v u' v' : ℍ) (g : PGL(2, ℝ)) :
    let a := c179PhysicalPortPGL u
    let b := c179PhysicalPortPGL v
    let c := c179PhysicalPortPGL u'
    let d := c179PhysicalPortPGL v'
    T (actualDeckMatrix g) = actualDeckMatrix a *
      c179E2CalibratedComparison T u v u' v' (actualDeckMatrix (c⁻¹*g*d)) *
      actualDeckMatrix b⁻¹ := by
  let a := c179PhysicalPortPGL u
  let b := c179PhysicalPortPGL v
  let c := c179PhysicalPortPGL u'
  let d := c179PhysicalPortPGL v'
  have hIn : actualDeckMatrix c * actualDeckMatrix (c⁻¹*g*d) *
      actualDeckMatrix d⁻¹ = actualDeckMatrix g := by
    rw [← actual_deck_mul,← actual_deck_mul]
    congr 1
    group
  have hA : actualDeckMatrix a*actualDeckMatrix a⁻¹=1 := by
    rw [← actual_deck_mul,mul_inv_cancel,actual_deck_one]
  have hB : actualDeckMatrix b*actualDeckMatrix b⁻¹=1 := by
    rw [← actual_deck_mul,mul_inv_cancel,actual_deck_one]
  change T (actualDeckMatrix g) = actualDeckMatrix a *
    c179E2CalibratedComparison T u v u' v' (actualDeckMatrix (c⁻¹*g*d)) *
    actualDeckMatrix b⁻¹
  rw [c179_E2_calibrated_at_matrix]
  change T (actualDeckMatrix g) = actualDeckMatrix a *
    (actualDeckMatrix a⁻¹ *
      T (actualDeckMatrix c*actualDeckMatrix (c⁻¹*g*d)*actualDeckMatrix d⁻¹) *
      actualDeckMatrix b) * actualDeckMatrix b⁻¹
  rw [hIn]
  symm
  calc
    _ = (actualDeckMatrix a*actualDeckMatrix a⁻¹)*T (actualDeckMatrix g)*
        (actualDeckMatrix b*actualDeckMatrix b⁻¹) := by simp only [mul_assoc]
    _ = _ := by rw [hA,hB,one_mul,mul_one]

/-- Chart undo at the exact original four ports. The C₀ factor is one actual host label;
the flipped branch uses the actual inverse, not the ordinary transpose of a general X. -/
theorem c179_E3_original_anchored_deck_and_ports
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D) (t : Λ)
    (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hScalar : ∀ X : CoverMatrix, coverScalar u v (T X) = coverScalar u' (t • v₀) X)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ A₀ B₀ : PGL(2, ℝ), ∃ C₀ : Γ, A₀*B₀=(C₀:PGL(2, ℝ)) ∧
      ((A₀ • u' = u ∧ B₀ • v = t • v₀ ∧ A₀ • (t • v₀) = (C₀:PGL(2, ℝ)) • v ∧
        ∀ g : PGL(2, ℝ), T (actualDeckMatrix g) = actualDeckMatrix (A₀*g*A₀⁻¹*(C₀:PGL(2, ℝ)))) ∨
       (A₀ • (t • v₀) = u ∧ B₀ • v = u' ∧ A₀ • u' = (C₀:PGL(2, ℝ)) • v ∧
        ∀ g : PGL(2, ℝ), T (actualDeckMatrix g) =
          actualDeckMatrix (A₀*g⁻¹*A₀⁻¹*(C₀:PGL(2, ℝ))))) := by
  let z : ℍ := t • v₀
  let a := c179PhysicalPortPGL u
  let b := c179PhysicalPortPGL v
  let c := c179PhysicalPortPGL u'
  let d := c179PhysicalPortPGL z
  let L := c179E2CalibratedComparison T u v u' z
  have hIdentity : (1 : Λ) ∈ wordBall (alphabet Λ v₀ D) 85 := by
    refine ⟨[], ?_, ?_, ?_⟩ <;> simp
  obtain ⟨C₀,_,hTOne'⟩ := hMatch 1 hIdentity
  have hTOne : T (1 : CoverMatrix) = actualDeckMatrix (C₀:PGL(2, ℝ)) := by
    simpa only [Subgroup.coe_one,actual_deck_one] using hTOne'
  have hCal := c179_original_E2_calibrated_positive_comparison Γ Λ u v u' v₀
    hΛ h0 t T hScalar hMatch
  obtain ⟨P,Q,hPOr,hQOr,hForm⟩ := c179_E2_original_ambient_normal_form L hCal.1 hCal.2
  obtain ⟨p,hpI,hp⟩ := c179_E3_native_orthogonal_block_lift P hPOr
  obtain ⟨q,hqI,hq⟩ := c179_E3_native_orthogonal_block_lift Q hQOr
  have hp' : actualDeckMatrix p = c179E2TimeBlock P := hp
  have hq' : actualDeckMatrix q = c179E2TimeBlock Q := hq
  have hqT := c179_E3_block_transpose_is_inverse q Q hq'
  have hqI' := c179_E3_inverse_fix_i q hqI
  have hUndo (g : PGL(2, ℝ)) : T (actualDeckMatrix g) =
      actualDeckMatrix a * L (actualDeckMatrix (c⁻¹*g*d)) * actualDeckMatrix b⁻¹ :=
    c179_E3_undo_calibrated_deck T u v u' z g
  rcases hForm with hDirect | hSwap
  · let A₀ := a*p*c⁻¹
    let B₀ := d*q⁻¹*b⁻¹
    have hPortA : A₀ • u' = u := c179_E3_port_transfer u u' p hpI
    have hPortB : B₀ • v = z := c179_E3_port_transfer z v q⁻¹ hqI'
    have hFactor (g : PGL(2, ℝ)) :
        T (actualDeckMatrix g) = actualDeckMatrix (A₀*g*B₀) := by
      rw [hUndo g,hDirect,← hp',← hq',hqT]
      simp only [← actual_deck_mul]
      congr 1
      dsimp only [A₀,B₀]
      group
    have hAB : A₀*B₀=(C₀:PGL(2, ℝ)) := by
      have hOne : T (1 : CoverMatrix) = actualDeckMatrix (A₀*B₀) := by
        simpa only [actual_deck_one,mul_one] using hFactor 1
      exact c179_E3_original_deck_injective (hOne.symm.trans hTOne)
    have hB : B₀=A₀⁻¹*(C₀:PGL(2, ℝ)) := by
      calc
        B₀ = A₀⁻¹*(A₀*B₀) := by group
        _ = _ := by rw [hAB]
    refine ⟨A₀,B₀,C₀,hAB,Or.inl ⟨hPortA,hPortB,?_,?_⟩⟩
    · change A₀ • z = (C₀ : PGL(2, ℝ)) • v
      rw [← hPortB,← mul_smul,hAB]
    · intro g
      simpa only [hB,mul_assoc] using hFactor g
  · obtain ⟨j,hjI,hj⟩ := c179_E3_native_J_lift
    have hj' : actualDeckMatrix j = c179LorentzJ := hj
    let A₀ := a*(p*j)*d⁻¹
    let B₀ := c*(j*q⁻¹)*b⁻¹
    have hpjI : (p*j) • UpperHalfPlane.I = UpperHalfPlane.I := by rw [mul_smul,hjI,hpI]
    have hjqI : (j*q⁻¹) • UpperHalfPlane.I = UpperHalfPlane.I := by rw [mul_smul,hqI',hjI]
    have hPortA : A₀ • z = u := c179_E3_port_transfer u z (p*j) hpjI
    have hPortB : B₀ • v = u' := c179_E3_port_transfer u' v (j*q⁻¹) hjqI
    have hFactor (g : PGL(2, ℝ)) :
        T (actualDeckMatrix g) = actualDeckMatrix (A₀*g⁻¹*B₀) := by
      rw [hUndo g,hSwap,← hp',← hq',hqT,c179_E3_native_transpose_label j _ hj']
      simp only [← actual_deck_mul]
      congr 1
      dsimp only [A₀,B₀]
      group
    have hAB : A₀*B₀=(C₀:PGL(2, ℝ)) := by
      have hOne : T (1 : CoverMatrix) = actualDeckMatrix (A₀*B₀) := by
        simpa only [actual_deck_one,inv_one,mul_one] using hFactor 1
      exact c179_E3_original_deck_injective (hOne.symm.trans hTOne)
    have hB : B₀=A₀⁻¹*(C₀:PGL(2, ℝ)) := by
      calc
        B₀ = A₀⁻¹*(A₀*B₀) := by group
        _ = _ := by rw [hAB]
    refine ⟨A₀,B₀,C₀,hAB,Or.inr ⟨hPortA,hPortB,?_,?_⟩⟩
    · rw [← hPortB,← mul_smul,hAB]
    · intro g
      simpa only [hB,mul_assoc] using hFactor g

end
end C179Cover
