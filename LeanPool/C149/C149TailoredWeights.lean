/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RankSharpPlanes
public import LeanPool.C149.C149GeneralQubitContactGeometry

/-! Integer multiplicities for a literal finite condition-bounded helper.
Product blocks are two-dimensional tracial blocks.  Their eigenvalues are
half their block weights, explaining the factor two relative to Appendix B. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder BigOperators
namespace C149.TailoredWeights
open C003B.BlockGap C149.DRE44OnePlane C149.GeneralQubitFrameGeometry

/-- Rational density produces positive integer block counts with the actual
product eigenvalue between the contact block's two eigenvalues. -/
theorem exists_multiplicities (p q theta : ℝ) (hq : 0 < q) (hqp : q < p)
    (ht0 : 0 < theta) (ht1 : theta < 1) :
    ∃ M L : ℕ, 0<M ∧ 0<L ∧
      theta*q/(M:ℝ) ≤ (1-theta)/(2*(L:ℝ)) ∧
      (1-theta)/(2*(L:ℝ)) ≤ theta*p/(M:ℝ) := by
  have hd : 0<1-theta := by linarith
  let x := 2*theta*q/(1-theta)
  let y := 2*theta*p/(1-theta)
  have hx : 0<x := by dsimp [x]; positivity
  have hxy : x<y := by
    dsimp [x,y]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hqp (by positivity)) hd
  obtain ⟨L,hL⟩ := exists_nat_gt (y-x)⁻¹
  have hLp : (0:ℝ)<L := lt_trans (inv_pos.mpr (sub_pos.mpr hxy)) hL
  obtain ⟨z,hxz,hzy⟩ := exists_div_btwn hxy hL
  have hzp : (0:ℝ)<z := (div_pos_iff_of_pos_right hLp).mp (hx.trans hxz)
  have hz : 0<z := by exact_mod_cast hzp
  let M := z.toNat
  have hMp : 0<M := by omega
  have hMc : (M:ℝ)=(z:ℝ) := by dsimp [M]; exact_mod_cast Int.toNat_of_nonneg hz.le
  refine ⟨M,L,hMp,by exact_mod_cast hLp,?_,?_⟩
  · rw [←hMc] at hxz
    have hcross : 2*theta*q*(L:ℝ)<(M:ℝ)*(1-theta) := by
      dsimp [x] at hxz
      exact (div_lt_div_iff₀ hd hLp).mp hxz
    have hMr : (0:ℝ)<M := by exact_mod_cast hMp
    apply (div_le_div_iff₀ hMr (by positivity : 0<2*(L:ℝ))).mpr
    nlinarith
  · rw [←hMc] at hzy
    have hcross : (M:ℝ)*(1-theta)<2*theta*p*(L:ℝ) := by
      dsimp [y] at hzy
      exact (div_lt_div_iff₀ hLp hd).mp hzy
    have hMr : (0:ℝ)<M := by exact_mod_cast hMp
    apply (div_le_div_iff₀ (by positivity : 0<2*(L:ℝ)) hMr).mpr
    nlinarith

/-- Real diagonal matrices make both spectral bounds literal Loewner bounds. -/
theorem diagonal_interval {H : Type*} [DecidableEq H]
    (v : H → ℝ) (lo hi : ℝ) (hlo : ∀ i, lo ≤ v i) (hhi : ∀ i, v i ≤ hi) :
    lo • (1 : Matrix H H ℂ) ≤ diagonal (fun i => (v i:ℂ)) ∧
      diagonal (fun i => (v i:ℂ)) ≤ hi • (1 : Matrix H H ℂ) := by
  constructor
  · apply Matrix.le_iff.mpr
    have he : diagonal (fun i => (v i:ℂ))-lo • (1 : Matrix H H ℂ)=
        diagonal (fun i => ((v i-lo:ℝ):ℂ)) := by
      ext i j; by_cases h : i=j <;> simp [h]
    rw [he]
    exact Matrix.PosSemidef.diagonal
      (fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hlo i), by simp⟩)
  · apply Matrix.le_iff.mpr
    have he : hi • (1 : Matrix H H ℂ)-diagonal (fun i => (v i:ℂ))=
        diagonal (fun i => ((hi-v i:ℝ):ℂ)) := by
      ext i j; by_cases h : i=j <;> simp [h]
    rw [he]
    exact Matrix.PosSemidef.diagonal
      (fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hhi i), by simp⟩)

lemma tau_interval (p q : ℝ) (hqp : q ≤ p) :
    q • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ tau p q ∧
      tau p q ≤ p • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [tau_diagonal]
  simpa only [apply_ite,Complex.ofReal_zero] using
    diagonal_interval (fun i : Fin 2 => if i=0 then p else q) q p
      (fun i => by split_ifs <;> simp_all)
      (fun i => by split_ifs <;> simp_all)

end C149.TailoredWeights
