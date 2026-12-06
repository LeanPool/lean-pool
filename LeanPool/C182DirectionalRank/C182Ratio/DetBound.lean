/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Aperture.Minors
public import LeanPool.C182DirectionalRank.C182Aperture.Common
public import LeanPool.C182DirectionalRank.C182Normalized.Actual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Det Bound -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module RCLike ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate ComplexOrder Matrix
namespace C182Ratio

open U22V C182TriadOp C182Aperture

section FiniteGap

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Orthogonal aperture compression bounds all eigenvalues by the square
operator norm of the actual synthesis, including any zero eigenvalues. -/
theorem apertureGram_eigen_le {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Y : F →L[ℂ] H) (v : I → F) (hv : Orthonormal ℂ v) (i : I) :
    (Matrix.posSemidef_gram ℂ (Y ∘ v)).isHermitian.eigenvalues i ≤ ‖Y‖^2 := by
  let G := Matrix.gram ℂ (Y ∘ v)
  let hG := (Matrix.posSemidef_gram ℂ (Y ∘ v)).isHermitian
  let r := hG.eigenvectorBasis i
  let w : F := ∑ j : I, (r j) • v j
  have hr : ‖r‖ = 1 := hG.eigenvectorBasis.orthonormal.norm_eq_one i
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ]
    change RCLike.re ⟪∑ j, r j • v j, ∑ j, r j • v j⟫_ℂ = 1
    rw [hv.inner_sum]
    have he : ‖r‖ ^ 2 = RCLike.re ⟪r,r⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) r
    rw [hr,one_pow] at he
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,starRingEnd_apply,
        mul_comm] using he.symm
  have hgram : dotProduct (star ⇑r) (G *ᵥ ⇑r) = ⟪Y w,Y w⟫_ℂ := by
    dsimp only [G,w,dotProduct,Matrix.mulVec]
    simp only [Matrix.gram_apply,Function.comp_apply,Pi.star_apply, map_sum,map_smul,
      sum_inner,inner_smul_left,inner_sum,inner_smul_right]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [starRingEnd_apply]
    ring
  change hG.eigenvalues i ≤ _
  rw [hG.eigenvalues_eq i,hgram,← @norm_sq_eq_re_inner ℂ]
  calc
    _ ≤ (‖Y‖ * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm w) 2
    _ = _ := by rw [mul_pow,hw,mul_one]

theorem det_one_sub_eq_product (G : Matrix I I ℂ) (hG : G.IsHermitian) :
    (1-G).det = ((∏ i, (1-hG.eigenvalues i) : ℝ) : ℂ) := by
  have h := congrArg (Polynomial.eval (1:ℂ)) hG.charpoly_eq
  rw [Matrix.eval_charpoly] at h
  simp only [map_one,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C] at h
  rw [h,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ => by simp

theorem log_deficiency_lower {x q : ℝ} (hx : 0 ≤ x) (hxq : x ≤ q) (hq : q < 1) :
    -x / (1-q) ≤ Real.log (1-x) := by
  have hpos : 0 < 1-x := sub_pos.mpr (hxq.trans_lt hq)
  have hden : 0 < 1-q := sub_pos.mpr hq
  have hi : -(x / (1-x)) = 1-(1-x)⁻¹ := by field_simp; ring
  have hfrac : x / (1-x) ≤ x / (1-q) :=
    div_le_div_of_nonneg_left hx hden (sub_le_sub_left hxq _)
  have hh := Real.one_sub_inv_le_log_of_pos hpos
  rw [← hi] at hh
  exact (by rw [neg_div]; exact neg_le_neg hfrac : -x/(1-q) ≤ -(x/(1-x))).trans hh

/-- Genuine finite spectral lower bound, keeping the exact trace rather than
a determinant minimum raised to the growing rank. -/
theorem finite_det_lower (G : Matrix I I ℂ) (hG : G.PosSemidef)
    (q T : ℝ) (hq : q < 1)
    (he : ∀ i, hG.isHermitian.eigenvalues i ≤ q)
    (hT : G.trace.re ≤ T) :
    Real.exp (-T / (1-q)) ≤ (1-G).det.re := by
  let ev := hG.isHermitian.eigenvalues
  have hp (i : I) : 0 < 1-ev i := sub_pos.mpr ((he i).trans_lt hq)
  have ht : ∑ i, ev i ≤ T := by
    have e : G.trace = ∑ i, ((ev i : ℝ) : ℂ) := hG.isHermitian.trace_eq_sum_eigenvalues
    rw [e,Complex.re_sum] at hT
    exact hT
  rw [det_one_sub_eq_product G hG.isHermitian,Complex.ofReal_re]
  rw [← Real.le_log_iff_exp_le (Finset.prod_pos (fun i _ => hp i))]
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  calc
    _ ≤ -(∑ i, ev i)/(1-q) := div_le_div_of_nonneg_right (neg_le_neg ht) (by linarith)
    _ = ∑ i, -(ev i)/(1-q) := by rw [← Finset.sum_div,Finset.sum_neg_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      log_deficiency_lower (hG.eigenvalues_nonneg i) (he i) hq

end FiniteGap

end C182Ratio
