/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularTwoState

/-! # Actual negative three-sample endpoint forces the real 2×2 C.3 signs -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset Polynomial
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.MovingC3
open C153.RegularTwoState C153.ExpSpectralMapping

/-- Reality of the reduced generator entries in complex coordinates. -/
def RealMatEntries (G : Mat) : Prop := ∀ i j, (G i j).im = 0
/-- Reality of the preparation or observation vector in complex coordinates. -/
def RealVecEntries (v : Vec) : Prop := ∀ i, (v i).im = 0
/-- The quarter-trace-square minus determinant discriminant of the reduced matrix. -/
def discriminant (G : Mat) : ℂ := G.trace^2/4-G.det
/-- The second generator moment minus the square of the first with the actual readout. -/
def zeroSampleVariance (c w : Vec) (G : Mat) : ℂ := observe c w (G^2)-(observe c w G)^2

theorem observe_one_eq (c w : Vec) : observe c w (1:Mat) = c ⬝ᵥ w := by
  simp [observe]

theorem real_trace (G : Mat) (hG : RealMatEntries G) : G.trace.im = 0 := by
  unfold RealMatEntries at hG
  simp [Matrix.trace,Fin.sum_univ_two,Complex.add_im,hG]

theorem real_determinant (G : Mat) (hG : RealMatEntries G) : G.det.im = 0 := by
  unfold RealMatEntries at hG
  simp [Matrix.det_fin_two,Complex.sub_im,Complex.mul_im,hG]

theorem real_discriminant (G : Mat) (hG : RealMatEntries G) : (discriminant G).im = 0 := by
  simp [discriminant,pow_two,Complex.sub_im,Complex.div_ofNat_im,Complex.mul_im,real_trace G hG,
    real_determinant G hG]

theorem real_observation (c w : Vec) (G : Mat) (hc : RealVecEntries c)
    (hw : RealVecEntries w) (hG : RealMatEntries G) : (observe c w G).im = 0 := by
  unfold RealMatEntries at hG
  unfold RealVecEntries at hc hw
  simp [observe,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two,Complex.add_im,
    Complex.mul_im,hG,hc,hw]

theorem discriminant_by_entries (G : Mat) :
    discriminant G = (G 0 0-G 1 1)^2/4+G 0 1*G 1 0 := by
  simp only [discriminant,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
  ring

/-- A negative exponential eigenvalue of a real 2×2 generator already
forces negative discriminant. This reads the parity limit directly;
it does not guess a real logarithm or postulate its limiting roots. -/
theorem negative_exp_eigen_discriminant (G : Mat) (hG : RealMatEntries G) (p : ℂ)
    (hp : p.re < 0) (hdet : (Matrix.scalar (Fin 2) p - NormedSpace.exp G).det = 0) :
    (discriminant G).re < 0 := by
  have hr : (NormedSpace.exp G).charpoly.IsRoot p := by
    rw [Polynomial.IsRoot,Matrix.eval_charpoly]
    exact hdet
  obtain ⟨lam,hlam,hExp⟩ := matrix_exp_root_lifts G p
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hr)
  have hlamim : lam.im ≠ 0 := by
    intro hi
    have hlamreal : lam = (lam.re : ℂ) := Complex.ext rfl
      (by simpa only [Complex.ofReal_im] using hi)
    rw [← hExp, hlamreal, ← Complex.ofReal_exp, Complex.ofReal_re] at hp
    exact (not_lt_of_ge (Real.exp_pos _).le) hp
  have hrlam := (Polynomial.mem_roots (Matrix.charpoly_monic G).ne_zero).1 hlam
  have hquad : lam^2-G.trace*lam+G.det = 0 := by
    simpa [Polynomial.IsRoot,Matrix.charpoly_fin_two] using hrlam
  let y := lam-G.trace/2
  have he : y^2 = discriminant G := by
    unfold y discriminant
    linear_combination hquad
  have hyim : y.im = lam.im := by
    simp [y,Complex.sub_im,Complex.div_ofNat_im,real_trace G hG]
  have hi := congrArg Complex.im he
  simp only [pow_two,Complex.mul_im,real_discriminant G hG] at hi
  have hmul : (2*y.re)*y.im = 0 := by linarith
  have hyne : y.im ≠ 0 := hyim.symm ▸ hlamim
  have hre : y.re = 0 := by
    have h0 := (mul_eq_zero.mp hmul).resolve_right hyne
    linarith
  have hR := congrArg Complex.re he
  simp only [pow_two,Complex.mul_re,hre,mul_zero,zero_sub] at hR
  rw [← hR]
  nlinarith [sq_pos_of_ne_zero hyne]

theorem negative_discriminant_offdiag (G : Mat) (hG : RealMatEntries G)
    (hΔ : (discriminant G).re < 0) : G 0 1 ≠ 0 := by
  intro h
  rw [discriminant_by_entries,h,zero_mul,add_zero] at hΔ
  unfold RealMatEntries at hG
  simp only [Complex.div_ofNat_re,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,hG,sub_self,
    mul_zero,sub_zero] at hΔ
  nlinarith [sq_nonneg ((G 0 0).re-(G 1 1).re)]

theorem variance_formula (c w : Vec) (G : Mat) (hcw : c ⬝ᵥ w = 1) :
    zeroSampleVariance c w G = discriminant G-(observe c w G-G.trace/2)^2 := by
  have h := congrArg (observe c w) (quadratic_cayley_hamilton G)
  simp only [observe_add,observe_sub,observe_smul,observe_zero,observe_one_eq,hcw,mul_one] at h
  unfold zeroSampleVariance discriminant
  linear_combination h

theorem variance_negative_of_negative_discriminant (c w : Vec) (G : Mat)
    (hc : RealVecEntries c) (hw : RealVecEntries w) (hG : RealMatEntries G)
    (hcw : c ⬝ᵥ w = 1) (hΔ : (discriminant G).re < 0) :
    (zeroSampleVariance c w G).re < 0 := by
  rw [variance_formula c w G hcw,Complex.sub_re]
  have hn : 0 ≤ ((observe c w G-G.trace/2)^2).re := by
    simp only [pow_two,Complex.mul_re,Complex.sub_im,Complex.div_ofNat_im,
      real_trace G hG,real_observation c w G hc hw hG,zero_div,sub_zero,mul_zero]
    exact mul_self_nonneg _
  linarith

/-- Recover cw=1 and the strict parity variance from genuine samples,
using only the exact n=0,1 recurrences and the natural real generator. -/
theorem parity_from_samples (c w : Vec) (G : Mat)
    (hc : RealVecEntries c) (hw : RealVecEntries w) (hG : RealMatEntries G)
    (h₂ : sample c w G 2 = (sample c w G 1) ^ 2)
    (h₃ : sample c w G 3 = (sample c w G 1) ^ 3)
    (hp : (sample c w G 1).re < 0) :
    c ⬝ᵥ w = 1 ∧ G 0 1 ≠ 0 ∧ (zeroSampleVariance c w G).re < 0 := by
  have hn : sample c w G 1 ≠ 0 := by
    intro hzero
    rw [hzero,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hdet := (mul_eq_zero.mp (sample_determinant_product c w G h₂ h₃)).resolve_left hn
  have hcw := observation_entrance_one_of_determinant c w G h₂ hdet
  have hΔ := negative_exp_eigen_discriminant G hG _ hp hdet
  exact ⟨hcw,negative_discriminant_offdiag G hG hΔ,
    variance_negative_of_negative_discriminant c w G hc hw hG hcw hΔ⟩

end C153.MovingC3
