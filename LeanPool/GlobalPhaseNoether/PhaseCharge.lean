module

public import LeanPool.GlobalPhaseNoether.Definitions

/-! Real phase pairings for the finite complex state. -/

@[expose] public section

namespace LeanNoether

open BigOperators

variable {I : Type}

/-! The common complex phase has a real antisymmetric pairing.  The explicit
real/imaginary form avoids identifying this observable with a Dirac density. -/

def phasePair [Fintype I] (x y : I → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).im - (x i).im * (y i).re)

theorem phasePair_swap [Fintype I] (x y : I → ℂ) :
    phasePair y x = -phasePair x y := by
  unfold phasePair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem phasePair_self [Fintype I] (x : I → ℂ) : phasePair x x = 0 := by
  unfold phasePair
  apply Finset.sum_eq_zero
  intro i hi
  ring

theorem phasePair_add_left [Fintype I] (x y z : I → ℂ) :
    phasePair (x + y) z = phasePair x z + phasePair y z := by
  unfold phasePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

theorem phasePair_add_right [Fintype I] (x y z : I → ℂ) :
    phasePair x (y + z) = phasePair x y + phasePair x z := by
  unfold phasePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

theorem phasePair_smul_left [Fintype I] (a : ℝ) (x y : I → ℂ) :
    phasePair (a • x) y = a * phasePair x y := by
  unfold phasePair
  calc
    (∑ i, (((a • x) i).re * (y i).im - ((a • x) i).im * (y i).re)) =
        ∑ i, a * ((x i).re * (y i).im - (x i).im * (y i).re) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Pi.smul_apply, Complex.mul_re, Complex.mul_im]
      ring
    _ = a * ∑ i, ((x i).re * (y i).im - (x i).im * (y i).re) := by
      rw [Finset.mul_sum]

theorem phasePair_smul_right [Fintype I] (a : ℝ) (x y : I → ℂ) :
    phasePair x (a • y) = a * phasePair x y := by
  rw [phasePair_swap, phasePair_smul_left, phasePair_swap]
  ring

def materialCharge [Fintype I] (x xDot : I → ℂ) : ℝ :=
  phasePair x xDot

def phaseCurrent [Fintype I] (weight : ℝ) (x y : I → ℂ) : ℝ :=
  weight * phasePair x y

theorem phaseCurrent_swap [Fintype I] (weight : ℝ) (x y : I → ℂ) :
    phaseCurrent weight y x = -phaseCurrent weight x y := by
  unfold phaseCurrent
  rw [phasePair_swap]
  ring

theorem materialCharge_common_real_scale [Fintype I] (a : ℝ)
    (x xDot : I → ℂ) :
    materialCharge (a • x) (a • xDot) = a ^ 2 * materialCharge x xDot := by
  unfold materialCharge
  rw [phasePair_smul_left, phasePair_smul_right]
  ring

theorem phaseCurrent_zero_of_real_aligned [Fintype I]
    (weight : ℝ) (a b : I → ℝ) :
    phaseCurrent weight (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) = 0 := by
  unfold phaseCurrent phasePair
  simp

end LeanNoether
end

