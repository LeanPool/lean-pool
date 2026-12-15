/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-! Fast Generator for the selected C153 scope. -/

@[expose] public section

noncomputable section
namespace CXS61Lean3.Fast
open Finset Matrix

/-- The actual column-convention fast generator; every phase switch adds +1. -/
def fastMatrix {K : Type*} [CommRing K] (h M z : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-h, M*z; h*z, -M]

/-- The stationary phase law, with state 1 the fast-exit state. -/
def fastStationary (h M : ℝ) : Fin 2 → ℝ := ![M/(h+M), h/(h+M)]

/-- One genuine uniformization step, including the zero-displacement resets. -/
def fastUniform (h M z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M/(h+M), M*z/(h+M); h*z/(h+M), h/(h+M)]

theorem fast_stationary_nonnegative {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (a : Fin 2) : 0 ≤ fastStationary h M a := by
  have hsum := add_nonneg hh hM
  fin_cases a
  · exact div_nonneg hM hsum
  · exact div_nonneg hh hsum

theorem fast_stationary_sum {h M : ℝ} (hs : h + M ≠ 0) :
    ∑ a, fastStationary h M a = 1 := by
  simp [fastStationary, Fin.sum_univ_two]
  field_simp
  ring

theorem fast_stationary_generator {h M : ℝ} :
    fastMatrix h M 1 *ᵥ fastStationary h M = 0 := by
  ext i
  fin_cases i <;> simp [fastMatrix,fastStationary,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  <;> ring

/-- At z=1 each new phase is resampled independently from the stationary law. -/
theorem fast_uniform_reset (h M z : ℝ) (a b : Fin 2) :
    fastUniform h M z a b = fastStationary h M a * (if a=b then 1 else z) := by
  fin_cases a <;> fin_cases b <;> simp [fastUniform,fastStationary] <;> ring

theorem fast_uniform_nonnegative {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (a b : Fin 2) : 0 ≤ fastUniform h M 1 a b := by
  rw [fast_uniform_reset]
  simp only [ite_self,mul_one]
  exact fast_stationary_nonnegative hh hM a

theorem fast_uniform_column_sum {h M : ℝ} (hs : h + M ≠ 0) (b : Fin 2) :
    ∑ a, fastUniform h M 1 a b = 1 := by
  simp_rw [fast_uniform_reset]
  simp only [ite_self,mul_one]
  exact fast_stationary_sum hs

theorem fast_uniformization {h M : ℝ} (hs : h + M ≠ 0) (z : ℝ) :
    (h+M) • (fastUniform h M z - 1) = fastMatrix h M z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fastUniform, fastMatrix] <;> field_simp <;> ring

/-- A normalized positive phase kernel, constructed rather than postulated. -/
def fastUniformPMF {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hs : h + M ≠ 0)
    (b : Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (fastUniform h M 1 a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => fast_uniform_nonnegative hh hM a b),
      fast_uniform_column_sum hs]
    simp)

/-- Fin4 realization of S_c(z) ⊗ I₂ + I₂ ⊗ A_h,M(z), ordered (0,0),(0,1),(1,0),(1,1). -/
def tensorMatrix {K : Type*} [CommRing K] (c h M z : K) : Matrix (Fin 4) (Fin 4) K :=
  !![-c-h, M*z, c, 0;
     h*z, -c-M, 0, c;
     c*z, 0, -c-h, M*z;
     0, c*z, h*z, -c-M]

/-- The product of the uniform slow-phase law and the stationary fast-phase law. -/
def tensorStationary (h M : ℝ) : Fin 4 → ℝ :=
  ![M/(2*(h+M)), h/(2*(h+M)), M/(2*(h+M)), h/(2*(h+M))]

/-- One uniformization step of the four-state tensor process at rate `c + h + M`, with the
Fourier variable set to one. -/
def tensorUniform (c h M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![M/(c+h+M), M/(c+h+M), c/(c+h+M), 0;
     h/(c+h+M), h/(c+h+M), 0, c/(c+h+M);
     c/(c+h+M), 0, M/(c+h+M), M/(c+h+M);
     0, c/(c+h+M), h/(c+h+M), h/(c+h+M)]

theorem tensor_generator_offdiagonal {c h M : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hM : 0 ≤ M) (a b : Fin 4) (hab : a ≠ b) :
    0 ≤ tensorMatrix c h M 1 a b := by
  fin_cases a <;> fin_cases b <;> simp_all [tensorMatrix]

theorem tensor_generator_column_sum (c h M : ℝ) (b : Fin 4) :
    ∑ a, tensorMatrix c h M 1 a b = 0 := by
  fin_cases b <;> norm_num [tensorMatrix, Fin.sum_univ_succ] <;> ring

theorem tensor_stationary_sum {h M : ℝ} (hs : h + M ≠ 0) :
    ∑ a, tensorStationary h M a = 1 := by
  norm_num [tensorStationary,Fin.sum_univ_succ]
  field_simp
  ring

theorem tensor_stationary_strictly_positive {h M : ℝ} (hh : 0 < h) (hM : 0 < M)
    (a : Fin 4) : 0 < tensorStationary h M a := by
  have hden : 0 < 2 * (h + M) := by positivity
  fin_cases a
  · exact div_pos hM hden
  · exact div_pos hh hden
  · exact div_pos hM hden
  · exact div_pos hh hden

theorem tensor_stationary_generator (c h M : ℝ) :
    tensorMatrix c h M 1 *ᵥ tensorStationary h M = 0 := by
  ext i
  fin_cases i <;>
    norm_num [tensorMatrix,tensorStationary,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem tensor_uniform_nonnegative {c h M : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hM : 0 ≤ M) (a b : Fin 4) :
    0 ≤ tensorUniform c h M a b := by
  have hsum := add_nonneg (add_nonneg hc hh) hM
  fin_cases a <;> fin_cases b <;> first
    | exact div_nonneg hc hsum
    | exact div_nonneg hh hsum
    | exact div_nonneg hM hsum
    | exact le_rfl

theorem tensor_uniform_column_sum {c h M : ℝ} (hs : c + h + M ≠ 0) (b : Fin 4) :
    ∑ a, tensorUniform c h M a b = 1 := by
  fin_cases b <;> norm_num [tensorUniform,Fin.sum_univ_succ] <;> field_simp <;> ring

theorem tensor_uniformization {c h M : ℝ} (hs : c + h + M ≠ 0) :
    (c+h+M) • (tensorUniform c h M - 1) = tensorMatrix c h M 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tensorUniform,tensorMatrix,Matrix.one_apply] <;> field_simp <;> ring

/-- Positive, normalized actual four-state transition kernels. -/
def tensorUniformPMF {c h M : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hs : c + h + M ≠ 0) (b : Fin 4) : PMF (Fin 4) :=
  PMF.ofFintype (fun a => ENNReal.ofReal (tensorUniform c h M a b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => tensor_uniform_nonnegative hc hh hM a b),
      tensor_uniform_column_sum hs]
    simp)

/-- Physical nonnegative zero/+1 displacement jump channels. No extra phase is used. -/
def tensorJump (c h M : ℝ) : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![0,0,c,0; 0,0,0,c; 0,0,0,0; 0,0,0,0]
  | 1 => !![0,M,0,0; h,0,0,0; c,0,0,M; 0,c,h,0]

theorem tensor_jump_nonnegative {c h M : ℝ}
    (hc : 0 ≤ c) (hh : 0 ≤ h) (hM : 0 ≤ M) (d : Fin 2) (a b : Fin 4) :
    0 ≤ tensorJump c h M d a b := by
  fin_cases d <;> fin_cases a <;> fin_cases b <;>
    first | exact hc | exact hh | exact hM | exact le_rfl

theorem tensor_jump_no_null (c h M : ℝ) (d : Fin 2) (a : Fin 4) :
    tensorJump c h M d a a = 0 := by
  fin_cases d <;> fin_cases a <;> rfl

/-- The displayed Fourier matrix is derived entry by entry from actual jump channels. -/
theorem tensor_physical_realization (c h M z : ℝ) (a b : Fin 4) :
    tensorMatrix c h M z a b =
      (∑ d : Fin 2, tensorJump c h M d a b * z ^ d.val) -
      (if a=b then ∑ d : Fin 2, ∑ j : Fin 4, tensorJump c h M d j b else 0) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [tensorMatrix,tensorJump,Fin.sum_univ_succ] <;> ring

/-- Bernoulli(p) notation for the same reset law used in the positive smoothing proof. -/
theorem fast_stationary_bernoulli {h M : ℝ} (hs : h + M ≠ 0) :
    fastStationary h M = ![1-h/(h+M), h/(h+M)] := by
  ext i
  fin_cases i <;> simp [fastStationary]
  field_simp
  ring

/-- Genuine complex Fourier realization from the same nonnegative real jump rates. -/
theorem tensor_physical_complex_realization (c h M : ℝ) (z : ℂ) (a b : Fin 4) :
    tensorMatrix (c:ℂ) (h:ℂ) (M:ℂ) z a b =
      (∑ d : Fin 2, (tensorJump c h M d a b : ℂ) * z ^ d.val) -
      (if a=b then ((∑ d : Fin 2, ∑ j : Fin 4, tensorJump c h M d j b : ℝ):ℂ) else 0) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [tensorMatrix, tensorJump, Fin.sum_univ_succ] <;> ring

/-- The actual complex Fourier kernel of reset bits; equality of successive bits
has zero displacement and inequality has displacement +1. -/
def fastUniformFourier (h M : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (fastStationary h M a : ℂ) * (if a=b then 1 else z)

theorem fast_uniformization_complex {h M : ℝ} (hs : h + M ≠ 0) (z : ℂ) :
    ((h+M:ℝ):ℂ) • (fastUniformFourier h M z - 1) = fastMatrix (h:ℂ) (M:ℂ) z := by
  have hsc : (h:ℂ)+(M:ℂ) ≠ 0 := by exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fastUniformFourier, fastStationary, fastMatrix] <;>
    field_simp <;> ring

theorem fast_fourier_at_real (h M z : ℝ) (a b : Fin 2) :
    fastUniformFourier h M (z:ℂ) a b = (fastUniform h M z a b : ℂ) := by
  rw [fast_uniform_reset]
  simp only [fastUniformFourier,Complex.ofReal_mul]
  split_ifs <;> simp

end CXS61Lean3.Fast
