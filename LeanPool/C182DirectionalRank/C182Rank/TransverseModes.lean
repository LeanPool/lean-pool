/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.TransverseSinc
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Explicit finite Fourier modes orthogonal on the short sinc-window core.
No assumed Gram identity or concentration-space basis. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory
open scoped Real ENNReal
/-- The positive-sign Fourier carrier at cycle frequency `ν` and position `y`. -/
def carrier (ν y : ℝ) : ℂ := Complex.exp (((2*Real.pi*ν*y : ℝ) : ℂ)*Complex.I)

/-- The transverse carrier with cycle frequency `4 * a * j`. -/
def transverseMode (a : ℝ) (j : ℕ) (y : ℝ) : ℂ := carrier (4*a*(j:ℝ)) y

/-- The finite linear combination of transverse modes with coefficients `c`. -/
def transversePoly (a : ℝ) {J : ℕ} (c : Fin J → ℂ) (y : ℝ) : ℂ :=
  ∑ j, c j * transverseMode a j.val y

theorem carrier_norm (ν y : ℝ) : ‖carrier ν y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem carrier_mul (ν μ y : ℝ) :
    carrier ν y * carrier μ y = carrier (ν+μ) y := by
  unfold carrier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem carrier_conj (ν y : ℝ) : star (carrier ν y) = carrier (-ν) y := by
  unfold carrier
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem core_mode_orthogonality {a : ℝ} (ha : 0 < a) (j k : ℕ) :
    (∫ y in transverseCore a, transverseMode a j y * star (transverseMode a k y)) =
      if j = k then ((1/(4*a) : ℝ) : ℂ) else 0 := by
  let A := 1/(8*a)
  have hA : 0 ≤ A := by positivity
  simp only [transverseMode,carrier_conj,carrier_mul]
  change (∫ y in Icc (-A) A, Complex.exp (((2*Real.pi*(4*a*j + -(4*a*k))*y : ℝ) : ℂ)*Complex.I)) = _
  rw [symmetric_cexp_integral hA]
  have hlen : 2*A = 1/(4*a) := by dsimp [A]; ring
  have hph : 2*Real.pi*(4*a*j + -(4*a*k))*A = ((j:ℝ)-(k:ℝ))*Real.pi := by
    dsimp [A]; field_simp; ring
  rw [hlen,hph]
  by_cases hjk : j = k
  · simp [hjk]
  have hn : ((j : ℝ) - (k : ℝ)) * Real.pi ≠ 0 := by
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hjk)) Real.pi_ne_zero
  have hs : Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi) = 0 := by
    exact_mod_cast Real.sin_int_mul_pi ((j : ℤ) - (k : ℤ))
  simp [hjk,Real.sinc_of_ne_zero hn,hs]

theorem transverse_poly_norm_sq_le {a : ℝ} {J : ℕ} (c : Fin J → ℂ) (y : ℝ) :
    ‖transversePoly a c y‖^2 ≤ (J:ℝ) * ∑ j, ‖c j‖^2 := by
  have hb := norm_sum_le Finset.univ (fun j : Fin J => c j * transverseMode a j.val y)
  have hn : ‖transversePoly a c y‖ ≤ ∑ j, ‖c j‖ := by
    simpa [transversePoly,transverseMode,norm_mul,carrier_norm] using hb
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin J))
    (fun _ => (1 : ℝ)) (fun j => ‖c j‖)

theorem transverse_core_parseval {a : ℝ} (ha : 0 < a) {J : ℕ} (c : Fin J → ℂ) :
    (∫ y in transverseCore a, ‖transversePoly a c y‖^2) = (1/(4*a)) * ∑ j, ‖c j‖^2 := by
  classical
  let A := transverseCore a
  let f (j k : Fin J) (y : ℝ) :=
    (c k * star (c j)) * (transverseMode a k.val y * star (transverseMode a j.val y))
  have hI (j k : Fin J) : IntegrableOn (f j k) A := by
    apply Continuous.integrableOn_Icc
    unfold f transverseMode carrier
    fun_prop
  have hpoint (y : ℝ) : ((‖transversePoly a c y‖^2 : ℝ) : ℂ) = ∑ j, ∑ k, f j k y := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [transversePoly,map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change c k * transverseMode a k.val y *
      ((starRingEnd ℂ) (c j) * (starRingEnd ℂ) (transverseMode a j.val y)) =
      (c k * (starRingEnd ℂ) (c j)) * (transverseMode a k.val y * (starRingEnd ℂ) (transverseMode
          a j.val y))
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  change (∫ y in A, ((‖transversePoly a c y‖^2 : ℝ) : ℂ)) = _
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hI j k))]
  have hex (j k : Fin J) :
      (∫ y in A, f j k y) =
        if j = k then ((1/(4*a) * ‖c j‖^2 : ℝ) : ℂ) else 0 := by
    rw [show (∫ y in A, f j k y) = (c k * star (c j)) * ∫ y in A,
        transverseMode a k.val y * star (transverseMode a j.val y) from integral_const_mul _ _]
    rw [show A = transverseCore a from rfl,core_mode_orthogonality ha]
    by_cases hjk : j = k
    · subst k
      rw [show (c j * star (c j)) = ((‖c j‖^2 : ℝ):ℂ) from by
        simpa only [Complex.ofReal_pow,Complex.star_def] using Complex.mul_conj' (c j)]
      simp [mul_comm]
    · have hv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      simp [hjk,hv.symm]
  simp_rw [integral_finsetSum _ (fun k _ => hI _ k), hex]
  simp [Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]

end C182Rank
