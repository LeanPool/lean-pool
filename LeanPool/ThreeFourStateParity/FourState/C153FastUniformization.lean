/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153MarkedResetMatrix
/-! # Exact physical identification of the Poisson reset-law smoothing -/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix.Norms.Operator NNReal lp

namespace C153.FastSmoothing

open IntegerSmoothing

private theorem norm_fourier_term {z : ℂ} (hz : ‖z‖ = 1) (f : Mass) (k : ℤ) :
    ‖(f k : ℂ) * z ^ k‖ = ‖f k‖ := by
      rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_real]

private theorem summable_fourier_term {z : ℂ} (hz : ‖z‖ = 1) (f : Mass) :
    Summable (fun k : ℤ ↦ (f k : ℂ) * z ^ k) := by
  apply Summable.of_norm
  simpa only [norm_fourier_term hz, ENNReal.toReal_one, Real.rpow_one] using
    (lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f).summable

/-- The actual Fourier functional on integer ℓ¹ mass, at a point of the unit circle. -/
def massFourier (z : ℂ) (hz : ‖z‖ = 1) : Mass →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' k : ℤ, (f k : ℂ) * z ^ k
      map_add' f g := by
        simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add, add_mul]
        exact (summable_fourier_term hz f).tsum_add (summable_fourier_term hz g)
      map_smul' r f := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
          Complex.real_smul, tsum_mul_left, RingHom.id_apply] }
    1 (fun f ↦ by
      change ‖∑' k : ℤ, (f k : ℂ) * z ^ k‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have hs : HasSum (fun k : ℤ ↦ ‖f k‖) ‖f‖ := by
        simpa only [ENNReal.toReal_one, Real.rpow_one] using
          lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f
      rw [← hs.tsum_eq]
      refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
      · simpa only [norm_fourier_term hz] using hs.summable
      · simp only [norm_fourier_term hz])

@[simp] theorem massFourier_atom (z : ℂ) (hz : ‖z‖ = 1) (k : ℤ) :
    massFourier z hz (atom k) = z ^ k := by
  change (∑' j : ℤ, (atom k j : ℂ) * z ^ j) = _
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

theorem massFourier_atCount (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (p : ℝ) :
    massFourier z hz (atCount n p) = countPGF n p z := by
  simp only [atCount, map_sum, map_smul, massFourier_atom, zpow_natCast,
    Complex.real_smul, countPGF]

/-- Observation from the stationary Bernoulli preparation as a linear functional. -/
def observeCLM (p : ℝ) : Matrix Bool Bool ℂ →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := observe p
      map_add' A B := by
        simp only [observe, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' r A := by
        simp only [observe, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  cont := by
    unfold observe
    fun_prop

@[simp] theorem observeCLM_apply (p : ℝ) (A : Matrix Bool Bool ℂ) :
    observeCLM p A = observe p A := rfl

/-- Matrix form of uniformization with Poisson weights. -/
theorem matrix_poisson_hasSum (rate : ℝ≥0) (P : Matrix Bool Bool ℂ) :
    HasSum (fun n : ℕ ↦ ((poissonNat rate n : ℝ) : ℂ) • P ^ n)
      (NormedSpace.exp (((rate : ℝ) : ℂ) • (P - 1))) := by
  let c := ((rate : ℝ) : ℂ)
  let x := c • P
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hs := hexp.const_smul (↑(Real.exp (-(rate : ℝ))) : ℂ)
  have hform (n : ℕ) : ((poissonNat rate n : ℝ) : ℂ) • P ^ n =
      (↑(Real.exp (-(rate : ℝ))) : ℂ) • ((↑n.factorial : ℂ)⁻¹ • x ^ n) := by
    dsimp only [x]
    rw [poissonNat, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, smul_pow, smul_smul, smul_smul]
    congr 1
    dsimp only [c]
    ring
  simp_rw [hform]
  have he : NormedSpace.exp ((-c) • (1 : Matrix Bool Bool ℂ)) =
      (↑(Real.exp (-(rate : ℝ))) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    calc
      _ = NormedSpace.exp (algebraMap ℝ (Matrix Bool Bool ℂ) (-(rate : ℝ))) := by
        congr 1
        rw [Algebra.algebraMap_eq_smul_one]
        ext j i
        simp [c, Matrix.smul_apply, Complex.real_smul]
      _ = algebraMap ℝ (Matrix Bool Bool ℂ) (NormedSpace.exp (-(rate : ℝ))) :=
        (NormedSpace.map_exp (algebraMap ℝ (Matrix Bool Bool ℂ)) (continuous_algebraMap _ _) _).symm
      _ = _ := by
        rw [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
        rfl
  have key : c • (P - 1) = (-c) • (1 : Matrix Bool Bool ℂ) + x := by
    simp [x, sub_eq_add_neg, add_comm]
  change HasSum _ (NormedSpace.exp (c • (P - 1)))
  have hprod : NormedSpace.exp ((-c) • (1 : Matrix Bool Bool ℂ) + x) =
      NormedSpace.exp ((-c) • (1 : Matrix Bool Bool ℂ)) * NormedSpace.exp x :=
    NormedSpace.exp_add_of_commute ((Commute.one_left x).smul_left (-c))
  rw [key, hprod, he, Algebra.smul_mul_assoc, one_mul]
  exact hs

/-- On the full unit circle the Poisson count law is the physical marked
semigroup of Eq. (22), with the actual stationary initialization. -/
theorem fastLaw_fourier_eq_physical {h M t : ℝ≥0} (hh : 0 < h) (hM : 0 < M)
    (z : ℂ) (hz : ‖z‖ = 1) :
    massFourier z hz (fastLaw h M t) =
      observe ((h : ℝ) / ((h : ℝ) + M))
        (NormedSpace.exp (((t : ℝ) : ℂ) • fastGenerator (h : ℝ) (M : ℝ) z)) := by
  let p := (h : ℝ) / ((h : ℝ) + M)
  let a : ℝ≥0 := h + M
  let rate := a * t
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hp : 0 ≤ p := by unfold p; positivity
  have hp₁ : p ≤ 1 := (div_le_one (add_pos hhr hMr)).mpr (le_add_of_nonneg_right hMr.le)
  have hs : Summable (fun n : ℕ ↦ poissonNat rate n • atCount n p) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (poissonNat_hasSum rate).summable
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg rate n)]
    exact (mul_le_mul_of_nonneg_left (norm_atCount_le n hp hp₁)
      (poissonNat_nonneg rate n)).trans_eq (mul_one _)
  have hm := (matrix_poisson_hasSum rate (resetMatrix p z)).mapL (observeCLM p)
  change massFourier z hz (poissonReset rate p) = _
  rw [poissonReset, (massFourier z hz).map_tsum hs]
  simp only [map_smul, massFourier_atCount, Complex.real_smul, countPGF_eq_matrix_pow]
  have he : (((rate : ℝ) : ℂ) • (resetMatrix p z - 1)) =
      ((t : ℝ) : ℂ) • fastGenerator (h : ℝ) (M : ℝ) z := by
    rw [fastGenerator_eq_attempts (ne_of_gt (add_pos hhr hMr)), smul_smul]
    congr 1
    dsimp [rate, a]
    push_cast
    ring
  have hq := hm.tsum_eq
  simp only [map_smul, observeCLM_apply, smul_eq_mul, he] at hq
  exact hq

end C153.FastSmoothing
