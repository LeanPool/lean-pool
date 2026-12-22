/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153IntegerBinomial

public import LeanPool.ThreeFourStateParity.FourState.C153FastSmoothingAverage
/-! # Positive mixtures of parity-smoothed integer laws -/

@[expose] public section

noncomputable section
open scoped NNReal lp BigOperators

namespace C153.FastSmoothing

open IntegerSmoothing CXS61Lean3.TV

/-- Translation by two lattice steps as a continuous linear map. -/
def shiftTwoCLM : Mass →L[ℝ] Mass :=
  LinearMap.mkContinuous
    { toFun := shift 2
      map_add' f g := by ext x; rfl
      map_smul' c f := by ext x; rfl }
    1 (fun f ↦ by change ‖shift 2 f‖ ≤ 1 * ‖f‖; rw [norm_shift, one_mul])

/-- One forward difference on each parity class. -/
def diffTwoCLM : Mass →L[ℝ] Mass :=
  shiftTwoCLM - ContinuousLinearMap.id ℝ Mass

/-- The parity second-difference operator is continuous and linear. -/
def secondTwoCLM : Mass →L[ℝ] Mass := ContinuousLinearMap.comp diffTwoCLM diffTwoCLM

@[simp] theorem secondTwoCLM_apply (f : Mass) :
    secondTwoCLM f = diffTwo (diffTwo f) := rfl

/-- Positive finite mixes cost at most the averaged second differences. -/
theorem norm_secondTwo_finmix {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g : ι → Mass)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ‖secondTwoCLM (∑ i ∈ S, w i • g i)‖ ≤
      ∑ i ∈ S, w i * ‖secondTwoCLM (g i)‖ := by
  rw [map_sum]
  simp_rw [map_smul]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]

/-- There is no loss from continuously mixing over the Poisson count. -/
theorem norm_secondTwo_poisson_mix_le {rate : ℝ≥0} (g : ℕ → Mass)
    (hg : ∀ n, ‖g n‖ ≤ 1) {B : ℕ → ℝ}
    (hB : ∀ n, ‖secondTwoCLM (g n)‖ ≤ B n)
    (hBs : Summable (fun n ↦ poissonNat rate n * B n)) :
    ‖secondTwoCLM (∑' n : ℕ, poissonNat rate n • g n)‖ ≤
      ∑' n : ℕ, poissonNat rate n * B n := by
  have hs : Summable (fun n : ℕ ↦ ‖poissonNat rate n • g n‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (poissonNat_hasSum rate).summable
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (hg n) (poissonNat_nonneg _ _)).trans_eq (mul_one _)
  rw [secondTwoCLM.map_tsum hs.of_norm]
  simp_rw [map_smul]
  have hs₂ : Summable (fun n : ℕ ↦ ‖poissonNat rate n • secondTwoCLM (g n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ hBs
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB n) (poissonNat_nonneg _ _)
  refine (norm_tsum_le_tsum_norm hs₂).trans (hs₂.tsum_le_tsum ?_ hBs)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hB n) (poissonNat_nonneg _ _)

/-- Unit mass at one integer, in the same ℓ¹ space as the displacement law. -/
def atom (x : ℤ) : Mass := lp.single 1 x 1

@[simp] theorem norm_atom (x : ℤ) : ‖atom x‖ = 1 := by
  unfold atom
  rw [lp.norm_single (by norm_num : 0 < (1 : ENNReal))]
  exact norm_one

@[simp] theorem atom_apply (x y : ℤ) : atom x y = (if y = x then 1 else 0) := by
  by_cases h : y = x
  · subst y
    exact (lp.single_apply_self _ _ _).trans (ite_eq_left rfl).symm
  · simp [atom, h]

private theorem binMass_outside (n k : ℕ) (p : ℝ) (h : n < k) : binMass n p k = 0 := by
  simp [binMass, Nat.choose_eq_zero_of_lt h]

/-- A binomial mixture at the actual displaced lattice sites is the same
integer mass as the already checked `C + 2 Z` law. -/
theorem binomial_atoms_eq_stretch (n : ℕ) (p : ℝ) (c : ℤ) :
    (∑ k ∈ Finset.range (n + 1), binMass n p k • atom (c + 2 * (k : ℤ))) =
      stretch c (integerBinomial n p) := by
  ext x
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    atom_apply, mul_ite, mul_one, mul_zero]
  change (∑ k ∈ Finset.range (n + 1), if x = c + 2 * (k : ℤ) then binMass n p k else 0) =
    stretchFun c (onInteger (binMass n p)) x
  by_cases he : (x - c) % 2 = 0
  · rw [stretchFun, ite_eq_left he]
    let j := (x - c) / 2
    have hx : x = c + 2 * j := by dsimp [j]; omega
    have ht (k : ℕ) : (x = c + 2 * (k : ℤ)) ↔ j = (k : ℤ) := by omega
    simp_rw [ht]
    by_cases hj : 0 ≤ j
    · let k := j.toNat
      have hk : (k : ℤ) = j := Int.toNat_of_nonneg hj
      change _ = onInteger (binMass n p) j
      rw [← hk]
      simp only [Int.natCast_inj, Finset.sum_ite_eq, onInteger]
      split_ifs with h
      · rfl
      · exact (binMass_outside n k p (by simpa using h)).symm
    · have hz : onInteger (binMass n p) j = 0 := by
        generalize e : j = a at hj ⊢
        cases a with
        | ofNat k => exact (hj (Int.natCast_nonneg k)).elim
        | negSucc k => rfl
      rw [hz]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  · rw [stretchFun, ite_eq_right he]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

end C153.FastSmoothing
