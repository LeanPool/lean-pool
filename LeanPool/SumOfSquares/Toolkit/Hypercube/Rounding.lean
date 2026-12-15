/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Cube
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import LeanPool.SumOfSquares.Conditioning.Basic
public import LeanPool.SumOfSquares.GaussianRounding
public import LeanPool.SumOfSquares.GoemansWilliamson
public import LeanPool.SumOfSquares.Krivine

/-!
# Rounding certificates of degree two

For variables `xᵢ = X i`, `i : ι`, `n = |ι|`, on the `±1` cube `xᵢ² = 1` (`SoS.cubeSystem ι`):

* **Nesterov's `π/2` theorem** (`SoS.Derives.nesterov`): for a positive semidefinite `A`,
  `xᵀ A x ≤ (π/2) max_{s ∈ {±1}^ι} sᵀ A s` (`SoS.cubeMax`), in degree `2`, with no hypotheses in
  any term of the proof, and size `(2 + 3 (n + 1)) ((π/2) max_s sᵀ A s + ∑ᵢⱼ |Aᵢⱼ|)`.
* **Goemans–Williamson** (`SoS.Derives.goemans_williamson`): for weights `wᵢⱼ ≥ 0`, the cut
  `∑ᵢⱼ wᵢⱼ (1 - xᵢ xⱼ)/4 ≤ MaxCut(w)/α_GW` (`SoS.maxCut`) for the Goemans–Williamson constant
  `α_GW = min_{0 < θ ≤ π} (2/π) θ/(1 - cos θ) ≥ 0.878` (`Real.goemansWilliamson`), in degree `2`,
  with no hypotheses in any term of the proof, and size
  `(2 + 3 (n + 1)) (MaxCut(w)/α_GW + ∑ᵢⱼ wᵢⱼ/2)`.
* **Grothendieck's inequality** (`SoS.Derives.grothendieck`): for `A : Matrix ι κ ℝ` and the
  variables `xᵢ = X (inl i)`, `yⱼ = X (inr j)` on the cube of `ι ⊕ κ`, `m = |ι|`, `n = |κ|`,
  `xᵀ A y ≤ K max_{s ∈ {±1}^ι, t ∈ {±1}^κ} sᵀ A t` (`SoS.bilinMax`) with Krivine's constant
  `K = π/(2 log(1 + √2))`, in degree `2`, with no hypotheses in any term of the proof, and size
  `(2 + 3 (m + n + 1)) (K max_{s, t} sᵀ A t + ∑ᵢⱼ |Aᵢⱼ|)`.

**Proof.** By duality on the cube (`SoS.Derives.cube_of_forall_nonneg_pseudoExpectation`, size
`(2 + 3 (n + 1)) ‖g‖₁` in degree `2`), it suffices to bound `𝔼` for every degree-`2`
pseudo-expectation satisfying `xᵢ² = 1`. Its moments `Sᵢⱼ = 𝔼 xᵢ xⱼ` form a positive semidefinite
matrix (`SoS.PseudoExpectation.posSemidef_secondMoment`) with unit diagonal, the covariance of a
Gaussian vector `X`, and `s = sgn X ∈ {±1}^ι` (hyperplane rounding) has `E sᵀ A s ≤ max`.
* Nesterov: with `c = √(2/π)`, `E[sgn Xᵢ · Xⱼ] = c Sᵢⱼ`
  (`ProbabilityTheory.integral_pmSign_mul_multivariateGaussian`), so
  `0 ≤ E (s - c X)ᵀ A (s - c X) = E sᵀ A s - c² ⟨A, S⟩`.
* Goemans–Williamson: `E[sᵢ sⱼ] = (2/π) arcsin Sᵢⱼ` (Sheppard's formula,
  `ProbabilityTheory.integral_pmSign_mul_pmSign_multivariateGaussian`), so
  `E (1 - sᵢ sⱼ)/4 = arccos Sᵢⱼ/(2π) ≥ α_GW (1 - Sᵢⱼ)/4`
  (`Real.goemansWilliamson_mul_le_arccos`).
* Grothendieck: with `c = log(1 + √2)`, so `sinh c = 1`, the covariance of `X` is instead
  Krivine's matrix `krivine c S` (`Matrix.PosSemidef.krivine`), again with unit diagonal and
  `sin(c S_{ab})` between `ι` and `κ`. Sheppard's formula and `arcsin ∘ sin = id` on
  `[-π/2, π/2]` (`|c S_{ab}| ≤ c < π/2`) give `E[s_{inl i} s_{inr j}] = (2c/π) S_{inl i, inr j}`,
  so `(2c/π) ∑ᵢⱼ Aᵢⱼ S_{inl i, inr j} ≤ max_{s, t} sᵀ A t`.

## References

* [A. Ben-Tal and A. Nemirovski, *Lectures on modern convex optimization – 2020/2021/2022/2023:
  analysis, algorithms, engineering applications*][BN23]
* [N. Alon and A. Naor, *Approximating the cut-norm via Grothendieck's inequality*][AN06]
* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*][Kri79]
* [M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming*][GW95]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Real MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The maximum of `sᵀ A s` over `s ∈ {±1}^ι`. -/
noncomputable def cubeMax (A : Matrix ι ι ℝ) : ℝ :=
  univ.sup' univ_nonempty fun σ : ι → Bool ↦
    ∑ i, ∑ j, A i j * Cube.sgn (σ i) * Cube.sgn (σ j)

/-- The maximum of `sᵀ A t` over `s ∈ {±1}^ι` and `t ∈ {±1}^κ`. -/
noncomputable def bilinMax {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) : ℝ :=
  univ.sup' univ_nonempty fun σ : (ι → Bool) × (κ → Bool) ↦
    ∑ i, ∑ j, A i j * Cube.sgn (σ.1 i) * Cube.sgn (σ.2 j)

/-- The maximum cut `max_{s ∈ {±1}^ι} ∑ᵢⱼ wᵢⱼ (1 - sᵢ sⱼ)/4` of the weights `w`. -/
noncomputable def maxCut (w : Matrix ι ι ℝ) : ℝ :=
  univ.sup' univ_nonempty fun σ : ι → Bool ↦
    ∑ i, ∑ j, w i j * (1 - Cube.sgn (σ i) * Cube.sgn (σ j)) / 4

namespace Rounding

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Pseudo-moments, signs, and Gaussian integrals -/

omit [Fintype ι] [DecidableEq ι] in
/-- A degree-`2` pseudo-expectation satisfying `xᵢ² = 1` has `𝔼 xᵢ² = 1`. -/
private theorem secondMoment_apply_self {E : PseudoExpectation ι 2}
    (hE : E.Satisfies (cubeSystem ι)) (i : ι) : E.secondMoment i i = 1 := by
  have h := hE.2 (X i ^ 2 - 1) ⟨i, rfl⟩ 1
    (by simpa using (totalDegree_sub _ _).trans (max_le (totalDegree_X_pow i 2).le (by simp)))
  rw [one_mul, map_sub, E.map_one, sub_eq_zero, sq] at h
  simpa [PseudoExpectation.secondMoment] using h

/-- `sgn t = (-1)^{[t < 0]}`. -/
private theorem pmSign_eq_sgn (t : ℝ) : pmSign t = Cube.sgn (decide (t < 0)) := by
  unfold pmSign Cube.sgn
  by_cases h : 0 ≤ t
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

/-- `∑ᵢⱼ Aᵢⱼ sgn xᵢ sgn xⱼ ≤ max_{s ∈ {±1}^ι} sᵀ A s`. -/
private theorem sum_pmSign_le_cubeMax (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, A i j * (pmSign (x i) * pmSign (x j)) ≤ cubeMax A := by
  simp only [pmSign_eq_sgn, ← mul_assoc]
  exact le_sup' (fun σ : ι → Bool ↦ ∑ i, ∑ j, A i j * Cube.sgn (σ i) * Cube.sgn (σ j))
    (mem_univ fun i ↦ decide (x i < 0))

/-- `∑ᵢⱼ wᵢⱼ (1 - sgn xᵢ sgn xⱼ)/4 ≤ MaxCut(w)`. -/
private theorem sum_cut_pmSign_le_maxCut (w : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, ∑ j, w i j * ((1 - pmSign (x i) * pmSign (x j)) / 4) ≤ maxCut w := by
  simp only [pmSign_eq_sgn, ← mul_div_assoc]
  exact le_sup' (fun σ : ι → Bool ↦ ∑ i, ∑ j, w i j * (1 - Cube.sgn (σ i) * Cube.sgn (σ j)) / 4)
    (mem_univ fun i ↦ decide (x i < 0))

private theorem cubeMax_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : 0 ≤ cubeMax A :=
  (Duality.posSemidef_sum_mul_nonneg hA _).trans (sum_pmSign_le_cubeMax A 0)

private theorem maxCut_nonneg (w : Matrix ι ι ℝ) : 0 ≤ maxCut w :=
  le_sup'_of_le _ (mem_univ fun _ ↦ false) (by simp [Cube.sgn])

/-- `∑ᵢⱼ Aᵢⱼ sgn xᵢ sgn yⱼ ≤ max_{s, t} sᵀ A t`. -/
private theorem sum_pmSign_le_bilinMax (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    ∑ i, ∑ j, A i j * (pmSign (x i) * pmSign (y j)) ≤ bilinMax A := by
  simp only [pmSign_eq_sgn, ← mul_assoc]
  exact le_sup' (fun σ : (ι → Bool) × (κ → Bool) ↦
      ∑ i, ∑ j, A i j * Cube.sgn (σ.1 i) * Cube.sgn (σ.2 j))
    (mem_univ (fun i ↦ decide (x i < 0), fun j ↦ decide (y j < 0)))

/-- `max_{s, t} sᵀ A t ≥ 0`, since flipping `s` flips the sign of `sᵀ A t`. -/
private theorem bilinMax_nonneg (A : Matrix ι κ ℝ) : 0 ≤ bilinMax A := by
  have h1 := sum_pmSign_le_bilinMax A 0 0
  have h2 := sum_pmSign_le_bilinMax A (fun _ ↦ -1) 0
  simp only [Pi.zero_apply, pmSign_of_nonneg le_rfl, pmSign_of_neg neg_one_lt_zero] at h1 h2
  simp only [mul_one, mul_neg, sum_neg_distrib] at h1 h2
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
/-- `∫ ∑ᵢⱼ Aᵢⱼ fᵢⱼ = ∑ᵢⱼ Aᵢⱼ ∫ fᵢⱼ` for integrable `fᵢⱼ`. -/
private theorem integral_sum_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → κ → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) μ) (A : ι → κ → ℝ) :
    ∫ x, ∑ i, ∑ j, A i j * f i j x ∂μ = ∑ i, ∑ j, A i j * ∫ x, f i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hf i j).const_mul _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hf i j).const_mul _]
  simp_rw [integral_const_mul]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem integrable_sum_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → κ → Ω → ℝ} (hf : ∀ i j, Integrable (f i j) μ) (A : ι → κ → ℝ) :
    Integrable (fun x ↦ ∑ i, ∑ j, A i j * f i j x) μ :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hf i j).const_mul _

variable {S : Matrix ι ι ℝ}

private theorem memLp_pmSign (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ pmSign (x i)) 2 (multivariateGaussian 0 S) :=
  MemLp.of_bound (measurable_pmSign.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ (norm_pmSign _).le)

private theorem integrable_pmSign_mul_pmSign (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ pmSign (x i) * pmSign (x j))
      (multivariateGaussian 0 S) :=
  (memLp_pmSign S i).integrable_mul (memLp_pmSign S j)

private theorem integrable_pmSign_mul_eval (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ pmSign (x i) * x j) (multivariateGaussian 0 S) :=
  (memLp_pmSign S i).integrable_mul
    (memLp_eval_multivariateGaussian 0 S j (p := 2) ENNReal.ofNat_ne_top)

private theorem integrable_eval_mul_eval (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) (multivariateGaussian 0 S) :=
  (memLp_eval_multivariateGaussian 0 S i (p := 2) ENNReal.ofNat_ne_top).integrable_mul
    (memLp_eval_multivariateGaussian 0 S j (p := 2) ENNReal.ofNat_ne_top)

/-! ### Rounding -/

/-- `E[(sgn Xᵢ - c Xᵢ)(sgn Xⱼ - c Xⱼ)] = E[sgn Xᵢ sgn Xⱼ] - c² Sᵢⱼ` for `c = √(2/π)`. -/
private theorem integral_nesterov_term (hS : S.PosSemidef) (hd : ∀ i, S i i = 1) (i j : ι) :
    ∫ x, (pmSign (x i) - √(2 / π) * x i) * (pmSign (x j) - √(2 / π) * x j)
        ∂(multivariateGaussian 0 S) =
      ∫ x, pmSign (x i) * pmSign (x j) ∂(multivariateGaussian 0 S) - 2 / π * S i j := by
  have h1 := integrable_pmSign_mul_pmSign S i j
  have h2 := (integrable_pmSign_mul_eval S i j).const_mul √(2 / π)
  have h3 := (integrable_pmSign_mul_eval S j i).const_mul √(2 / π)
  have h4 := (integrable_eval_mul_eval S i j).const_mul (√(2 / π) ^ 2)
  have e (x : EuclideanSpace ℝ ι) :
      (pmSign (x i) - √(2 / π) * x i) * (pmSign (x j) - √(2 / π) * x j) =
        pmSign (x i) * pmSign (x j) - √(2 / π) * (pmSign (x i) * x j) -
          √(2 / π) * (pmSign (x j) * x i) + √(2 / π) ^ 2 * (x i * x j) := by ring
  simp_rw [e]
  rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pmSign_mul_multivariateGaussian hS (hd i),
    integral_pmSign_mul_multivariateGaussian hS (hd j),
    integral_eval_mul_eval_multivariateGaussian 0 hS, Duality.posSemidef_apply_comm hS j i]
  · simp only [PiLp.zero_apply, mul_zero, add_zero]
    linear_combination (-S i j) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 / π by positivity)
  exacts [h1, h2, h1.sub h2, h3, (h1.sub h2).sub h3, h4]

private theorem integrable_nesterov_term (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      (pmSign (x i) - √(2 / π) * x i) * (pmSign (x j) - √(2 / π) * x j))
      (multivariateGaussian 0 S) :=
  ((memLp_pmSign S i).sub
      ((memLp_eval_multivariateGaussian 0 S i ENNReal.ofNat_ne_top).const_mul _)).integrable_mul
    ((memLp_pmSign S j).sub
      ((memLp_eval_multivariateGaussian 0 S j ENNReal.ofNat_ne_top).const_mul _))

/-- Nesterov's rounding: `⟨A, S⟩ ≤ (π/2) max_s sᵀ A s` for `A, S ≥ 0` with `Sᵢᵢ = 1`. -/
private theorem sum_mul_le_cubeMax {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hd : ∀ i, S i i = 1) : ∑ i, ∑ j, A i j * S i j ≤ π / 2 * cubeMax A := by
  have h0 : 0 ≤ ∫ x, ∑ i, ∑ j, A i j * ((pmSign (x i) - √(2 / π) * x i) *
      (pmSign (x j) - √(2 / π) * x j)) ∂(multivariateGaussian 0 S) :=
    integral_nonneg fun x ↦ Duality.posSemidef_sum_mul_nonneg hA _
  rw [integral_sum_sum (integrable_nesterov_term S) A] at h0
  simp only [integral_nesterov_term hS hd] at h0
  simp only [mul_sub, sum_sub_distrib] at h0
  have hle : ∑ i, ∑ j, A i j * ∫ x, pmSign (x i) * pmSign (x j) ∂(multivariateGaussian 0 S) ≤
      cubeMax A := by
    rw [← integral_sum_sum (integrable_pmSign_mul_pmSign S) A]
    exact (integral_mono (integrable_sum_sum (integrable_pmSign_mul_pmSign S) A)
      (integrable_const _) fun x ↦ sum_pmSign_le_cubeMax A x).trans_eq (by simp)
  have hsplit : ∑ i, ∑ j, A i j * (2 / π * S i j) = 2 / π * ∑ i, ∑ j, A i j * S i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hπ := pi_pos
  calc ∑ i, ∑ j, A i j * S i j = π / 2 * (2 / π * ∑ i, ∑ j, A i j * S i j) := by
        field_simp
    _ ≤ π / 2 * cubeMax A := by gcongr; linarith

/-- Goemans–Williamson rounding: `∑ᵢⱼ wᵢⱼ (1 - Sᵢⱼ)/4 ≤ MaxCut(w)/α_GW` for `wᵢⱼ ≥ 0` and
`S ≥ 0` with `Sᵢᵢ = 1`. -/
private theorem sum_cut_le_maxCut {w : Matrix ι ι ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hS : S.PosSemidef) (hd : ∀ i, S i i = 1) :
    ∑ i, ∑ j, w i j / 4 * (1 - S i j) ≤ maxCut w / goemansWilliamson := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hint (i j : ι) : Integrable (fun x ↦ (1 - pmSign (x i) * pmSign (x j)) / 4) μ :=
    ((integrable_const 1).sub (integrable_pmSign_mul_pmSign S i j)).div_const 4
  have hterm (i j : ι) :
      goemansWilliamson * ((1 - S i j) / 4) ≤ ∫ x, (1 - pmSign (x i) * pmSign (x j)) / 4 ∂μ := by
    have habs := Duality.posSemidef_abs_apply_le hS i j
    rw [hd, hd, abs_le] at habs
    have hgw := goemansWilliamson_mul_le_arccos (t := S i j) (by linarith) (by linarith)
    rw [integral_div, integral_sub (integrable_const 1) (integrable_pmSign_mul_pmSign S i j),
      integral_pmSign_mul_pmSign_multivariateGaussian hS (hd i) (hd j)]
    rw [arccos_eq_pi_div_two_sub_arcsin] at hgw
    have hπ := pi_pos
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have e : (1 - 2 / π * arcsin (S i j)) / 4 = (π / 2 - arcsin (S i j)) / π / 2 := by
      field_simp
      ring
    rw [e]
    linarith
  have hmax : ∑ i, ∑ j, w i j * ∫ x, (1 - pmSign (x i) * pmSign (x j)) / 4 ∂μ ≤ maxCut w := by
    rw [← integral_sum_sum hint w]
    refine (integral_mono (integrable_sum_sum hint w) (integrable_const _)
      fun x ↦ sum_cut_pmSign_le_maxCut w x).trans_eq (by simp)
  have hlow : goemansWilliamson * ∑ i, ∑ j, w i j / 4 * (1 - S i j) ≤
      ∑ i, ∑ j, w i j * ∫ x, (1 - pmSign (x i) * pmSign (x j)) / 4 ∂μ := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    calc goemansWilliamson * (w i j / 4 * (1 - S i j))
        = w i j * (goemansWilliamson * ((1 - S i j) / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hterm i j) (hw i j)
  have hα : 0 < goemansWilliamson := lt_of_lt_of_le (by norm_num) le_goemansWilliamson
  rw [le_div_iff₀ hα, mul_comm]
  linarith

/-- `sinh (log (1 + √2)) = 1`. -/
private theorem sinh_log_one_add_sqrt_two : sinh (log (1 + √2)) = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [sinh_log (by positivity)]
  field_simp
  linear_combination h

/-- `0 < log (1 + √2) < π/2`, from `log t ≤ t - 1` and `√2 < 3/2 < π/2`. -/
private theorem log_one_add_sqrt_two_mem : 0 < log (1 + √2) ∧ log (1 + √2) < π / 2 := by
  have hs : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨log_pos (by simp), ?_⟩
  linarith [log_le_sub_one_of_pos (show 0 < 1 + √2 by positivity), pi_gt_three]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Krivine's matrix of a matrix with unit diagonal for `c = log (1 + √2)` has unit diagonal. -/
private theorem krivine_apply_self {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hd : ∀ a, M a a = 1)
    (a : ι ⊕ κ) : Matrix.krivine (log (1 + √2)) M a a = 1 := by
  simp [Matrix.krivine, hd, sinh_log_one_add_sqrt_two]

/-- Krivine's rounding: `∑ᵢⱼ Aᵢⱼ M_{inl i, inr j} ≤ (π/(2 log (1 + √2))) max_{s, t} sᵀ A t` for
`M ≥ 0` with unit diagonal. -/
private theorem sum_mul_le_bilinMax (A : Matrix ι κ ℝ) {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hM : M.PosSemidef) (hd : ∀ a, M a a = 1) :
    ∑ i, ∑ j, A i j * M (.inl i) (.inr j) ≤ π / (2 * log (1 + √2)) * bilinMax A := by
  obtain ⟨hc, hcπ⟩ := log_one_add_sqrt_two_mem
  set c := log (1 + √2)
  set M' := Matrix.krivine c M
  have hM' : M'.PosSemidef := hM.krivine hc.le
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ)) M'
  have hint (i : ι) (j : κ) :
      Integrable (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ pmSign (x (.inl i)) * pmSign (x (.inr j))) μ :=
    integrable_pmSign_mul_pmSign M' _ _
  have hterm (i : ι) (j : κ) : ∫ x, pmSign (x (.inl i)) * pmSign (x (.inr j)) ∂μ =
      2 * c / π * M (.inl i) (.inr j) := by
    have habs := Duality.posSemidef_abs_apply_le hM (.inl i) (.inr j)
    rw [hd, hd, abs_le] at habs
    rw [integral_pmSign_mul_pmSign_multivariateGaussian hM' (krivine_apply_self hd _)
      (krivine_apply_self hd _)]
    simp only [M', Matrix.krivine, Matrix.of_apply, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.true_eq_false, ite_false]
    rw [arcsin_sin (by nlinarith) (by nlinarith)]
    ring
  have hle : ∑ i, ∑ j, A i j * ∫ x, pmSign (x (.inl i)) * pmSign (x (.inr j)) ∂μ ≤
      bilinMax A := by
    rw [← integral_sum_sum hint A]
    exact (integral_mono (integrable_sum_sum hint A) (integrable_const _)
      fun x ↦ sum_pmSign_le_bilinMax A _ _).trans_eq (by simp)
  have hsplit : ∑ i, ∑ j, A i j * (2 * c / π * M (.inl i) (.inr j)) =
      2 * c / π * ∑ i, ∑ j, A i j * M (.inl i) (.inr j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp only [hterm, hsplit] at hle
  have hπ := pi_pos
  calc ∑ i, ∑ j, A i j * M (.inl i) (.inr j) =
        π / (2 * c) * (2 * c / π * ∑ i, ∑ j, A i j * M (.inl i) (.inr j)) := by
        field_simp
    _ ≤ π / (2 * c) * bilinMax A := mul_le_mul_of_nonneg_left hle (by positivity)

omit [DecidableEq ι] in
/-- Duality on the cube in degree `2`: if `𝔼 g ≥ 0` for every degree-`2` pseudo-expectation
satisfying `xᵢ² = 1`, then `g ≥ 0`, in size `(2 + 3 (n + 1)) Z` for `‖g‖₁ ≤ Z`. -/
private theorem derives_of_forall_nonneg {g : MvPolynomial ι ℝ} {Z : ℝ}
    (hg : g.totalDegree ≤ 2) (hZ : coeffNorm1 g ≤ Z)
    (h : ∀ E : PseudoExpectation ι 2, E.Satisfies (cubeSystem ι) → 0 ≤ E g) :
    Derives (cubeSystem ι) 2 0 ((2 + 3 * (Fintype.card ι + 1)) * Z) g := by
  refine (Derives.cube_of_forall_nonneg_pseudoExpectation hg h).mono_size
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hZ (by positivity)))
  congr 1
  norm_num [sum_range_succ]
  ring

end Rounding

namespace Derives

/-- **Nesterov's `π/2` theorem**: for a positive semidefinite `A`,
`xᵀ A x ≤ (π/2) max_{s ∈ {±1}^ι} sᵀ A s` from `xᵢ² = 1`, in degree `2` and size
`(2 + 3 (n + 1)) ((π/2) max_s sᵀ A s + ∑ᵢⱼ |Aᵢⱼ|)`, `n = |ι|`.

Known; for the semidefinite relaxation (the dual of these proofs) in [BN23, Theorem 3.4.2]
(Nesterov's `π/2` theorem) and [AN06, §5.2]; the proof is Rietz's method [AN06, §5.1]. -/
theorem nesterov {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    Derives (cubeSystem ι) 2 0
      ((2 + 3 * (Fintype.card ι + 1)) * (π / 2 * cubeMax A + ∑ i, ∑ j, |A i j|))
      (C (π / 2 * cubeMax A) - ∑ i, ∑ j, C (A i j) * X i * X j) := by
  refine Rounding.derives_of_forall_nonneg ?_ ?_ fun E hE ↦ ?_
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).trans_le (Nat.zero_le _))
      (totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_))
    exact (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_C_mul_le _ _).trans (totalDegree_X i).le) (totalDegree_X j).le)
  · refine coeffNorm1_sub_le_of_le ?_ ((coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
      (coeffNorm1_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)))
    · have := Rounding.cubeMax_nonneg hA
      rw [coeffNorm1_C, abs_of_nonneg (by positivity)]
    · rw [mul_assoc, coeffNorm1_C_mul, coeffNorm1_X_mul, coeffNorm1_X, mul_one]
  · have h := Rounding.sum_mul_le_cubeMax hA (E.posSemidef_secondMoment le_rfl)
      (Rounding.secondMoment_apply_self hE)
    simp only [map_sub, map_sum, mul_assoc, PseudoExpectation.map_C_mul, PseudoExpectation.map_C,
      sub_nonneg]
    simpa [PseudoExpectation.secondMoment] using h

/-- **Goemans–Williamson**: for weights `wᵢⱼ ≥ 0`, `∑ᵢⱼ wᵢⱼ (1 - xᵢ xⱼ)/4 ≤ MaxCut(w)/α_GW` from
`xᵢ² = 1`, for the Goemans–Williamson constant `α_GW = min_{0 < θ ≤ π} (2/π) θ/(1 - cos θ)`
(`Real.goemansWilliamson`, `≥ 0.878`), in degree `2` and size
`(2 + 3 (n + 1)) (MaxCut(w)/α_GW + ∑ᵢⱼ wᵢⱼ/2)`, `n = |ι|`.

Known; SoS proof in [BS16, Lecture 2.1, Theorem 3] for unweighted graphs, on `{0, 1}^n`, and for the
semidefinite relaxation (the dual of these proofs) in [GW95, Lemma 3.4, Lemma 3.5, and Corollary
5.1]. -/
theorem goemans_williamson {w : Matrix ι ι ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    Derives (cubeSystem ι) 2 0
      ((2 + 3 * (Fintype.card ι + 1)) * (maxCut w / goemansWilliamson + ∑ i, ∑ j, w i j / 2))
      (C (maxCut w / goemansWilliamson) - ∑ i, ∑ j, C (w i j / 4) * (1 - X i * X j)) := by
  refine Rounding.derives_of_forall_nonneg ?_ ?_ fun E hE ↦ ?_
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).trans_le (Nat.zero_le _))
      (totalDegree_finsetSum_le fun i _ ↦
        totalDegree_finsetSum_le fun j _ ↦ (totalDegree_C_mul_le _ _).trans ?_))
    exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  · refine coeffNorm1_sub_le_of_le ?_ ((coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
      (coeffNorm1_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)))
    · have := Rounding.maxCut_nonneg w
      have hα : 0 < goemansWilliamson := lt_of_lt_of_le (by norm_num) le_goemansWilliamson
      rw [coeffNorm1_C, abs_of_nonneg (by positivity)]
    · have h := coeffNorm1_sub_le (1 : MvPolynomial ι ℝ) (X i * X j)
      rw [coeffNorm1_one, coeffNorm1_X_mul, coeffNorm1_X] at h
      rw [coeffNorm1_C_mul, abs_of_nonneg (by linarith [hw i j])]
      exact (mul_le_mul_of_nonneg_left h (by linarith [hw i j])).trans_eq (by ring)
  · have h := Rounding.sum_cut_le_maxCut hw (E.posSemidef_secondMoment le_rfl)
      (Rounding.secondMoment_apply_self hE)
    simp only [map_sub, map_sum, PseudoExpectation.map_C_mul, PseudoExpectation.map_C,
      PseudoExpectation.map_one, sub_nonneg]
    simpa [PseudoExpectation.secondMoment] using h

/-- **Grothendieck's inequality** with Krivine's constant `K = π/(2 log(1 + √2)) ≈ 1.782`:
`xᵀ A y ≤ K max_{s, t} sᵀ A t` from `xᵢ² = 1` and `yⱼ² = 1` (the variables `X (inl i)` and
`X (inr j)`), in degree `2` and size `(2 + 3 (m + n + 1)) (K max_{s, t} sᵀ A t + ∑ᵢⱼ |Aᵢⱼ|)`,
`m = |ι|`, `n = |κ|`.

Known; SoS proof in [BS16, Lecture 2.3, Theorem 3] (stated with an unspecified constant; its proof
gives Krivine's), and for the semidefinite relaxation (the dual of these proofs) in [AN06, Lemma 5.2
and Theorem 5.3], after [Kri79]. -/
theorem grothendieck {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    Derives (cubeSystem (ι ⊕ κ)) 2 0
      ((2 + 3 * (Fintype.card ι + Fintype.card κ + 1)) *
        (π / (2 * log (1 + √2)) * bilinMax A + ∑ i, ∑ j, |A i j|))
      (C (π / (2 * log (1 + √2)) * bilinMax A) -
        ∑ i, ∑ j, C (A i j) * X (Sum.inl i) * X (Sum.inr j)) := by
  have hcard : ((Fintype.card (ι ⊕ κ) : ℕ) : ℝ) = Fintype.card ι + Fintype.card κ := by
    rw [Fintype.card_sum, Nat.cast_add]
  rw [← hcard]
  refine Rounding.derives_of_forall_nonneg ?_ ?_ fun E hE ↦ ?_
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).trans_le (Nat.zero_le _))
      (totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_))
    exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_C_mul_le _ _).trans
      (totalDegree_X _).le) (totalDegree_X _).le)
  · refine coeffNorm1_sub_le_of_le ?_ ((coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦
      (coeffNorm1_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)))
    · have := Rounding.bilinMax_nonneg A
      have := Rounding.log_one_add_sqrt_two_mem.1
      rw [coeffNorm1_C, abs_of_nonneg (by positivity)]
    · rw [mul_assoc, coeffNorm1_C_mul, coeffNorm1_X_mul, coeffNorm1_X, mul_one]
  · have h := Rounding.sum_mul_le_bilinMax A (E.posSemidef_secondMoment le_rfl)
      (Rounding.secondMoment_apply_self hE)
    simp only [map_sub, map_sum, mul_assoc, PseudoExpectation.map_C_mul, PseudoExpectation.map_C,
      sub_nonneg]
    simpa [PseudoExpectation.secondMoment] using h

end Derives

end SoS
