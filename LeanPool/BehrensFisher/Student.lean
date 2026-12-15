/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Student's theorem for normal samples

For an i.i.d. sample `Y_1, …, Y_n` from `N(μ, v)`, `n ≥ 2`, the sample mean
`Ybar = (∑ Y_j) / n` and the sample variance `s² = ∑ (Y_j - Ybar)² / (n - 1)` are independent,
`Ybar ~ N(μ, v / n)` and `(n - 1) s² / v ~ χ²_{n-1}` (Student 1908, Fisher 1925, Cochran 1934).

## Main definitions

* `ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`.

## Main results

* `ProbabilityTheory.map_pi_gaussianReal_sampleMean_sampleVariance`: the joint law of
  `(Ybar, (n-1) s² / v)` for a normal sample is `N(μ, v/n) ⊗ χ²_{n-1}`.
* `ProbabilityTheory.HasLaw.indepFun_sampleMean_sampleVariance`,
  `ProbabilityTheory.HasLaw.sampleMean_gaussianSample`,
  `ProbabilityTheory.HasLaw.sampleVariance_gaussianSample`: Student's theorem for a random sample.

## Proof

The standard proof by an orthogonal (Helmert) change of coordinates: complete
`u = n^{-1/2} (1, …, 1)` to an orthonormal basis `b` of `ℝⁿ`. The standard Gaussian measure is
invariant under the linear isometry `b.repr` (`stdGaussian_map`), so the coordinates
`W_i = ⟪b_i, Z⟫` of a standard normal vector `Z` are again i.i.d. standard normal. Now
`W_0 = √n Zbar` and `∑_{i ≠ 0} W_i² = ‖Z‖² - W_0² = ∑ (Z_j - Zbar)²`. The chi-squared law of a sum
of
squares comes from Tau Ceti’s Gaussian distribution library.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

open TauCeti.Probability (chiSquaredMeasure isProbabilityMeasure_chiSquaredMeasure
  map_sum_sq_pi_gaussianReal)

namespace ProbabilityTheory

/-! ## The orthogonal change of coordinates -/

/-- The standard Gaussian measure on `ℝ^ι` is invariant under an orthonormal change of
coordinates: if `Z` has i.i.d. standard normal coordinates, so has `(⟪b_i, Z⟫)_i`. -/
theorem map_pi_gaussianReal_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z => (b.repr (WithLp.toLp 2 z)).ofLp) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  set γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have h1 : γ.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := map_pi_eq_stdGaussian
  have hrepr : Measurable b.repr := b.repr.continuous.measurable
  have hcomp : (fun z => (b.repr (WithLp.toLp 2 z)).ofLp) =
      WithLp.ofLp ∘ (b.repr ∘ WithLp.toLp 2) := rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_ofLp 2 _) (hrepr.comp (by fun_prop)),
    ← Measure.map_map hrepr (by fun_prop), h1, stdGaussian_map, ← h1,
    Measure.map_map (WithLp.measurable_ofLp 2 _) (by fun_prop)]
  have : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → ι → ℝ) = id := rfl
  rw [this, Measure.map_id]

/-- The unit vector `n^{-1/2} (1, …, 1)` of `ℝⁿ`. -/
noncomputable def unitConst (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun _ => (1 : ℝ))

lemma inner_unitConst (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (unitConst n) x = (Real.sqrt n)⁻¹ * ∑ j, x.ofLp j := by
  simp [unitConst, PiLp.inner_apply, Finset.sum_mul, mul_comm]

lemma norm_unitConst {n : ℕ} (hn : 0 < n) : ‖unitConst n‖ = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [unitConst, norm_smul, EuclideanSpace.norm_eq]
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hn')]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 hn').ne'

/-- A Helmert-type orthonormal basis of `ℝ^{m+1}`: its first vector is `n^{-1/2} (1, …, 1)`. -/
lemma exists_orthonormalBasis_unitConst (m : ℕ) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      b 0 = unitConst (m + 1) := by
  classical
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (m + 1))) (ι := Fin (m + 1)) (by simp)
    (v := fun _ => unitConst (m + 1)) (s := {0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [norm_unitConst (Nat.succ_pos m)])
  exact ⟨b, hb 0 rfl⟩

/-! ## Sample mean and sample variance -/

/-- The sample mean `(∑ x_j) / n` of `x : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ j, x j) / n

/-- The (unbiased) sample variance `∑ (x_j - xbar)² / (n - 1)` of `x : Fin n → ℝ`. -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ j, (x j - sampleMean x) ^ 2) / ((n - 1 : ℕ) : ℝ)

@[fun_prop]
lemma measurable_sampleMean (n : ℕ) : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
  unfold sampleMean; fun_prop

@[fun_prop]
lemma measurable_sampleVariance (n : ℕ) : Measurable (sampleVariance : (Fin n → ℝ) → ℝ) := by
  unfold sampleVariance; fun_prop

lemma sampleVariance_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleVariance x := by
  unfold sampleVariance; positivity

lemma sum_sq_sub_sampleMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ j, (x j - sampleMean x) ^ 2 = ∑ j, x j ^ 2 - (∑ j, x j) ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

lemma sampleMean_affine {n : ℕ} (hn : 0 < n) (c μ : ℝ) (z : Fin n → ℝ) :
    sampleMean (fun i => c * z i + μ) = c * sampleMean z + μ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_sq_sub_sampleMean_affine {n : ℕ} (hn : 0 < n) (c μ : ℝ) (z : Fin n → ℝ) :
    ∑ j, (c * z j + μ - sampleMean (fun i => c * z i + μ)) ^ 2 =
      c ^ 2 * ∑ j, (z j - sampleMean z) ^ 2 := by
  rw [sampleMean_affine hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Student's theorem -/

lemma gaussianReal_std_map_affine (d μ : ℝ) :
    (gaussianReal 0 1).map (fun x => d * x + μ) = gaussianReal μ (d ^ 2).toNNReal := by
  have : (fun x : ℝ => d * x + μ) = (fun y => y + μ) ∘ (fun x => d * x) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  congr 1
  ext
  simp [sq_nonneg]

/-- Student's theorem for a standard normal sample of size `m + 1`: `√n Zbar` and
`∑ (Z_j - Zbar)²` are independent, standard normal and `χ²_m`. -/
theorem map_pi_gaussianReal_std (m : ℕ) :
    (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
        (fun z => (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) =
      (gaussianReal 0 1).prod (chiSquaredMeasure m) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_unitConst m
  set R : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun z => (b.repr (WithLp.toLp 2 z)).ofLp
    with hRdef
  set H : (Fin (m + 1) → ℝ) → ℝ × ℝ := fun w => (w 0, ∑ j : Fin m, w j.succ ^ 2) with hHdef
  have hRm : Measurable R :=
    (WithLp.measurable_ofLp 2 _).comp (b.repr.continuous.measurable.comp (by fun_prop))
  have hHm : Measurable H := by fun_prop
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
  have hsqne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hfac : (fun z : Fin (m + 1) → ℝ =>
      (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) = H ∘ R := by
    funext z
    have h0 : R z 0 = (Real.sqrt (m + 1 : ℕ))⁻¹ * ∑ j, z j := by
      simp only [hRdef, OrthonormalBasis.repr_apply_apply, hb, inner_unitConst]
    have hnorm : ∑ j, R z j ^ 2 = ∑ j, z j ^ 2 := by
      have h := EuclideanSpace.real_norm_sq_eq (b.repr (WithLp.toLp 2 z))
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq] at h
      simpa [hRdef] using h.symm
    rw [Fin.sum_univ_succ] at hnorm
    simp only [hHdef, Function.comp, Prod.mk.injEq]
    constructor
    · rw [h0, sampleMean]
      field_simp
      rw [hsq]
      ring
    · rw [sum_sq_sub_sampleMean (Nat.succ_pos m), ← hnorm, h0]
      field_simp
      rw [hsq]
      ring
  have hSm : Measurable fun y : Fin m → ℝ => ∑ j, y j ^ 2 := by fun_prop
  have hHe : H = Prod.map id (fun y : Fin m → ℝ => ∑ j, y j ^ 2) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext w
    simp [hHdef, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  have hchi : (Measure.pi fun _ : Fin m => gaussianReal 0 1).map
      (fun y => ∑ j, y j ^ 2) = chiSquaredMeasure m := by
    simpa using (map_sum_sq_pi_gaussianReal (ι := Fin m) 1)
  rw [hfac, ← Measure.map_map hHm hRm, map_pi_gaussianReal_orthonormalBasis b, hHe,
    ← Measure.map_map (measurable_id.prodMap hSm) (MeasurableEquiv.measurable _),
    (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0).map_eq,
    ← Measure.map_prod_map _ _ measurable_id hSm, Measure.map_id, hchi]

/-- **Student's theorem** (joint law). For an i.i.d. `N(μ, v)` sample of size `n ≥ 2`, `v ≠ 0`,
the pair `(xbar, (n-1) s² / v)` has law `N(μ, v/n) ⊗ χ²_{n-1}`: the sample mean and the sample
variance are independent, `xbar ~ N(μ, v/n)` and `(n-1) s²/v ~ χ²_{n-1}`. -/
theorem map_pi_gaussianReal_sampleMean_sampleVariance {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n => gaussianReal μ v).map
        (fun y => (sampleMean y, ((n - 1 : ℕ) : ℝ) * sampleVariance y / v)) =
      (gaussianReal μ (v / n)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
  simp only [Nat.add_sub_cancel]
  set c : ℝ := Real.sqrt v with hc
  have hvpos : (0 : ℝ) < v := by positivity
  have hcpos : 0 < c := Real.sqrt_pos.2 hvpos
  have hc2 : c ^ 2 = v := Real.sq_sqrt hvpos.le
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
  have hsqne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  -- the sample as an affine image of a standard normal sample
  have hA : (Measure.pi fun _ : Fin (m + 1) => gaussianReal 0 1).map
      (fun z i => c * z i + μ) = Measure.pi fun _ : Fin (m + 1) => gaussianReal μ v := by
    rw [Measure.pi_map_pi (f := fun _ (x : ℝ) => c * x + μ) (fun _ => by fun_prop)]
    congr 1
    funext i
    rw [gaussianReal_std_map_affine, hc2, Real.toNNReal_coe]
  set d : ℝ := c / Real.sqrt (m + 1 : ℕ) with hd
  have hfac : (fun y : Fin (m + 1) → ℝ => (sampleMean y, ((m : ℕ) : ℝ) * sampleVariance y / v)) ∘
      (fun z i => c * z i + μ) = Prod.map (fun p => d * p + μ) id ∘
      (fun z : Fin (m + 1) → ℝ =>
        (Real.sqrt (m + 1 : ℕ) * sampleMean z, ∑ j, (z j - sampleMean z) ^ 2)) := by
    funext z
    simp only [Function.comp, Prod.map, id, sampleVariance, Nat.add_sub_cancel,
      Prod.mk.injEq]
    constructor
    · rw [sampleMean_affine (Nat.succ_pos m), hd]
      field_simp
    · rw [sum_sq_sub_sampleMean_affine (Nat.succ_pos m), hc2]
      field_simp
  have hAm : Measurable fun (z : Fin (m + 1) → ℝ) (i : Fin (m + 1)) => c * z i + μ := by fun_prop
  rw [← hA, Measure.map_map (by fun_prop) hAm, hfac,
    ← Measure.map_map (by fun_prop : Measurable (Prod.map (fun p : ℝ => d * p + μ) (id : ℝ → ℝ)))
      (by fun_prop), map_pi_gaussianReal_std m,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    gaussianReal_std_map_affine]
  congr 2
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), hd, div_pow, hc2, hsq]
  simp

/-- **Student's theorem** for a random sample: if `Y = (Y_1, …, Y_n)`, `n ≥ 2`, has i.i.d.
`N(μ, v)` coordinates with `v ≠ 0`, then `(Ybar, (n-1) s² / v)` has law `N(μ, v/n) ⊗ χ²_{n-1}`. -/
theorem HasLaw.sampleMean_sampleVariance_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => (sampleMean (Y ω), ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v))
      ((gaussianReal μ (v / n)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ))) P := by
  have hF : HasLaw (fun y : Fin n → ℝ => (sampleMean y, ((n - 1 : ℕ) : ℝ) * sampleVariance y / v))
      ((gaussianReal μ (v / n)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)))
      (Measure.pi fun _ => gaussianReal μ v) :=
    ⟨by fun_prop, map_pi_gaussianReal_sampleMean_sampleVariance hn μ hv⟩
  exact hF.comp hY

/-- **Student's theorem**: the sample mean of a normal sample is `N(μ, v/n)`. -/
theorem HasLaw.sampleMean_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => sampleMean (Y ω)) (gaussianReal μ (v / n)) P := by
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - 1))
  have h := hY.sampleMean_sampleVariance_gaussianSample hn hv
  have h2 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal μ (v / n))
      ((gaussianReal μ (v / n)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ))) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact h2.comp h

/-- **Student's theorem**: `(n-1) s² / v ~ χ²_{n-1}` for a normal sample. -/
theorem HasLaw.sampleVariance_gaussianSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    HasLaw (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v)
      (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) P := by
  have := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - 1))
  have h := hY.sampleMean_sampleVariance_gaussianSample hn hv
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (chiSquaredMeasure ((n - 1 : ℕ) : ℝ))
      ((gaussianReal μ (v / n)).prod (chiSquaredMeasure ((n - 1 : ℕ) : ℝ))) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  exact h2.comp h

/-- **Student's theorem**: the sample mean and the sample variance of a normal sample are
independent. -/
theorem HasLaw.indepFun_sampleMean_sampleVariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) {Y : Ω → Fin n → ℝ}
    (hY : HasLaw Y (Measure.pi fun _ => gaussianReal μ v) P) :
    IndepFun (fun ω => sampleMean (Y ω)) (fun ω => sampleVariance (Y ω)) P := by
  have hq := hY.sampleVariance_gaussianSample hn hv
  have hind : IndepFun (fun ω => sampleMean (Y ω))
      (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hY.sampleMean_gaussianSample hn hv) hq).2
      (hY.sampleMean_sampleVariance_gaussianSample hn hv)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this.ne'
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have := hind.comp (φ := id) (ψ := fun q => q * v / ((n - 1 : ℕ) : ℝ)) measurable_id
    (by fun_prop)
  have heq : (fun ω => sampleVariance (Y ω)) = (fun q => q * v / ((n - 1 : ℕ) : ℝ)) ∘
      (fun ω => ((n - 1 : ℕ) : ℝ) * sampleVariance (Y ω) / v) := by
    funext ω
    simp only [Function.comp]
    field_simp
  rw [heq]
  exact this

end ProbabilityTheory
