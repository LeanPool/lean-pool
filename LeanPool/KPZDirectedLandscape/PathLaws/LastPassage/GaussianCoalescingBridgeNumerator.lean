/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianChamberEntranceLaw

/-! Gaussian determinant limits for coalescing bridge endpoints. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace PathLaws

/-- The normalized Gaussian determinant converges at every observation point.
This is the auxiliary calculation from `PathLaws.gaussian_det_eq_exp_vandermonde`
and `PathLaws.tendsto_exp_pair_product`, for DOV Section `SS:brownian`. -/
theorem tendsto_spaced_gaussian_det_div_vandermonde {n : ℕ} (y : Fin n → ℝ)
    (t : ℝ≥0) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det)
      (𝓝[>] 0) (𝓝 ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))))) := by
  -- The row factors converge to one at zero spacing.
  have hrow : Tendsto (fun ε : ℝ => ∏ i : Fin n,
      Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun ε : ℝ => ∏ i : Fin n,
        Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ))))
        (𝓝[>] 0) (𝓝 (∏ _i : Fin n, (1 : ℝ))) := by
      apply tendsto_finsetProd
      intro i hi
      have hc : Continuous (fun ε : ℝ => Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) := by
        fun_prop
      simpa only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        neg_zero, zero_div, Real.exp_zero] using hc.continuousAt (x := 0) |>.tendsto.mono_left
          nhdsWithin_le_nhds
    simpa only [Finset.prod_const_one] using h
  -- Factor the determinant and take the product of the pairwise limits.
  have h := (hrow.mul_const (∏ j : Fin n, gaussianPDFReal 0 t (y j))).mul
    (tendsto_exp_pair_product y (t : ℝ))
  simp only [one_mul] at h
  convert h using 1
  funext ε
  rw [gaussian_det_eq_exp_vandermonde, ← exp_vandermonde_div_spaced]
  ring

/-- Gaussian transition determinants are symmetric in their endpoints, by
`ProbabilityTheory.gaussianPDFReal_def` and determinant transposition. -/
theorem gaussian_det_transpose {n : ℕ} (x y : Fin n → ℝ) (t : ℝ≥0) :
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (x i) t (y j)).det =
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) t (x j)).det := by
  -- Gaussian symmetry identifies the transpose entry by entry.
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, gaussianPDFReal_def]
  congr 2; ring

/-- The coalescing bridge numerator has the product pointwise limit, using
`PathLaws.tendsto_spaced_gaussian_det_div_vandermonde` and
`PathLaws.gaussian_det_transpose`. -/
theorem tendsto_coalescing_gaussian_bridge_numerator {n : ℕ} (y : Fin n → ℝ)
    (s r : ℝ≥0) :
    Tendsto (fun ε : ℝ =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2)
      (𝓝[>] 0) (𝓝 (((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
        ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ))))))) := by
  -- Transpose the second determinant and multiply the two one-sided limits.
  have h := (tendsto_spaced_gaussian_det_div_vandermonde y s).mul
    (tendsto_spaced_gaussian_det_div_vandermonde y r)
  convert h using 1
  funext ε
  rw [gaussian_det_transpose y (fun i : Fin n => ε * (i : ℝ)) r]
  ring

/-- A uniform finite-product bound for the normalized density, obtained from
`PathLaws.gaussian_det_eq_exp_vandermonde` and
`PathLaws.abs_exp_pair_factor_le`. -/
theorem abs_spaced_gaussian_det_div_vandermonde_le {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin n → ℝ) :
    |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
    (∏ i : Fin n, gaussianPDFReal 0 t (y i) *
      Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |y i|) *
      (1 + |y i|) ^ (4 * n)) := by
  classical
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let u : Fin n → ℝ := fun i => (1 + |y i|) ^ 2 * Real.exp (|y i| / (t : ℝ))
  have hu : ∀ i, 1 ≤ u i := by
    intro i
    have he : 1 ≤ Real.exp (|y i| / (t : ℝ)) :=
      Real.one_le_exp (by positivity)
    dsimp [u]
    have hp : 1 ≤ (1 + |y i|) ^ 2 := by nlinarith [abs_nonneg (y i)]
    nlinarith
  -- Bound the divided exponential by the coordinate gap estimate.
  have hpair (i j : Fin n) (hij : j ∈ Finset.Ioi i) :
      |(Real.exp (ε * y j / (t : ℝ)) - Real.exp (ε * y i / (t : ℝ))) /
        (ε * ((j : ℝ) - (i : ℝ)))| ≤
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ * (u i * u j) := by
    have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hij)
    have hg := abs_sub_le_one_add_abs_mul (y i) (y j)
    have hf := abs_exp_pair_factor_le (y i) (y j) (t : ℝ) _ ε htR hd hε hε1
    have hp (k : Fin n) : 1 + |y k| ≤ (1 + |y k|) ^ 2 := by
      nlinarith [abs_nonneg (y k)]
    calc
      _ ≤ (|y j - y i| / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) *
          Real.exp ((|y i| + |y j|) / (t : ℝ)) := hf
      _ ≤ (((1 + |y i|) ^ 2 * (1 + |y j|) ^ 2) /
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) *
          Real.exp ((|y i| + |y j|) / (t : ℝ)) := by
        gcongr
        exact hg.trans (mul_le_mul (hp i) (hp j) (by positivity) (by positivity))
      _ = _ := by
        dsimp [u]
        rw [add_div, Real.exp_add]
        ring
  have hprod :
      |∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (Real.exp (ε * y j / (t : ℝ)) -
          Real.exp (ε * y i / (t : ℝ))) / (ε * ((j : ℝ) - (i : ℝ)))| ≤
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) * ∏ i : Fin n, u i ^ (2 * n) := by
    -- Separate the deterministic denominators and collect the coordinate powers.
    simp only [Finset.abs_prod]
    calc
      _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ * (u i * u j) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Finset.prod_nonneg (fun j hj => abs_nonneg _)
        · intro i hi
          exact Finset.prod_le_prod₀ (fun j hj => abs_nonneg _) (fun j hj => hpair i j hj)
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i * u j)) := by
            simp only [Finset.prod_mul_distrib]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (ordered_pair_product_le_coordinate_powers u hu)
        apply Finset.prod_nonneg
        intro i hi
        apply Finset.prod_nonneg
        intro j hj
        have hd : 0 < (j : ℝ) - (i : ℝ) :=
          sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
        positivity
  -- The row exponential factors have absolute value at most one.
  have hrow : |∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))| ≤ 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro i hi
      exact abs_nonneg _
    · intro i hi
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have heq :
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det =
      (∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) *
      (∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (Real.exp (ε * y j / (t : ℝ)) -
          Real.exp (ε * y i / (t : ℝ))) / (ε * ((j : ℝ) - (i : ℝ)))) := by
    rw [gaussian_det_eq_exp_vandermonde]
    have hp := exp_vandermonde_div_spaced y (t : ℝ) ε
    rw [← hp]
    ring
  rw [heq, abs_mul, abs_mul]
  have hg : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 t (y i) :=
    Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  rw [abs_of_nonneg hg]
  calc
    _ ≤ (1 * ∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) * ∏ i : Fin n, u i ^ (2 * n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hrow hg) hprod (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [one_mul]
      simp only [u, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
      rw [show (2 * (2 * n)) = 4 * n by omega]
      rw [show (∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
            ∏ i : Fin n, (1 + |y i|) ^ (4 * n) *
              Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ)))) =
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
          ((∏ i : Fin n, gaussianPDFReal 0 t (y i)) *
            ∏ i : Fin n, (1 + |y i|) ^ (4 * n) *
              Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ)))) by ring]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have he : Real.exp ((2 * n : ℕ) * (|y i| / (t : ℝ))) =
          Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |y i|) := by
        congr 1
        ring
      rw [he]
      ring

/-- A common integrable majorant for the exact normalized densities, from
`PathLaws.abs_spaced_gaussian_det_div_vandermonde_le` and
`PathLaws.gaussian_product_envelope`. -/
theorem exists_spaced_gaussian_det_majorant {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : (Fin n → ℝ) → ℝ, Integrable M ∧ (∀ y, 0 ≤ M y) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Fin n → ℝ,
        |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤ M y := by
  classical
  let C : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹
  have hC : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  -- Enlarge the variance to absorb the exponential coordinate factors.
  obtain ⟨hI, hB⟩ := gaussian_product_envelope (n := n) ht
    (((2 * n : ℕ) : ℝ) / (t : ℝ)) (4 * n)
  refine ⟨_, hI.const_mul C, ?_, ?_⟩
  · intro y
    apply mul_nonneg hC
    exact Finset.prod_nonneg (fun i hi => by
      have hg := gaussianPDFReal_nonneg 0 (2 * t) (y i)
      positivity)
  · intro ε hε hε1 y
    exact (abs_spaced_gaussian_det_div_vandermonde_le ht hε hε1 y).trans
      (mul_le_mul_of_nonneg_left (hB y) hC)

/-- The limiting normalized determinant is integrable on product volume, by
`PathLaws.exists_spaced_gaussian_det_majorant` and
`PathLaws.tendsto_spaced_gaussian_det_div_vandermonde`. -/
theorem integrable_spaced_gaussian_det_limit {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun y : Fin n → ℝ =>
      (∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) := by
  classical
  let L := fun y : Fin n → ℝ =>
    (∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))
  obtain ⟨M, hM, _, hbound⟩ := exists_spaced_gaussian_det_majorant (n := n) ht
  -- Pass the common bound to the pointwise limit.
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with ε
          hε hε1
    exact ⟨hε, hε1.le⟩
  have hLbound (y : Fin n → ℝ) : |L y| ≤ M y := by
    apply le_of_tendsto ((tendsto_spaced_gaussian_det_div_vandermonde y t).abs)
    filter_upwards [hsmall] with ε hε using hbound ε hε.1 hε.2 y
  -- Continuity supplies measurability for domination by the integrable envelope.
  have hcont : Continuous L := by
    dsimp [L, gaussianPDFReal_def]
    fun_prop
  exact hM.mono' hcont.aestronglyMeasurable (Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs] using hLbound y))

/-- Each Gaussian polynomial envelope is uniformly bounded, by
`PathLaws.gaussianPDFReal_mul_exp_abs_le`. -/
theorem gaussian_polynomial_envelope_bounded {t : ℝ≥0} (ht : 0 < t) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      gaussianPDFReal 0 t x * (1 + |x|) ^ k ≤ C := by
  let C : ℝ := (Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
      Real.sqrt (2 * Real.pi * (t : ℝ))) * Real.exp ((k : ℝ) ^ 2 * (t : ℝ)) *
      (Real.sqrt (2 * Real.pi * (2 * (t : ℝ))))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x
  -- Absorb the polynomial into an exponential, then enlarge the variance.
  have hp : (1 + |x|) ^ k ≤ Real.exp ((k : ℝ) * |x|) := by
    rw [Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp |x|]
  have hg : gaussianPDFReal 0 (2 * t) x ≤
      (Real.sqrt (2 * Real.pi * (2 * (t : ℝ))))⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    _ ≤ gaussianPDFReal 0 t x * Real.exp ((k : ℝ) * |x|) :=
      mul_le_mul_of_nonneg_left hp (gaussianPDFReal_nonneg _ _ _)
    _ ≤ _ := gaussianPDFReal_mul_exp_abs_le ht (k : ℝ) x
    _ ≤ C := mul_le_mul_of_nonneg_left hg (by positivity)

/-- An integrable and uniformly bounded majorant for the normalized Gaussian
 determinant, by `PathLaws.gaussian_product_envelope` and
`PathLaws.gaussian_polynomial_envelope_bounded`. -/
theorem exists_bounded_spaced_gaussian_det_majorant {n : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : (Fin n → ℝ) → ℝ, ∃ B : ℝ, Integrable M ∧ (∀ y, 0 ≤ M y) ∧
      (∀ y, M y ≤ B) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Fin n → ℝ,
        |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) t (y j)).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det| ≤ M y := by
  classical
  let C : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹
  let K : ℝ := (Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
      Real.sqrt (2 * Real.pi * (t : ℝ))) *
      Real.exp ((((2 * n : ℕ) : ℝ) / (t : ℝ)) ^ 2 * (t : ℝ))
  have hC : 0 ≤ C := by
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨B, _hB, hb⟩ := gaussian_polynomial_envelope_bounded (t := 2 * t) (by positivity) (4 * n)
  obtain ⟨hI, hE⟩ := gaussian_product_envelope (n := n) ht
    (((2 * n : ℕ) : ℝ) / (t : ℝ)) (4 * n)
  -- The enlarged Gaussian polynomial envelope is integrable and bounded.
  refine ⟨fun y => C * ∏ i : Fin n, K *
    (gaussianPDFReal 0 (2 * t) (y i) * (1 + |y i|) ^ (4 * n)),
    C * (K * B) ^ n, hI.const_mul C, ?_, ?_, ?_⟩
  · intro y
    apply mul_nonneg hC
    exact Finset.prod_nonneg (fun i hi => mul_nonneg hK
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)))
  · intro y
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      _ ≤ ∏ _i : Fin n, K * B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact mul_nonneg hK (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))
        · intro i hi
          exact mul_le_mul_of_nonneg_left (hb (y i)) hK
      _ = _ := by simp only [Finset.prod_const, Finset.card_fin]
  -- Apply the pair-factor estimate and the enlarged Gaussian bound.
  · intro ε hε hε1 y
    exact (abs_spaced_gaussian_det_div_vandermonde_le ht hε hε1 y).trans
      (mul_le_mul_of_nonneg_left (hE y) hC)

/-- The Gaussian bridge numerator converges in L1 on product volume. This uses
`PathLaws.tendsto_coalescing_gaussian_bridge_numerator` and the common bounds
from `PathLaws.exists_bounded_spaced_gaussian_det_majorant`. -/
theorem gaussian_coalescing_bridge_numerator_l1 {n : ℕ} {s r : ℝ≥0}
    (hs : 0 < s) (hr : 0 < r) :
    Integrable (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))) ∧
    Tendsto (fun ε : ℝ => ∫ y : Fin n → ℝ,
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2 -
      ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))|)
      (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Integrable (fun y : Fin n → ℝ =>
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2 -
      ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))|) := by
  classical
  let D := fun (ε : ℝ) (y : Fin n → ℝ) =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
  let L := fun y : Fin n → ℝ =>
    ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
    ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))
  change Integrable L ∧ Tendsto (fun ε : ℝ => ∫ y, |D ε y - L y|)
    (𝓝[>] 0) (𝓝 0) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Integrable (fun y => |D ε y - L y|)
  obtain ⟨M, _B, hM, hMpos, _hMb, hMs⟩ := exists_bounded_spaced_gaussian_det_majorant (n := n) hs
  obtain ⟨N, _C, hN, hNpos, hNb, hNr⟩ := exists_bounded_spaced_gaussian_det_majorant (n := n) hr
  -- The product of one integrable majorant and the other bounded majorant is integrable.
  have hMN : Integrable (fun y => M y * N y) := hM.mul_bdd hN.aestronglyMeasurable
    (Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hNpos y)] using hNb y))
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with ε
          hε hε1
    exact ⟨hε, hε1.le⟩
  have hlim (y : Fin n → ℝ) : Tendsto (fun ε => D ε y) (𝓝[>] 0) (𝓝 (L y)) :=
    tendsto_coalescing_gaussian_bridge_numerator y s r
  have hDbound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : Fin n → ℝ) :
      |D ε y| ≤ M y * N y := by
    -- Transpose the right determinant and apply both one-sided estimates.
    have heq : D ε y =
        ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) *
        ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) r (y j)).det /
          (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) := by
      dsimp [D]
      rw [gaussian_det_transpose y (fun i : Fin n => ε * (i : ℝ)) r]
      ring
    rw [heq, abs_mul]
    exact mul_le_mul (hMs ε hε hε1 y) (hNr ε hε hε1 y) (abs_nonneg _) (hMpos y)
  have hLbound (y : Fin n → ℝ) : |L y| ≤ M y * N y := by
    apply le_of_tendsto ((hlim y).abs)
    filter_upwards [hsmall] with ε hε using hDbound ε hε.1 hε.2 y
  have hLcont : Continuous L := by
    dsimp [L, gaussianPDFReal_def]
    fun_prop
  have hLI : Integrable L := hMN.mono' hLcont.aestronglyMeasurable
    (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hLbound y))
  have hDcont (ε : ℝ) : Continuous (D ε) := by
    dsimp [D, gaussianPDFReal_def]
    fun_prop
  have hDI (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Integrable (D ε) :=
    hMN.mono' (hDcont ε).aestronglyMeasurable
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hDbound ε hε hε1 y))
  refine ⟨hLI, ?_, fun ε hε hε1 => ((hDI ε hε hε1).sub hLI).norm⟩
  -- Dominated convergence applies to absolute differences using twice the product bound.
  have hc : Tendsto (fun ε : ℝ => ∫ y, |D ε y - L y|)
      (𝓝[>] 0) (𝓝 (∫ _y : Fin n → ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => 2 * (M y * N y))
    · filter_upwards [hsmall] with ε hε using ((hDI ε hε.1 hε.2).sub hLI).norm.aestronglyMeasurable
    · filter_upwards [hsmall] with ε hε
      exact Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        have hd := hDbound ε hε.1 hε.2 y
        have hl := hLbound y
        linarith [abs_sub (D ε y) (L y)])
    · exact hMN.const_mul 2
    · exact Eventually.of_forall (fun y => by
        simpa only [sub_self, abs_zero] using ((hlim y).sub_const (L y)).abs)
  simpa only [integral_zero] using hc

end PathLaws
