/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianCoalescingBridgeNumerator
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianCoalescingBridgeNormalization
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescingBridgeInteriorLimit
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FiniteTransitionDensities

/-! Estimates for spaced Gaussian bridge prefix weights. -/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace PathLaws

/-- Dividing the exponential pair estimate by a positive spatial gap removes
that gap. This is the ordered version of `PathLaws.abs_exp_pair_factor_le`. -/
theorem abs_exp_pair_factor_div_gap_le (a b t d ε : ℝ) (hab : a < b)
    (ht : 0 < t) (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(Real.exp (ε * b / t) - Real.exp (ε * a / t)) / (ε * d) / (b - a)| ≤
      (t * d)⁻¹ * Real.exp ((|a| + |b|) / t) := by
  -- Divide the pair estimate by the positive spatial gap and cancel it.
  have hgap : 0 < b - a := sub_pos.mpr hab
  have h := div_le_div_of_nonneg_right
    (abs_exp_pair_factor_le a b t d ε ht hd hε hε1) hgap.le
  rw [abs_div, abs_of_pos hgap]
  calc
    _ ≤ (|b - a| / (t * d) * Real.exp ((|a| + |b|) / t)) / (b - a) := h
    _ = _ := by
      rw [abs_of_pos hgap]
      field_simp

/-- The two Vandermonde quotients separate into ordered pair quotients, using
`PathLaws.exp_vandermonde_div_spaced` and `Matrix.det_vandermonde`. -/
theorem exp_vandermonde_div_spaced_div_vandermonde {n : ℕ} (z : Fin n → ℝ)
    (t ε : ℝ) :
    ((Matrix.vandermonde (fun j => Real.exp (ε * z j / t))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) /
      (Matrix.vandermonde z).det =
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.exp (ε * z j / t) - Real.exp (ε * z i / t)) /
        (ε * ((j : ℝ) - (i : ℝ)))) / (z j - z i) := by
  -- Expand the spatial Vandermonde and divide the corresponding factors.
  rw [exp_vandermonde_div_spaced, Matrix.det_vandermonde, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_div_distrib]

/-- The absolute normalized Gaussian determinant is bounded by Gaussian and
ordered-pair factors, using `PathLaws.gaussian_det_eq_exp_vandermonde` and
`PathLaws.abs_exp_pair_factor_div_gap_le`. -/
theorem abs_spaced_gaussian_det_div_vandermondes_le {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (z : Fin n → ℝ) (hz : StrictMono z) :
    |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) t (ε * (j : ℝ))).det /
      ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
        (Matrix.vandermonde z).det)| ≤
    (∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ *
          Real.exp ((|z i| + |z j|) / (t : ℝ)))) := by
  classical
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  -- Cancel each positive spatial gap before multiplying the pair estimates.
  have hp : |∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((Real.exp (ε * z j / (t : ℝ)) - Real.exp (ε * z i / (t : ℝ))) /
        (ε * ((j : ℝ) - (i : ℝ)))) / (z j - z i)| ≤
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ *
          Real.exp ((|z i| + |z j|) / (t : ℝ))) := by
    simp only [Finset.abs_prod]
    apply Finset.prod_le_prod₀
    · intro i hi
      exact Finset.prod_nonneg (fun j hj => abs_nonneg _)
    · intro i hi
      apply Finset.prod_le_prod₀ (fun j hj => abs_nonneg _)
      intro j hj
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hij)
      exact abs_exp_pair_factor_div_gap_le _ _ _ _ _ (hz hij) htR hd hε hε1
  -- The row exponentials are at most one and the Gaussian factors are nonnegative.
  have hr : |∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))| ≤ 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro i hi
      exact abs_nonneg _
    · intro i hi
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hg : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 t (z i) :=
    Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  rw [gaussian_det_transpose, gaussian_det_eq_exp_vandermonde]
  have heq : (∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) *
      (∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
      (Matrix.vandermonde (fun j => Real.exp (ε * z j / (t : ℝ)))).det /
      ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
        (Matrix.vandermonde z).det) =
      (∏ i : Fin n, Real.exp (-(ε * (i : ℝ)) ^ 2 / (2 * (t : ℝ)))) *
      (∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
      (((Matrix.vandermonde (fun j => Real.exp (ε * z j / (t : ℝ)))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det) /
        (Matrix.vandermonde z).det) := by ring
  rw [heq, exp_vandermonde_div_spaced_div_vandermonde, abs_mul, abs_mul, abs_of_nonneg hg]
  calc
    _ ≤ (1 * ∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ *
            Real.exp ((|z i| + |z j|) / (t : ℝ)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hr hg) hp (abs_nonneg _) (by positivity)
    _ = _ := by rw [one_mul]

/-- Collecting the ordered pair exponentials gives one exponential per coordinate,
using `PathLaws.ordered_pair_product_le_coordinate_powers`. -/
theorem abs_spaced_gaussian_det_div_vandermondes_coordinate_le {n : ℕ} {t : ℝ≥0}
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (z : Fin n → ℝ) (hz : StrictMono z) :
    |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) t (ε * (j : ℝ))).det /
      ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
        (Matrix.vandermonde z).det)| ≤
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
    (∏ i : Fin n, gaussianPDFReal 0 t (z i) *
      Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |z i|)) := by
  classical
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let u : Fin n → ℝ := fun i => Real.exp (|z i| / (t : ℝ))
  have hu : ∀ i, 1 ≤ u i := fun i => Real.one_le_exp (by positivity)
  have hc : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ := by
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  have hg : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 t (z i) :=
    Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  -- Separate the deterministic pair factors and collect coordinate powers.
  have hp : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ *
        Real.exp ((|z i| + |z j|) / (t : ℝ)))) ≤
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
      ∏ i : Fin n, u i ^ (2 * n) := by
    calc
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, u i * u j) := by
        simp only [u, add_div, Real.exp_add, Finset.prod_mul_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ordered_pair_product_le_coordinate_powers u hu) hc
  calc
    _ ≤ (∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹ *
          Real.exp ((|z i| + |z j|) / (t : ℝ)))) :=
      abs_spaced_gaussian_det_div_vandermondes_le ht hε hε1 z hz
    _ ≤ (∏ i : Fin n, gaussianPDFReal 0 t (z i)) *
      ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) *
        ∏ i : Fin n, u i ^ (2 * n)) := mul_le_mul_of_nonneg_left hp hg
    _ = _ := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      simp only [u, ← Real.exp_natCast_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      ring_nf

/-- A Gaussian with a linear exponential has a common bound for durations
bounded below, by `PathLaws.gaussianPDFReal_mul_exp_abs_le` and
`PathLaws.BridgeDisintegrationAux.gaussianPDFReal_le_normalizer`. -/
theorem gaussian_mul_exp_abs_uniform_le {t : ℝ≥0} {a : ℝ} (ha : 0 < a)
    (hat : a ≤ (t : ℝ)) (c x : ℝ) :
    gaussianPDFReal 0 t x * Real.exp (c / (t : ℝ) * |x|) ≤
      (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (c ^ 2 / a) := by
  have ht : 0 < (t : ℝ) := lt_of_lt_of_le ha hat
  have hs : 0 < Real.sqrt (2 * Real.pi * a) := by positivity
  have hst : 0 < Real.sqrt (2 * Real.pi * (t : ℝ)) := by positivity
  have hroot : Real.sqrt (2 * Real.pi * a) ≤ Real.sqrt (2 * Real.pi * (t : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hat (by positivity))
  have hinv : (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ ≤
      (Real.sqrt (2 * Real.pi * a))⁻¹ := (inv_le_inv₀ hst hs).2 hroot
  have hq : (c / (t : ℝ)) ^ 2 * (t : ℝ) ≤ c ^ 2 / a := by
    have he : (c / (t : ℝ)) ^ 2 * (t : ℝ) = c ^ 2 / (t : ℝ) := by
      field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (sq_nonneg c) ha hat
  have htN : 0 < t := by exact_mod_cast ht
  have hs2 : 0 < Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) := by positivity
  -- Apply the completed-square bound and cap the doubled-variance density.
  calc
    _ ≤ ((Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
        Real.sqrt (2 * Real.pi * (t : ℝ))) *
        Real.exp ((c / (t : ℝ)) ^ 2 * (t : ℝ))) *
        gaussianPDFReal 0 (2 * t) x := gaussianPDFReal_mul_exp_abs_le htN _ _
    _ ≤ ((Real.sqrt (2 * Real.pi * (2 * (t : ℝ))) /
        Real.sqrt (2 * Real.pi * (t : ℝ))) *
        Real.exp ((c / (t : ℝ)) ^ 2 * (t : ℝ))) *
        (Real.sqrt (2 * Real.pi * (2 * (t : ℝ))))⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
        BridgeDisintegrationAux.gaussianPDFReal_le_normalizer 0 (2 * t) x
    _ = (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp ((c / (t : ℝ)) ^ 2 * (t : ℝ)) := by
      field_simp
    _ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (c ^ 2 / a) :=
      mul_le_mul hinv (Real.exp_le_exp.mpr hq) (by positivity) (by positivity)

/-- The doubly normalized Gaussian determinant is uniformly bounded away from
zero duration, by `PathLaws.abs_spaced_gaussian_det_div_vandermondes_coordinate_le`
and `PathLaws.gaussian_mul_exp_abs_uniform_le`. -/
theorem exists_uniform_spaced_gaussian_det_div_vandermondes {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), a ≤ (t : ℝ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : Fin n → ℝ, StrictMono z →
      |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) t (ε * (j : ℝ))).det /
        ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
          (Matrix.vandermonde z).det)| ≤ C := by
  classical
  let P : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (a * ((j : ℝ) - (i : ℝ)))⁻¹
  let G : ℝ := (Real.sqrt (2 * Real.pi * a))⁻¹ *
    Real.exp (((2 * n : ℕ) : ℝ) ^ 2 / a)
  have hP : 0 ≤ P := by
    dsimp [P]
    apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
    positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨P * G ^ n, mul_nonneg hP (pow_nonneg hG _), ?_⟩
  intro t hat ε hε hε1 z hz
  have htR : 0 < (t : ℝ) := lt_of_lt_of_le ha hat
  have ht : 0 < t := by exact_mod_cast htR
  -- Bound each reciprocal pair factor by its value at the lower duration.
  have hp : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((t : ℝ) * ((j : ℝ) - (i : ℝ)))⁻¹) ≤ P := by
    dsimp [P]
    apply Finset.prod_le_prod₀
    · intro i hi
      exact Finset.prod_nonneg (fun j hj => inv_nonneg.mpr (by
        have hd : 0 ≤ (j : ℝ) - (i : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Ioi.mp hj).le)
        positivity))
    · intro i hi
      apply Finset.prod_le_prod₀
      · intro j hj
        have hd : 0 ≤ (j : ℝ) - (i : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Ioi.mp hj).le)
        positivity
      · intro j hj
        have hd : 0 < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast Finset.mem_Ioi.mp hj)
        exact (inv_le_inv₀ (mul_pos htR hd) (mul_pos ha hd)).2
          (mul_le_mul_of_nonneg_right hat hd.le)
  -- Apply the uniform completed-square estimate to every coordinate.
  have hg : (∏ i : Fin n, gaussianPDFReal 0 t (z i) *
      Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |z i|)) ≤ G ^ n := by
    calc
      _ ≤ ∏ _i : Fin n, G := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
        · intro i hi
          exact gaussian_mul_exp_abs_uniform_le ha hat _ _
      _ = _ := by simp only [Finset.prod_const, Finset.card_fin]
  have hg0 : 0 ≤ ∏ i : Fin n, gaussianPDFReal 0 t (z i) *
      Real.exp (((2 * n : ℕ) : ℝ) / (t : ℝ) * |z i|) :=
    Finset.prod_nonneg (fun i hi => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
  exact (abs_spaced_gaussian_det_div_vandermondes_coordinate_le ht hε hε1 z hz).trans
    (mul_le_mul hp hg hg0 hP)

/-- The exact spaced ordered-bridge prefix weight is uniformly bounded near
coalescence. This combines `PathLaws.exists_uniform_spaced_gaussian_det_div_vandermondes`
with `PathLaws.DL.coalescing_bridge_normalization_reciprocal` for DOV
Section `SS:brownian`. -/
theorem exists_uniform_spaced_bridge_prefix_weight {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ s : ℝ≥0, (s : ℝ) ≤ (T : ℝ) / 2 → ∀ z : Fin n → ℝ, StrictMono z →
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) (T - s) (ε * (j : ℝ))).det /
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det *
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det /
        (Matrix.vandermonde z).det ≤ B := by
  classical
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  obtain ⟨C, hC, hbound⟩ := exists_uniform_spaced_gaussian_det_div_vandermondes
    (n := n) (show 0 < (T : ℝ) / 2 by positivity)
  let L : ℝ := (gaussianPDFReal 0 T 0) ^ n *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
  let N : ℝ → ℝ := fun ε =>
    (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det /
      (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
  -- Reuse the positive normalization and its eventual reciprocal bound.
  obtain ⟨hL, _, hnear⟩ := DL.coalescing_bridge_normalization_reciprocal (n := n) hT
  refine ⟨C * (2 / L), mul_nonneg hC (by positivity), ?_⟩
  filter_upwards [hnear, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε hεN
      hε hε1
  intro s hs z hz
  -- The time restriction supplies the lower duration and positive Vandermondes.
  have hsT : s ≤ T := by
    apply NNReal.coe_le_coe.mp
    linarith [s.coe_nonneg]
  have hr : (T : ℝ) / 2 ≤ ((T - s : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hsT]
    linarith
  have hv : (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ≠ 0 :=
    ne_of_gt (spaced_vandermonde_pos hε)
  have hzv : (Matrix.vandermonde z).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hz.injective
  have hNpos : 0 < N ε := hεN.1
  have hinv : (N ε)⁻¹ ≤ 2 / L := hεN.2
  -- Rewrite the exact ratio as the normalized numerator times the reciprocal normalization.
  have heq :
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) (T - s) (ε * (j : ℝ))).det /
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det *
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det /
        (Matrix.vandermonde z).det =
      ((Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) (T - s) (ε * (j : ℝ))).det /
        ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
          (Matrix.vandermonde z).det)) * (N ε)⁻¹ := by
    dsimp [N]
    field_simp
  rw [heq]
  calc
    _ ≤ |(Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) (T - s) (ε * (j : ℝ))).det /
        ((Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det *
          (Matrix.vandermonde z).det)| * (N ε)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hNpos.le)
    _ ≤ C * (2 / L) :=
      mul_le_mul (hbound (T - s) hr ε hε hε1.le z hz) hinv (by positivity) hC

end PathLaws
