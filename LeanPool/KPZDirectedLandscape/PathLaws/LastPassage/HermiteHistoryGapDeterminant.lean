/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteChamberHistoryDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteGaussianTransition
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.Andreief
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedChamberIntegral

/-! Determinant integration for normalized Hermite chamber histories. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws

/-- Andréief's determinant convolution, in the form needed for the finite
algebra underlying Adler–van Moerbeke §7.1. As in
`det_integral_mul_eq_integral_det_mul`, cross-integrability also gives
integrability of the product of determinants. -/
theorem integral_det_products_eq_factorial_det {n : ℕ} {E : Type*}
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (f g : Fin n → E → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    Integrable (fun x : Fin n → E =>
      (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det)
      (Measure.pi fun _ : Fin n => μ) ∧
    (∫ x : Fin n → E, (Matrix.of fun i j => f i (x j)).det *
      (Matrix.of fun i j => g i (x j)).det ∂(Measure.pi fun _ : Fin n => μ)) =
      (n.factorial : ℝ) * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det := by
  -- Transpose the second determinant in the accepted Andréief identity.
  have h := det_integral_mul_eq_integral_det_mul μ f g hf hg hfg
  dsimp only at h
  have ht (x : Fin n → E) : (Matrix.of fun i j => g j (x i)).det =
      (Matrix.of fun i j => g i (x j)).det := Matrix.det_transpose _
  change Integrable (fun x : Fin n → E =>
    (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g j (x i)).det) _ ∧
    (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      (∫ x : Fin n → E, (Matrix.of fun i j => f i (x j)).det *
        (Matrix.of fun i j => g j (x i)).det ∂(Measure.pi fun _ : Fin n => μ)) / _ at h
  simp_rw [ht] at h
  refine ⟨h.1, ?_⟩
  exact ((div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp h.2.symm).trans (mul_comm
    _ _)

/-- Andréief's identity on the strict ordered chamber, using
`integral_strictMono_eq_integral_div_factorial` and
`integral_det_products_eq_factorial_det`, in the finite derivation for the
downstream Adler–van Moerbeke §7.1 Fredholm formula. -/
theorem integral_strictMono_det_products {n : ℕ} (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x)) :
    IntegrableOn (fun x : Fin n → ℝ =>
      (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det)
      {x | StrictMono x} ∧
    (∫ x in {x : Fin n → ℝ | StrictMono x},
      (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det) =
      (Matrix.of fun i j => ∫ x, f i x * g j x).det := by
  classical
  -- The product of determinants is integrable by the scalar assumptions.
  have ha := integral_det_products_eq_factorial_det (volume : Measure ℝ) f g hf hg hfg
  have hp (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
      (Matrix.of fun i j => f i (x (σ j))).det *
          (Matrix.of fun i j => g i (x (σ j))).det =
        (Matrix.of fun i j => f i (x j)).det *
          (Matrix.of fun i j => g i (x j)).det := by
    -- Permuting columns introduces the same sign twice.
    change ((Matrix.of fun i j => f i (x j)).submatrix id σ).det *
      ((Matrix.of fun i j => g i (x j)).submatrix id σ).det = _
    rw [Matrix.det_permute', Matrix.det_permute']
    have hs : (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    change (((Equiv.Perm.sign σ : ℤ) : ℝ) * _) *
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * _) = _
    rw [mul_mul_mul_comm, hs, one_mul]
  -- The accepted sector decomposition supplies precisely one factorial.
  have hc := integral_strictMono_eq_integral_div_factorial
    (fun x : Fin n → ℝ => (Matrix.of fun i j => f i (x j)).det *
      (Matrix.of fun i j => g i (x j)).det) ha.1 hp
  refine ⟨hc.1, ?_⟩
  rw [hc.2]
  change (∫ x : Fin n → ℝ, (Matrix.of fun i j => f i (x j)).det *
    (Matrix.of fun i j => g i (x j)).det ∂(Measure.pi fun _ : Fin n => volume)) /
    (n.factorial : ℝ) = _
  rw [ha.2]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- The one-time Hermite kernel with an upper cutoff reduces to a determinant
of scalar cutoff integrals, by `hermiteKernel_det_eq_sq` and
`integral_strictMono_det_products` (Adler–van Moerbeke §7.1). -/
theorem integral_hermiteKernel_cutoff {n : ℕ} (a : ℝ) :
    (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Iic a)) ∧
    IntegrableOn (fun x : Fin n → ℝ =>
      (∏ j : Fin n, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) *
        (Matrix.of fun i j => hermiteKernel n (x i) (x j)).det)
      {x | StrictMono x} ∧
    (∫ x in {x : Fin n → ℝ | StrictMono x},
      (∏ j : Fin n, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) *
        (Matrix.of fun i j => hermiteKernel n (x i) (x j)).det) =
      (Matrix.of fun i j : Fin n => ∫ x in Set.Iic a, hermiteMode i x * hermiteMode j x).det := by
  classical
  let m : ℝ → ℝ := Set.indicator (Set.Iic a) (fun _ => 1)
  have hmask (i j : Fin n) (x : ℝ) :
      (m x * hermiteMode i x) * hermiteMode j x =
        (Set.Iic a).indicator (fun y => hermiteMode i y * hermiteMode j y) x := by
    rw [mul_assoc]
    simpa only [m, one_mul] using (Set.indicator_mul_left (i := x) (Set.Iic a)
      (fun _ => (1 : ℝ)) (fun y => hermiteMode i y * hermiteMode j y)).symm
  -- Restrict the orthonormal mode products to the scalar cutoff.
  have hi (i j : Fin n) : Integrable (fun x => (m x * hermiteMode i x) * hermiteMode j x) := by
    simpa only [hmask] using
      (hermiteMode_orthonormal i j).1.indicator (measurableSet_Iic : MeasurableSet (Set.Iic a))
  have hc := integral_strictMono_det_products
    (fun i x => m x * hermiteMode i x) (fun i => hermiteMode i)
    (fun i => (measurable_const.indicator measurableSet_Iic).mul (by
      unfold hermiteMode ProbabilityTheory.gaussianPDFReal; fun_prop))
    (fun i => by unfold hermiteMode ProbabilityTheory.gaussianPDFReal; fun_prop) hi
  have he (x : Fin n → ℝ) :
      (Matrix.of fun (i j : Fin n) => m (x j) * hermiteMode i (x j)).det *
        (Matrix.of fun (i j : Fin n) => hermiteMode i (x j)).det =
      (∏ j, m (x j)) * (Matrix.of fun i j => hermiteKernel n (x i) (x j)).det := by
    -- Pull cutoff factors from the columns, then identify the kernel square.
    change (Matrix.of fun (i j : Fin n) => m (x j) *
      (Matrix.of fun (i j : Fin n) => hermiteMode i (x j)) i j).det * _ = _
    rw [Matrix.det_mul_row, hermiteKernel_det_eq_sq]
    have ht : (Matrix.of fun (i j : Fin n) => hermiteMode i (x j)).det =
        (Matrix.of fun (i j : Fin n) => hermiteMode j (x i)).det := by
      exact Matrix.det_transpose _
    rw [ht]
    ring
  have hm (i j : Fin n) :
      (∫ x, (m x * hermiteMode i x) * hermiteMode j x) =
        ∫ x in Set.Iic a, hermiteMode i x * hermiteMode j x := by
    -- The scalar indicator integral is the integral on the cutoff.
    simp only [hmask, integral_indicator measurableSet_Iic]
  simp_rw [he] at hc
  exact ⟨fun i j => (hermiteMode_orthonormal i j).1.integrableOn, by
    simpa only [hm, m] using hc⟩

/-- The upper-cutoff probability for one normalized observation of the actual
Brownian chamber history is the finite Hermite determinant, by
`brownianChamberEntranceHistoryLaw_one_normalized` and
`integral_hermiteKernel_cutoff` (Adler–van Moerbeke §7.1). -/
theorem brownianChamberEntranceHistoryLaw_one_gap (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (a : ℝ) :
    (∀ i j : Fin n, IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) (Set.Iic a)) ∧
    ((brownianChamberEntranceHistoryLaw n t 1).map
      (fun Y i => (Y 0).val i / Real.sqrt (t 0 : ℝ))) {x | ∀ i, x i ≤ a} =
      ENNReal.ofReal ((Matrix.of fun i j : Fin n =>
        ∫ x in Set.Iic a, hermiteMode i x * hermiteMode j x).det) := by
  classical
  let S : Set (Fin n → ℝ) := {x | ∀ i, x i ≤ a}
  let C : Set (Fin n → ℝ) := {x | StrictMono x}
  let d : (Fin n → ℝ) → ℝ := fun x =>
    (Matrix.of fun i j => hermiteKernel n (x i) (x j)).det
  -- The cutoff event is measurable and the kernel determinant is nonnegative.
  have hS : MeasurableSet S := by
    simpa [S, Set.ofPred_forall, Set.preimage, Set.Iic] using
      (MeasurableSet.iInter fun i : Fin n => (measurable_pi_apply i) (measurableSet_Iic :
        MeasurableSet (Set.Iic a)))
  have hC : MeasurableSet C := measurableSet_brownian_chamber n
  have hd : ∀ x, 0 ≤ d x := by
    intro x
    rw [show d x = _ from hermiteKernel_det_eq_sq n x]
    exact sq_nonneg _
  have hc := (integral_hermiteKernel_cutoff (n := n) a).2
  -- The product of scalar indicators is the indicator of the full cutoff event.
  have hind (x : Fin n → ℝ) :
      (∏ j : Fin n, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) * d x =
        S.indicator d x := by
    have hpi : Set.pi Set.univ (fun _ : Fin n => Set.Iic a) = S := by
      ext y
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, S, Set.mem_ofPred_eq]
    have hone : (1 : ℝ → ℝ) = fun _ => (1 : ℝ) := funext fun y => Pi.one_apply y
    have hp : S.indicator (1 : (Fin n → ℝ) → ℝ) x =
        ∏ j : Fin n, Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j) := by
      simpa only [Finset.coe_univ, hpi, hone] using
        Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ (fun _ : Fin n => Set.Iic a) x
    rw [← hp]
    simpa only [Pi.one_apply, one_mul] using
      (Set.indicator_mul_left (i := x) S (1 : (Fin n → ℝ) → ℝ) d).symm
  change IntegrableOn (fun x => (∏ j : Fin n,
    Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) * d x) C ∧
    (∫ x in C, (∏ j : Fin n,
      Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) * d x) = _ at hc
  rw [show (fun x => (∏ j : Fin n,
    Set.indicator (Set.Iic a) (fun _ : ℝ => (1 : ℝ)) (x j)) * d x) = S.indicator d from funext hind]
      at hc
  refine ⟨fun i j => (hermiteMode_orthonormal i j).1.integrableOn, ?_⟩
  -- Apply the actual normalized history density and convert its nonnegative
  -- density integral to the real integral computed above.
  rw [brownianChamberEntranceHistoryLaw_one_normalized n t ht]
  change ((volume : Measure (Fin n → ℝ)).withDensity (fun x => ENNReal.ofReal (d x))).restrict C S
    = _
  rw [Measure.restrict_apply hS, withDensity_apply _ (hS.inter hC)]
  have hint : IntegrableOn d (S ∩ C) := by
    change Integrable d ((volume : Measure (Fin n → ℝ)).restrict (S ∩ C))
    rw [← Measure.restrict_restrict hS]
    exact (integrable_indicator_iff hS).1 hc.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hd)]
  congr 1
  rw [← hc.2, integral_indicator hS, Measure.restrict_restrict hS]

/-- Consecutive normalization factors telescope by `Finset.prod_div_distrib`
and the two decompositions of a range product. Only the denominators
must be nonzero. -/
theorem hermite_history_telescope (v : ℕ → ℝ) (k : ℕ)
    (hv : ∀ i < k, v i ≠ 0) :
    v 0 * (∏ i ∈ Finset.range k, v (i + 1) / v i) = v k := by
  -- Both shifted products extend to the same range product.
  have hdenom : (∏ i ∈ Finset.range k, v i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hv i (Finset.mem_range.mp hi)
  rw [Finset.prod_div_distrib, ← mul_div_assoc, mul_comm (v 0),
    ← Finset.prod_range_succ' v k, Finset.prod_range_succ]
  exact mul_div_cancel_left₀ _ hdenom

/-- The intermediate Vandermonde ratios in
`brownianChamberEntranceHistoryLaw_hermite_density` leave only the endpoint
factors, by `hermite_history_telescope` (Adler–van Moerbeke §7.1). -/
theorem hermite_history_vandermonde_telescope {n k : ℕ}
    (z : Fin (k + 1) → Fin n → ℝ) (hz : ∀ j, StrictMono (z j))
    (b : Fin k → ℝ) :
    (Matrix.vandermonde (z 0)).det ^ 2 *
      (∏ l : Fin k, b l * (Matrix.vandermonde (z l.succ)).det /
        (Matrix.vandermonde (z l.castSucc)).det) =
      (Matrix.vandermonde (z 0)).det * (Matrix.vandermonde (z (Fin.last k))).det *
        ∏ l : Fin k, b l := by
  classical
  let v (i : ℕ) : ℝ := if h : i < k + 1 then (Matrix.vandermonde (z ⟨i, h⟩)).det else 1
  have hv (i : ℕ) (hi : i < k) : v i ≠ 0 := by
    simp only [v, dite_eq_left (show i < k + 1 by omega)]
    exact ne_of_gt (vandermonde_det_pos_of_strictMono _ (hz _))
  have ht := hermite_history_telescope v k hv
  have hprod : (∏ l : Fin k, (Matrix.vandermonde (z l.succ)).det /
      (Matrix.vandermonde (z l.castSucc)).det) =
      ∏ i ∈ Finset.range k, v (i + 1) / v i := by
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    simp [v, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have hends : v 0 = (Matrix.vandermonde (z 0)).det ∧
      v k = (Matrix.vandermonde (z (Fin.last k))).det := by
    simp [v, Fin.last]
  rw [hends.1, hends.2, ← hprod] at ht
  -- Separate the transition determinants and cancel every internal ratio.
  simp_rw [mul_div_assoc]
  rw [Finset.prod_mul_distrib]
  calc
    _ = (Matrix.vandermonde (z 0)).det *
        ((Matrix.vandermonde (z 0)).det *
          ∏ l : Fin k, (Matrix.vandermonde (z l.succ)).det /
            (Matrix.vandermonde (z l.castSucc)).det) * ∏ l : Fin k, b l := by ring
    _ = _ := by rw [ht]

/-- The normalized history density has only endpoint Vandermonde factors,
by `brownianChamberEntranceHistoryLaw_hermite_density`, `hermiteKernel_det`,
and `hermite_history_vandermonde_telescope` (Adler–van Moerbeke §7.1). -/
theorem brownianChamberEntranceHistoryLaw_hermite_endpoint_density (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun i : Fin (k + 1) => t i)) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun Y (j : Fin (k + 1)) i => (Y j).val i / Real.sqrt (t j : ℝ)) =
    (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
      (fun z => ENNReal.ofReal
        (((∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z 0 i)) *
          (∏ j : Fin n, ((j.val.factorial : ℕ) : ℝ))⁻¹) *
          (Matrix.vandermonde (z 0)).det *
          (Matrix.vandermonde (z (Fin.last k))).det *
          ∏ l : Fin k,
            ((Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal
              ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
              ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j)).det *
              (∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
                Real.sqrt (t l.castSucc : ℝ)) ^ i.val)))) := by
  classical
  rw [brownianChamberEntranceHistoryLaw_hermite_density n k t ht hs]
  apply withDensity_congr_ae
  have hc : MeasurableSet {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)} := by
    simpa only [Set.ofPred_forall, Set.preimage, Set.mem_ofPred_eq] using
      (MeasurableSet.iInter fun j : Fin (k + 1) =>
        (measurable_pi_apply j) (measurableSet_brownian_chamber n))
  filter_upwards [ae_restrict_mem hc] with z hz
  -- The entrance determinant supplies the squared initial Vandermonde.
  rw [hermiteKernel_det]
  congr 1
  -- The strict chamber makes all denominators nonzero; the ratios telescope.
  have hv := hermite_history_vandermonde_telescope z hz
    (fun l => (Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
      ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j)).det *
      (∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
        Real.sqrt (t l.castSucc : ℝ)) ^ i.val))
  calc
    _ = ((∏ i : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (z 0 i)) *
        (∏ j : Fin n, ((j.val.factorial : ℕ) : ℝ))⁻¹) *
        ((Matrix.vandermonde (z 0)).det ^ 2 * ∏ l : Fin k,
          (((Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal
            ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
            ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j)).det *
            (∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
              Real.sqrt (t l.castSucc : ℝ)) ^ i.val)) *
            (Matrix.vandermonde (z l.succ)).det /
            (Matrix.vandermonde (z l.castSucc)).det)) := by ring
    _ = _ := by rw [hv]; ring

/-- A Gaussian transition determinant factors into its density relative to
unit Gaussian measure, by `Matrix.det_mul_row` and
`ProbabilityTheory.gaussianPDFReal_pos` (Adler–van Moerbeke §7.1). -/
theorem gaussian_transition_det_relative {n : ℕ} (r : ℝ) (s : ℝ≥0)
    (x y : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal (r * x i) s (y j)).det =
      (∏ j : Fin n, ProbabilityTheory.gaussianPDFReal 0 1 (y j)) *
        (Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal (r * x i) s (y j) /
          ProbabilityTheory.gaussianPDFReal 0 1 (y j)).det := by
  classical
  -- Factor the strictly positive unit Gaussian density from each column.
  have he : (Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal (r * x i) s (y j)) =
      Matrix.of (fun i j : Fin n => ProbabilityTheory.gaussianPDFReal 0 1 (y j) *
        (Matrix.of fun i j : Fin n => ProbabilityTheory.gaussianPDFReal (r * x i) s (y j) /
          ProbabilityTheory.gaussianPDFReal 0 1 (y j)) i j) := by
    ext i j
    simp only [Matrix.of_apply]
    field_simp [ne_of_gt (ProbabilityTheory.gaussianPDFReal_pos 0 1 (y j) (by norm_num))]
  rw [he, Matrix.det_mul_row]

open Polynomial ProbabilityTheory

/-- The polynomial part of the unit-variance Hermite mode in
Adler–van Moerbeke (7.2), normalized against the unit Gaussian. -/
noncomputable def hermitePolynomialMode (j : ℕ) (x : ℝ) : ℝ :=
  aeval x (hermite j) / Real.sqrt (j.factorial : ℝ)

/-- The determinant of the normalized polynomial modes is the Vandermonde
with the column normalizations from (7.2), by `hermiteMode_det`. -/
theorem hermitePolynomialMode_det (n : ℕ) (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => hermitePolynomialMode j (x i)).det =
      (∏ j : Fin n, (Real.sqrt (j.val.factorial : ℝ))⁻¹) *
      (Matrix.vandermonde x).det := by
  -- Factor the Gaussian square root from each row of the accepted mode matrix.
  have he : (Matrix.of fun i j : Fin n => hermiteMode j (x i)) =
      Matrix.of (fun i j : Fin n => Real.sqrt (gaussianPDFReal 0 1 (x i)) *
        (Matrix.of fun i j : Fin n => hermitePolynomialMode j (x i)) i j) := by
    ext i j
    simp only [Matrix.of_apply, hermiteMode, hermitePolynomialMode, div_eq_mul_inv]
    ring
  have h := hermiteMode_det n x
  rw [he, Matrix.det_mul_column] at h
  -- Each Gaussian square root is positive, so their product cancels.
  have hp : 0 < ∏ i : Fin n, Real.sqrt (gaussianPDFReal 0 1 (x i)) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.2 (gaussianPDFReal_pos 0 1 (x i) (by norm_num))
  apply (mul_left_cancel₀ hp.ne')
  simpa only [mul_assoc] using h

/-- The normalized history density is a chain of relative Gaussian
transition determinants with normalized polynomial endpoint determinants.
The volume density includes one unit Gaussian factor per coordinate at
each time. This rewrites
`brownianChamberEntranceHistoryLaw_hermite_endpoint_density` for the
finite integration step preceding Adler–van Moerbeke §7.1. -/
theorem brownianChamberEntranceHistoryLaw_hermite_polynomial_density (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun i : Fin (k + 1) => t i)) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun Y (j : Fin (k + 1)) i => (Y j).val i / Real.sqrt (t j : ℝ)) =
    (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
      (fun z => ENNReal.ofReal
        ((∏ l : Fin (k + 1), ∏ j : Fin n, gaussianPDFReal 0 1 (z l j)) *
          ((Matrix.of fun i j : Fin n => hermitePolynomialMode j (z 0 i)).det *
            (Matrix.of fun i j : Fin n => hermitePolynomialMode j (z (Fin.last k) i)).det) *
          (∏ l : Fin k, (Matrix.of fun i j : Fin n => gaussianPDFReal
            ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
            ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j) /
            gaussianPDFReal 0 1 (z l.succ j)).det) *
          (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
            Real.sqrt (t l.castSucc : ℝ)) ^ i.val))) := by
  classical
  rw [brownianChamberEntranceHistoryLaw_hermite_endpoint_density n k t ht hs]
  apply withDensity_congr_ae
  filter_upwards with z
  congr 1
  -- The two endpoint determinants together give the reciprocal factorials.
  have hfac : (∏ j : Fin n, (Real.sqrt (j.val.factorial : ℝ))⁻¹) *
      (∏ j : Fin n, (Real.sqrt (j.val.factorial : ℝ))⁻¹) =
      (∏ j : Fin n, (j.val.factorial : ℝ))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  -- Pull the later Gaussian factors out of the bridges and join them
  -- to the initial Gaussian factors in time order.
  simp_rw [gaussian_transition_det_relative, hermitePolynomialMode_det]
  rw [Fin.prod_univ_succ]
  simp_rw [Finset.prod_mul_distrib]
  linear_combination
    -((∏ j : Fin n, gaussianPDFReal 0 1 (z 0 j)) *
      (∏ l : Fin k, ∏ j : Fin n, gaussianPDFReal 0 1 (z l.succ j)) *
      (Matrix.vandermonde (z 0)).det * (Matrix.vandermonde (z (Fin.last k))).det *
      (∏ l : Fin k, (Matrix.of fun i j : Fin n => gaussianPDFReal
        ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
        ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j) /
        gaussianPDFReal 0 1 (z l.succ j)).det) *
      (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
        Real.sqrt (t l.castSucc : ℝ)) ^ i.val)) * hfac

/-- The polynomial mode products transfer to the unit Gaussian on each
measurable restriction, by `hermiteMode_orthonormal` and
`setIntegral_withDensity_eq_setIntegral_toReal_smul` (Adler–van Moerbeke (7.2)). -/
theorem integral_hermitePolynomialMode_restrict (i j : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    IntegrableOn (fun x => hermiteMode i x * hermiteMode j x) S ∧
    IntegrableOn (fun x => hermitePolynomialMode i x * hermitePolynomialMode j x)
      S (gaussianReal 0 1) ∧
    (∫ x in S, hermitePolynomialMode i x * hermitePolynomialMode j x ∂gaussianReal 0 1) =
      ∫ x in S, hermiteMode i x * hermiteMode j x := by
  -- The two square-root densities in the volume modes give one Gaussian density.
  have he (x : ℝ) : (gaussianPDF 0 1 x).toReal •
      (hermitePolynomialMode i x * hermitePolynomialMode j x) = hermiteMode i x * hermiteMode j x
        := by
    rw [toReal_gaussianPDF, smul_eq_mul]
    unfold hermiteMode hermitePolynomialMode
    have h := Real.mul_self_sqrt (gaussianPDFReal_nonneg 0 1 x)
    simp only [div_eq_mul_inv]
    nth_rw 1 [← h]
    ring
  -- Transfer both integrability and the integral through the restricted density.
  have hfin : ∀ᵐ x ∂(volume.restrict S), gaussianPDF 0 1 x < ∞ :=
    ae_of_all _ fun _ => gaussianPDF_lt_top
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine ⟨(hermiteMode_orthonormal i j).1.integrableOn, ?_, ?_⟩
  · rw [IntegrableOn, restrict_withDensity hS, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) hfin]
    simp_rw [he]
    exact (hermiteMode_orthonormal i j).1.integrableOn
  · rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1) hfin _ hS]
    simp_rw [he]

/-- For one grid point the actual gap probability is the determinant of the
polynomial-mode cutoff integrals against the unit Gaussian, by
`brownianChamberEntranceHistoryLaw_one_gap` and
`integral_hermitePolynomialMode_restrict` (Adler–van Moerbeke §7.1). -/
theorem brownianChamberEntranceHistoryLaw_one_gaussian_gap (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (a : ℝ) :
    (∀ i j : Fin n, IntegrableOn (fun x => hermitePolynomialMode i x * hermitePolynomialMode j x)
      (Set.Iic a) (gaussianReal 0 1)) ∧
    ((brownianChamberEntranceHistoryLaw n t 1).map
      (fun Y i => (Y 0).val i / Real.sqrt (t 0 : ℝ))) {x | ∀ i, x i ≤ a} =
      ENNReal.ofReal ((Matrix.of fun i j : Fin n =>
        ∫ x in Set.Iic a, hermitePolynomialMode i x * hermitePolynomialMode j x
          ∂gaussianReal 0 1).det) := by
  -- Rewrite every scalar entry of the checked one-time determinant.
  have h (i j : Fin n) := integral_hermitePolynomialMode_restrict i j
    (measurableSet_Iic (a := a))
  refine ⟨fun i j => (h i j).2.1, (brownianChamberEntranceHistoryLaw_one_gap n t ht a).2.trans ?_⟩
  congr 2
  ext i j
  exact (h i j).2.2.symm

/-- The relative Gaussian transition is symmetric by
`gaussian_transition_detailed_balance` and positivity of the reference density. -/
theorem gaussian_relative_density_symm (r x y : ℝ) (hr : r ^ 2 < 1) :
    let s : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    gaussianPDFReal (r * y) s x / gaussianPDFReal 0 1 x =
      gaussianPDFReal (r * x) s y / gaussianPDFReal 0 1 y := by
  -- The standard-Gaussian denominators are strictly positive.
  have h (z : ℝ) : gaussianPDFReal 0 1 z ≠ 0 :=
    (gaussianPDFReal_pos 0 1 z (by norm_num)).ne'
  exact (div_eq_div_iff (h x) (h y)).2 (by
    simpa only [mul_comm] using (gaussian_transition_detailed_balance r x y hr).symm)

/-- The polynomial modes of (7.2) are orthonormal for the unit Gaussian,
by `integral_hermitePolynomialMode_restrict` and `hermiteMode_orthonormal`. -/
theorem hermitePolynomialMode_orthonormal (i j : ℕ) :
    Integrable (fun x => hermitePolynomialMode i x * hermitePolynomialMode j x)
      (gaussianReal 0 1) ∧
    (∫ x, hermitePolynomialMode i x * hermitePolynomialMode j x ∂gaussianReal 0 1) =
      if i = j then 1 else 0 := by
  -- The full-space restriction transfers the checked volume inner product.
  have h := integral_hermitePolynomialMode_restrict i j MeasurableSet.univ
  simp only [IntegrableOn, Measure.restrict_univ] at h
  exact ⟨h.2.1, h.2.2.trans (hermiteMode_orthonormal i j).2⟩

end PathLaws
