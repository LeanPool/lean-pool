/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobFiniteLaws
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteChamberEntranceDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeFiniteLaw

/-! # Normalized Brownian chamber histories -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

namespace PathLaws

/-- The normalized single observation of the actual entrance history has the
unit-variance Hermite kernel density, by `brownianChamberEntranceHistoryLaw_one`,
`brownianChamberEntranceMeasure_sqrt_scale`, and
`brownianChamberEntranceMeasure_map_hermiteKernel` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownianChamberEntranceHistoryLaw_one_normalized (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) :
    (brownianChamberEntranceHistoryLaw n t 1).map
      (fun Y i => (Y 0).val i / Real.sqrt (t 0 : ℝ)) =
      ((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((Matrix.of fun i j => hermiteKernel n (y i) (y j)).det))).restrict
          {y | StrictMono y} := by
  let a : ℝ := Real.sqrt (t 0 : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (show (0 : ℝ) < t 0 from ht)
  let f : BrownianChamber n → BrownianChamber n := fun x =>
    ⟨fun i => a * x.val i, fun _ _ hij => mul_lt_mul_of_pos_left (x.property hij) ha⟩
  let g : (Fin 1 → BrownianChamber n) → Fin n → ℝ :=
    fun Y i => (Y 0).val i / a
  let h : BrownianChamber n → Fin 1 → BrownianChamber n := fun x _ => x
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval (fun i => measurable_const.mul
      ((measurable_pi_apply i).comp measurable_subtypeVal))
  have hg : Measurable g := by
    dsimp only [g]
    apply Measurable.of_eval
    intro i
    have he : Measurable (fun Y : Fin 1 → BrownianChamber n => (Y 0).val i) :=
      (measurable_pi_apply i).comp (measurable_subtypeVal.comp (measurable_pi_apply 0))
    exact he.div measurable_const
  have hh : Measurable h := Measurable.of_eval (fun _ => measurable_id)
  -- Represent the entrance law at time t as the scaled unit-time law.
  change Measure.map g (brownianChamberEntranceHistoryLaw n t 1) = _
  rw [brownianChamberEntranceHistoryLaw_one n t ht,
    ← brownianChamberEntranceMeasure_sqrt_scale n (t 0) ht]
  change Measure.map g (Measure.map h (Measure.map f (brownianChamberEntranceMeasure n 1))) = _
  rw [Measure.map_map hg hh, Measure.map_map (hg.comp hh) hf]
  -- Inverse scaling cancels and leaves the Hermite entrance density.
  have hc : (g ∘ h) ∘ f = Subtype.val := by
    funext x i
    simp only [Function.comp_apply, g, h, f]
    exact mul_div_cancel_left₀ (x.val i) (ne_of_gt ha)
  rw [hc, brownianChamberEntranceMeasure_map_hermiteKernel]

/-- Brownian transition normalization under division by the later square-root
time, by `gaussianReal_map_div_const` (Adler–van Moerbeke §7, (7.2)). -/
theorem gaussianReal_brownian_time_normalization {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) (x : ℝ) :
    let r := Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)
    ∃ hr : 0 ≤ 1 - r ^ 2,
      (gaussianReal (Real.sqrt (a : ℝ) * x) (b - a)).map
        (fun y => y / Real.sqrt (b : ℝ)) =
      gaussianReal (r * x) ⟨1 - r ^ 2, hr⟩ := by
  intro r
  -- Compute the normalized variance from the square-root time ratio.
  have hb : 0 < b := ha.trans hab
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hr2 : r ^ 2 = (a : ℝ) / (b : ℝ) := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt a.coe_nonneg, Real.sq_sqrt b.coe_nonneg]
  have hr : 0 ≤ 1 - r ^ 2 := by
    rw [hr2, sub_nonneg]
    exact (div_le_one hbR).2 (by exact_mod_cast hab.le)
  refine ⟨hr, ?_⟩
  -- Push the Gaussian itself forward and identify its mean and variance.
  rw [gaussianReal_map_div_const]
  congr 1
  · dsimp [r]
    ring
  · apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub hab.le]
    change ((b : ℝ) - (a : ℝ)) / (Real.sqrt (b : ℝ)) ^ 2 = 1 - r ^ 2
    rw [hr2, Real.sq_sqrt b.coe_nonneg]
    field_simp

/-- The Brownian transition PDF in square-root time coordinates, by
`gaussianPDFReal_mul` (Adler–van Moerbeke §7, (7.2)). -/
theorem gaussianPDFReal_brownian_time_normalization {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) (x y : ℝ) :
    Real.sqrt (b : ℝ) * gaussianPDFReal (Real.sqrt (a : ℝ) * x) (b - a)
        (Real.sqrt (b : ℝ) * y) =
      gaussianPDFReal ((Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) * x) ((b - a) / b) y := by
  -- Apply positive spatial scaling to the Gaussian density.
  have hb : 0 < b := ha.trans hab
  have hbr : (0 : ℝ) < b := hb
  have hs : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbr
  have hv : NNReal.mk ((Real.sqrt (b : ℝ)) ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg _)) *
      (b - a) = (b - a) / b := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div,
      Real.sq_sqrt b.coe_nonneg]
    ring
  have hm : (Real.sqrt (b : ℝ))⁻¹ * (Real.sqrt (a : ℝ) * x) =
      (Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) * x := by ring
  rw [gaussianPDFReal_mul (ne_of_gt hs), abs_of_pos (inv_pos.mpr hs), hv, hm]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul]

/-- The Gaussian transition determinant after square-root time normalization,
by `gaussianPDFReal_brownian_time_normalization` and `Matrix.det_smul`
(Adler–van Moerbeke §7, (7.2)). -/
theorem gaussianDet_brownian_time_normalization {n : ℕ} {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) (x y : Fin n → ℝ) :
    (Real.sqrt (b : ℝ)) ^ n *
      (Matrix.of fun i j : Fin n => gaussianPDFReal (Real.sqrt (a : ℝ) * x i)
        (b - a) (Real.sqrt (b : ℝ) * y j)).det =
    (Matrix.of fun i j : Fin n => gaussianPDFReal
      ((Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) * x i) ((b - a) / b) (y j)).det := by
  -- Scale each entry and extract the common factor from the determinant.
  have hm : (Real.sqrt (b : ℝ)) •
      (Matrix.of fun i j : Fin n => gaussianPDFReal (Real.sqrt (a : ℝ) * x i)
        (b - a) (Real.sqrt (b : ℝ) * y j)) =
    (Matrix.of fun i j : Fin n => gaussianPDFReal
      ((Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) * x i) ((b - a) / b) (y j)) := by
    ext i j
    exact gaussianPDFReal_brownian_time_normalization ha hab (x i) (y j)
  have hd := congrArg Matrix.det hm
  simpa only [Matrix.det_smul, Fintype.card_fin] using hd

/-- A normalized Doob transition has the Gaussian determinant and the
Vandermonde scale product, by `gaussianDet_brownian_time_normalization` and
`vandermonde_det_mul_start` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownianDoob_density_time_normalization {n : ℕ} {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) (x y : Fin n → ℝ) :
    (Real.sqrt (b : ℝ)) ^ n *
      ((Matrix.of fun i j : Fin n => gaussianPDFReal (Real.sqrt (a : ℝ) * x i)
        (b - a) (Real.sqrt (b : ℝ) * y j)).det *
        (Matrix.vandermonde (fun i => Real.sqrt (b : ℝ) * y i)).det /
        (Matrix.vandermonde (fun i => Real.sqrt (a : ℝ) * x i)).det) =
    (Matrix.of fun i j : Fin n => gaussianPDFReal
      ((Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) * x i) ((b - a) / b) (y j)).det *
      (∏ i : Fin n, (Real.sqrt (b : ℝ) / Real.sqrt (a : ℝ)) ^ i.val) *
      (Matrix.vandermonde y).det / (Matrix.vandermonde x).det := by
  -- The Gaussian determinant absorbs the endpoint volume Jacobian.
  have hg := gaussianDet_brownian_time_normalization ha hab x y
  -- The ratio of scaled Vandermondes contributes one ratio per column power.
  have hp : (∏ i : Fin n, (Real.sqrt (b : ℝ) / Real.sqrt (a : ℝ)) ^ i.val) =
      (∏ i : Fin n, (Real.sqrt (b : ℝ)) ^ i.val) /
      (∏ i : Fin n, (Real.sqrt (a : ℝ)) ^ i.val) := by
    simp only [div_pow, Finset.prod_div_distrib]
  have hs : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (show (0 : ℝ) < a from ha)
  have hn : (∏ i : Fin n, (Real.sqrt (a : ℝ)) ^ i.val) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun i _ => pow_pos hs _)
  rw [vandermonde_det_mul_start, vandermonde_det_mul_start, hp, ← hg]
  field_simp

/-- Positive block scaling of the actual entrance history, including its
Jacobian and Doob determinant factors, by
`brownianChamberEntranceHistoryLaw_ambient_density` and
`DL.map_withDensity_positive_block_scale` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownianChamberEntranceHistoryLaw_block_scaled_density (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun i : Fin (k + 1) => t i))
    (a : Fin (k + 1) → ℝ) (ha : ∀ j, 0 < a j) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun Y j i => a j * (Y j).val i) =
    (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
      (fun z => (∏ j, ENNReal.ofReal ((a j ^ n)⁻¹)) * ENNReal.ofReal
        (((∏ i : Fin n, gaussianPDFReal 0 (t 0) (z 0 i / a 0)) *
          (Matrix.vandermonde (fun i => z 0 i / a 0)).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (z 0 j / a 0 - z 0 i / a 0) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))) *
          ∏ l : Fin k,
            ((Matrix.of fun i j : Fin n => gaussianPDFReal (z l.castSucc i / a l.castSucc)
              (t l.succ - t l.castSucc) (z l.succ j / a l.succ)).det *
              (Matrix.vandermonde (fun i => z l.succ i / a l.succ)).det /
              (Matrix.vandermonde (fun i => z l.castSucc i / a l.castSucc)).det))) := by
  let V (x : Fin n → ℝ) := (Matrix.vandermonde x).det
  let H (x : Fin n → ℝ) :=
    (∏ i : Fin n, gaussianPDFReal 0 (t 0) (x i)) * V x *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x j - x i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ)))
  let K (v : ℝ≥0) (x y : Fin n → ℝ) :=
    (Matrix.of fun i j : Fin n => gaussianPDFReal (x i) v (y j)).det
  let W (x : Fin (k + 1) → Fin n → ℝ) :=
    H (x 0) * ∏ l : Fin k, K (t l.succ - t l.castSucc) (x l.castSucc) (x l.succ) *
      V (x l.succ) / V (x l.castSucc)
  -- Establish measurability of the entrance and transition factors.
  have hV : Continuous V := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun x : Fin n → ℝ => x i ^ (j : ℕ))
    fun_prop
  have hK (v : ℝ≥0) : Continuous (Function.uncurry (K v)) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      gaussianPDFReal (p.1 i) v (p.2 j))
    unfold gaussianPDFReal
    fun_prop
  have hH : Measurable H := by
    have hg : Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 (t 0) (x i)) :=
      Finset.measurable_prod _ fun i _ =>
        (measurable_gaussianPDFReal 0 (t 0)).comp (measurable_pi_apply i)
    apply (hg.mul hV.measurable).mul
    exact Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
      ((measurable_pi_apply j).sub (measurable_pi_apply i)).div measurable_const
  have hW : Measurable (fun x => ENNReal.ofReal (W x)) := by
    apply Measurable.ennreal_ofReal
    apply (hH.comp (measurable_pi_apply 0)).mul
    apply Finset.measurable_prod
    intro l _
    have hk := (hK (t l.succ - t l.castSucc)).measurable.comp
      ((measurable_pi_apply (X := fun _ : Fin (k + 1) => Fin n → ℝ) l.castSucc).prodMk
        (measurable_pi_apply l.succ))
    exact (hk.mul (hV.measurable.comp (measurable_pi_apply l.succ))).div
      (hV.measurable.comp (measurable_pi_apply l.castSucc))
  have hc : Measurable (fun Y : Fin (k + 1) → BrownianChamber n => fun j => (Y j).val) :=
    Measurable.of_eval fun j => measurable_subtypeVal.comp (measurable_pi_apply j)
  have hf : Measurable (fun x : Fin (k + 1) → Fin n → ℝ => fun j i => a j * x j i) := by
    fun_prop
  -- Push the actual ambient history density through the block map.
  change Measure.map ((fun x : Fin (k + 1) → Fin n → ℝ => fun j i => a j * x j i) ∘
    (fun Y : Fin (k + 1) → BrownianChamber n => fun j => (Y j).val)) _ = _
  rw [← Measure.map_map hf hc, brownianChamberEntranceHistoryLaw_ambient_density n k t ht hs]
  change Measure.map (fun x : Fin (k + 1) → Fin n → ℝ => fun j i => a j * x j i)
    ((volume.restrict {x | ∀ j, StrictMono (x j)}).withDensity
      (fun x => ENNReal.ofReal (W x))) = _
  exact DL.map_withDensity_positive_block_scale a ha _ hW

private theorem hermite_index_gap_product (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j : ℝ) - (i : ℝ))) =
      ∏ j : Fin n, (j.val.factorial : ℝ) := by
  -- The Vandermonde of consecutive integers evaluates to the superfactorial.
  rw [← Matrix.det_vandermonde]
  cases n with
  | zero => simp
  | succ k =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    change (k.superFactorial : ℝ) = ∏ j : Fin (k + 1), ((fun m : ℕ => (m.factorial : ℝ)) j.val)
    have hp := Fin.prod_univ_eq_prod_range (fun m : ℕ => (m.factorial : ℝ)) (k + 1)
    rw [hp]
    rw [← Nat.cast_prod, Nat.prod_range_succ_factorial]

/-- The entrance density and its square-root time Jacobian equal the unit
Hermite determinant, by `brownian_entrance_density_sqrt_scale` and
`hermiteKernel_det` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownian_entrance_density_hermite_normalization {n : ℕ} (t : ℝ≥0)
    (ht : 0 < t) (y : Fin n → ℝ) :
    (Real.sqrt (t : ℝ)) ^ n *
      ((∏ i : Fin n, gaussianPDFReal 0 t (Real.sqrt (t : ℝ) * y i)) *
        (Matrix.vandermonde (fun i => Real.sqrt (t : ℝ) * y i)).det *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (Real.sqrt (t : ℝ) * y j - Real.sqrt (t : ℝ) * y i) /
            ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) =
      (Matrix.of fun i j => hermiteKernel n (y i) (y j)).det := by
  -- Remove the entrance scaling and its volume Jacobian.
  rw [brownian_entrance_density_sqrt_scale t ht y, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt (pow_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < t from ht)) n)),
    one_mul, hermiteKernel_det]
  -- The index gaps are the factorial product in the Hermite normalization.
  have hgap : (Matrix.vandermonde (fun i : Fin n => (i : ℝ))).det =
      ∏ j : Fin n, (j.val.factorial : ℝ) := by
    rw [Matrix.det_vandermonde, hermite_index_gap_product]
  simp only [Finset.prod_div_distrib, ← Matrix.det_vandermonde, hgap]
  ring

/-- The square-root-time normalized actual chamber history has the Hermite
entrance determinant and normalized Doob transitions, by
`brownianChamberEntranceHistoryLaw_block_scaled_density`,
`brownian_entrance_density_hermite_normalization`, and
`brownianDoob_density_time_normalization` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownianChamberEntranceHistoryLaw_hermite_density (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    (hs : StrictMono (fun i : Fin (k + 1) => t i)) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun Y (j : Fin (k + 1)) i => (Y j).val i / Real.sqrt (t j : ℝ)) =
    (volume.restrict {z : Fin (k + 1) → Fin n → ℝ | ∀ j, StrictMono (z j)}).withDensity
      (fun z => ENNReal.ofReal
        ((Matrix.of fun i j => hermiteKernel n (z 0 i) (z 0 j)).det *
          ∏ l : Fin k,
            ((Matrix.of fun i j : Fin n => gaussianPDFReal
              ((Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) * z l.castSucc i)
              ((t l.succ - t l.castSucc) / t l.succ) (z l.succ j)).det *
              (∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
                Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
              (Matrix.vandermonde (z l.succ)).det /
              (Matrix.vandermonde (z l.castSucc)).det))) := by
  let s (j : Fin (k + 1)) : ℝ := Real.sqrt (t j : ℝ)
  have htj (j : Fin (k + 1)) : 0 < t j := by
    exact ht.trans_le (hs.monotone (Fin.zero_le j))
  have hp (j : Fin (k + 1)) : 0 < s j :=
    Real.sqrt_pos.mpr (show (0 : ℝ) < t j from htj j)
  let a (j : Fin (k + 1)) := (s j)⁻¹
  -- Scale the actual ambient law by the reciprocal square roots.
  have h := brownianChamberEntranceHistoryLaw_block_scaled_density n k t ht hs a
    (fun j => inv_pos.mpr (hp j))
  have hmap : (fun Y : Fin (k + 1) → BrownianChamber n => fun j i =>
      a j * (Y j).val i) =
      (fun (Y : Fin (k + 1) → BrownianChamber n) (j : Fin (k + 1)) i =>
        (Y j).val i / Real.sqrt (t j : ℝ)) := by
    funext Y j i
    simp only [a, s, div_eq_mul_inv, mul_comm]
  rw [hmap] at h
  rw [h]
  -- The block Jacobians are positive and combine into a single real factor.
  apply withDensity_congr_ae
  filter_upwards with z
  simp only [a, inv_pow, inv_inv, div_inv_eq_mul, mul_comm (z _ _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (pow_pos (hp j) n).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => (pow_pos (hp j) n).le)]
  congr 1
  -- Assign the first Jacobian to the entrance and each later one to its transition.
  let H := (∏ i : Fin n, gaussianPDFReal 0 (t 0) (s 0 * z 0 i)) *
    (Matrix.vandermonde (fun i => s 0 * z 0 i)).det *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (s 0 * z 0 j - s 0 * z 0 i) / ((t 0 : ℝ) * ((j : ℝ) - (i : ℝ))))
  let D (l : Fin k) := (Matrix.of fun i j : Fin n => gaussianPDFReal
      (s l.castSucc * z l.castSucc i) (t l.succ - t l.castSucc)
      (s l.succ * z l.succ j)).det *
    (Matrix.vandermonde (fun i => s l.succ * z l.succ i)).det /
    (Matrix.vandermonde (fun i => s l.castSucc * z l.castSucc i)).det
  change (∏ j, s j ^ n) * (H * ∏ l, D l) = _
  rw [Fin.prod_univ_succ]
  calc
    _ = (s 0 ^ n * H) * ∏ l, (s l.succ ^ n * D l) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      have he : s 0 ^ n * H = (Matrix.of fun i j => hermiteKernel n (z 0 i) (z 0 j)).det :=
        brownian_entrance_density_hermite_normalization (t 0) ht (z 0)
      rw [he]
      congr 1
      apply Finset.prod_congr rfl
      intro l _
      exact brownianDoob_density_time_normalization (htj l.castSucc)
        (hs l.castSucc_lt_succ) (z l.castSucc) (z l.succ)

/-- The Vandermonde column scale equals one factor per ordered pair, by
`Fin.card_Iio` (Adler–van Moerbeke §7, (7.2)). -/
theorem hermite_vandermonde_scale_product (n : ℕ) (c : ℝ) :
    (∏ i : Fin n, c ^ i.val) = ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c := by
  -- Count each ordered pair by its upper coordinate, then interchange indices.
  calc
    _ = ∏ j : Fin n, ∏ i ∈ Finset.Iio j, c := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [Finset.prod_const, Fin.card_Iio]
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, c := by
      apply Finset.prod_comm'
      intro j i
      simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]

/-- The normalized Brownian variance is `1 - r²`, by the square-root
identity and positive time ordering (Adler–van Moerbeke §7, (7.2)). -/
theorem brownian_normalized_variance {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) :
    (((b - a) / b : ℝ≥0) : ℝ) =
      1 - (Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) ^ 2 := by
  -- Square the ratio and evaluate the nonnegative time difference.
  have hb : (0 : ℝ) < b := ha.trans hab
  rw [NNReal.coe_div, NNReal.coe_sub hab.le, div_pow,
    Real.sq_sqrt a.coe_nonneg, Real.sq_sqrt b.coe_nonneg]
  field_simp

/-- The square-root time ratio is the exponential of the negative difference
of the half-log clocks, by `Real.log_sqrt` (Adler–van Moerbeke §7, (7.2)). -/
theorem brownian_normalized_correlation_clock {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ) =
      Real.exp (-(Real.log (b : ℝ) / 2 - Real.log (a : ℝ) / 2)) := by
  -- Exponentiating each half-log returns the positive square root.
  have he (u : ℝ≥0) (hu : 0 < u) : Real.exp (Real.log (u : ℝ) / 2) = Real.sqrt u := by
    rw [← Real.log_sqrt u.coe_nonneg, Real.exp_log]
    exact Real.sqrt_pos.mpr (show (0 : ℝ) < u from hu)
  rw [show -(Real.log (b : ℝ) / 2 - Real.log (a : ℝ) / 2) =
    Real.log (a : ℝ) / 2 - Real.log (b : ℝ) / 2 by ring, Real.exp_sub, he a ha, he b hb]

/-- The empty normalized entrance history is the point mass at the empty
history, by `brownianChamberEntranceHistoryLaw_ambient_empty`. -/
theorem brownianChamberEntranceHistoryLaw_normalized_empty (n : ℕ) (t : ℕ → ℝ≥0) :
    (brownianChamberEntranceHistoryLaw n t 0).map
      (fun Y (j : Fin 0) i => (Y j).val i / Real.sqrt (t j : ℝ)) =
        Measure.dirac (Fin.elim0 : Fin 0 → Fin n → ℝ) := by
  -- There are no coordinates to scale.
  rw [brownianChamberEntranceHistoryLaw, Measure.map_dirac]
  congr 1
  funext j
  exact Fin.elim0 j

end PathLaws
