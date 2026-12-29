/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianHermiteMultiplierOverlaps

/-! Bounded multiplier estimates for Hermite Gaussian transitions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws


/-- A weighted terminal chamber integral equals the determinant of the
weighted pairings, by `integral_hermite_terminal_det`. -/
theorem integral_hermite_multiplier_terminal_det {n : ℕ}
    (f : Fin n → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hq : Measurable q)
    (hi : ∀ i j, Integrable (fun y => (f i y * q y) * hermitePolynomialMode (j : Fin n) y)
      (gaussianReal 0 1)) :
    let F := fun y : Fin n → ℝ => (∏ j, gaussianPDFReal 0 1 (y j)) *
      ((Matrix.of fun i j => f i (y j) * q (y j)).det *
        (Matrix.of fun i j : Fin n => hermitePolynomialMode i (y j)).det)
    IntegrableOn F {y | StrictMono y} ∧
    (∫ y in {y | StrictMono y}, F y) =
      (Matrix.of fun i j : Fin n =>
        ∫ y, (f i y * q y) * hermitePolynomialMode j y ∂gaussianReal 0 1).det := by
  -- Treat the weighted overlap as the input to the accepted chamber identity.
  have h := integral_hermite_terminal_det (fun i y => f i y * q y)
    Set.univ MeasurableSet.univ (fun i => (hf i).mul hq) (fun i j => (hi i j).integrableOn)
  simpa only [Set.indicator_univ, Measure.restrict_univ] using h

/-- A weighted first-slice chamber integration gives the determinant of
weighted Gaussian overlaps, by `integral_hermite_history_first_slice`. -/
theorem integral_hermite_multiplier_history_first_slice {n m : ℕ}
    (r : ℝ) (hr : r ^ 2 < 1) (f : Fin n → ℝ → ℝ) (q : ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hq : Measurable q)
    (W : (Fin (m + 1) → Fin n → ℝ) → ℝ)
    (hi : ∀ i x, Integrable (fun y => f i y * q y)
      (gaussianReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩)) :
    let μ := (volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}
    let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    let F := fun z : Fin (m + 2) → Fin n → ℝ =>
      ((∏ j, gaussianPDFReal 0 1 (z 0 j)) *
        ((Matrix.of fun i j => f i (z 0 j) * q (z 0 j)).det *
          (Matrix.of fun i j => gaussianPDFReal (r * z 0 j) v (z 1 i) /
            gaussianPDFReal 0 1 (z 1 i)).det)) * W (fun j => z j.succ)
    let G := fun z : Fin (m + 1) → Fin n → ℝ =>
      (Matrix.of fun i j => ∫ y, f i y * q y ∂gaussianReal (r * z 0 j) v).det * W z
    Integrable F (Measure.pi fun _ => μ) →
      Integrable G (Measure.pi fun _ => μ) ∧
      (∫ z, F z ∂(Measure.pi fun _ => μ)) = ∫ z, G z ∂(Measure.pi fun _ => μ) := by
  -- Apply the accepted first-slice Fubini step to weighted overlaps.
  have h := integral_hermite_history_first_slice r hr (fun i y => f i y * q y)
    Set.univ MeasurableSet.univ (fun i => (hf i).mul hq) W
    (fun i x => (hi i x).integrableOn)
  simpa only [Set.indicator_univ, Measure.restrict_univ] using h

private noncomputable def multiplierReference (n k : ℕ) : Measure (Fin (k + 1) → Fin n → ℝ) :=
  Measure.pi fun _ => volume.restrict {x | StrictMono x}

private noncomputable def multiplierBridge {n : ℕ} (r : ℝ) (v : ℝ≥0) (_hv : 0 < v) (x y : Fin n
  → ℝ) : ℝ :=
  (Matrix.of fun i j => gaussianPDFReal (r * x j) v (y i) / gaussianPDFReal 0 1 (y i)).det

private noncomputable def multiplierWeight {n : ℕ} (r : ℕ → ℝ) (v : ℕ → ℝ≥0) (hv : ∀ p, 0 < v p)
    (q : ℕ → ℝ → ℝ) (f : ℕ → Fin n → ℝ → ℝ) (p : ℕ) {k : ℕ}
    (z : Fin (k + 1) → Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => f p i (z 0 j) * q p (z 0 j)).det *
    ((∏ l, ∏ j, gaussianPDFReal 0 1 (z l j)) *
      ((Matrix.of fun (i : Fin n) j => hermitePolynomialMode i (z (Fin.last k) j)).det *
        ∏ l : Fin k,
          (multiplierBridge (r (p + l.val)) (v (p + l.val)) (hv _) (z l.castSucc) (z l.succ) *
            ∏ j, q (p + l.val + 1) (z l.succ j))))

private theorem multiplierWeight_integral {n : ℕ} (r : ℕ → ℝ) (hr : ∀ p, (r p) ^ 2 < 1)
    (q : ℕ → ℝ → ℝ) (hq : ∀ p, Measurable (q p))
    (f : ℕ → Fin n → ℝ → ℝ) (hm : ∀ p i, Measurable (f p i))
    (hf : ∀ p i x,
      Integrable (fun y => f p i y * q p y)
        (gaussianReal (r p * x) ⟨1 - (r p) ^ 2, (sub_pos.mpr (hr p)).le⟩) ∧
      f (p + 1) i x = ∫ y, f p i y * q p y
        ∂gaussianReal (r p * x) ⟨1 - (r p) ^ 2, (sub_pos.mpr (hr p)).le⟩)
    (hT : ∀ p i j, Integrable (fun y => (f p i y * q p y) * hermitePolynomialMode (j : Fin n) y)
      (gaussianReal 0 1)) (k p : ℕ) :
    let v : ℕ → ℝ≥0 := fun l => ⟨1 - (r l) ^ 2, (sub_pos.mpr (hr l)).le⟩
    Integrable (multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f p)
      (multiplierReference n k) →
      (∫ z, multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f p z
        ∂multiplierReference n k) =
        (Matrix.of fun i j : Fin n => ∫ y,
          (f (p + k) i y * q (p + k) y) * hermitePolynomialMode j y ∂gaussianReal 0 1).det := by
  let v : ℕ → ℝ≥0 := fun l => ⟨1 - (r l) ^ 2, (sub_pos.mpr (hr l)).le⟩
  change Integrable (multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f p)
    (multiplierReference n k) → _
  induction k generalizing p with
  | zero =>
    intro _
    -- The single remaining slice is the terminal Andréief integral.
    have h := integral_hermite_multiplier_terminal_det (f p) (q p) (hm p) (hq p) (hT p)
    let F (y : Fin n → ℝ) :=
      (∏ j, gaussianPDFReal 0 1 (y j)) *
        ((Matrix.of fun i j => f p i (y j) * q p (y j)).det *
          (Matrix.of fun (i : Fin n) j => hermitePolynomialMode i (y j)).det)
    have he : multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f p = fun z :
      Fin 1 → Fin n → ℝ => ∏ l : Fin 1, F (z l) := by
      funext z
      unfold multiplierWeight
      rw [Fin.prod_univ_one (fun l : Fin 1 => ∏ j, gaussianPDFReal 0 1 (z l j))]
      simp only [Fin.prod_univ_zero, Fin.prod_univ_one, mul_one, F,
        show Fin.last 0 = (0 : Fin 1) from rfl]
      ring
    rw [he, multiplierReference]
    exact (integral_fintype_prod_eq_prod (fun _ : Fin 1 => F)).trans
      ((Fin.prod_univ_one _).trans (by simpa only [Nat.add_zero] using h.2))
  | succ k ih =>
    intro hi
    -- Split the first slice from the tail and its multiplier.
    let W (z : Fin (k + 1) → Fin n → ℝ) :=
      (∏ l, ∏ j, gaussianPDFReal 0 1 (z l j)) *
        ((Matrix.of fun (i : Fin n) j => hermitePolynomialMode i (z (Fin.last k) j)).det *
          ((∏ j, q (p + 1) (z 0 j)) *
            ∏ l : Fin k, multiplierBridge (r (p + 1 + l.val)) (v (p + 1 + l.val))
              (NNReal.coe_pos.mp (sub_pos.mpr (hr _))) (z l.castSucc) (z l.succ) * ∏ j,
                q (p + 1 + l.val + 1) (z l.succ j)))
    have hF : multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f p = fun z :
      Fin (k + 2) → Fin n → ℝ =>
          ((∏ j, gaussianPDFReal 0 1 (z 0 j)) *
            ((Matrix.of fun i j => f p i (z 0 j) * q p (z 0 j)).det *
              multiplierBridge (r p) (v p) (NNReal.coe_pos.mp (sub_pos.mpr (hr p))) (z 0) (z 1))) *
                W (fun j => z j.succ) := by
      funext z
      unfold multiplierWeight
      simp only [Fin.prod_univ_succ, W, Fin.val_zero, Nat.add_zero,
        Fin.castSucc_zero, Fin.val_succ, Fin.succ_castSucc, Fin.succ_last,
        Nat.add_right_comm p _ 1, show (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) from rfl]
      ring_nf
    have hmask (z : Fin n → ℝ) :
        (Matrix.of fun i j => f (p + 1) i (z j)).det * (∏ j, q (p + 1) (z j)) =
        (Matrix.of fun i j => f (p + 1) i (z j) * q (p + 1) (z j)).det := by
      have h := Matrix.det_mul_row (fun j => q (p + 1) (z j))
        (Matrix.of fun i j => f (p + 1) i (z j))
      simp only [Matrix.of_apply] at h
      simpa only [mul_comm] using h.symm
    have hG : (fun z : Fin (k + 1) → Fin n → ℝ =>
        (Matrix.of fun i j => ∫ y, f p i y * q p y ∂gaussianReal (r p * z 0 j) (v p)).det * W z) =
          multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) q f (p + 1) := by
      funext z
      -- Attach the multiplier of the next slice to the overlap columns.
      have hh (i j : Fin n) : f (p + 1) i (z 0 j) =
          ∫ y, f p i y * q p y ∂gaussianReal (r p * z 0 j) (v p) := (hf p i (z 0 j)).2
      simp_rw [← hh]
      simp only [W, multiplierWeight]
      rw [show ∀ a b c d e : ℝ, a * (b * (c * (d * e))) = (a * d) * (b * (c * e))
        from fun a b c d e => by ring, hmask]
    -- Integrate the first slice and iterate on the tail.
    rw [hF] at hi ⊢
    have h := integral_hermite_multiplier_history_first_slice (r p) (hr p) (f p) (q p)
      (hm p) (hq p) W (fun i x => (hf p i x).1) hi
    change Integrable _ (multiplierReference n k) ∧
      (∫ z, _ ∂multiplierReference n (k + 1)) = ∫ z, _ ∂multiplierReference n k at h
    rw [hG] at h
    refine h.2.trans ?_
    simpa only [Nat.add_succ, Nat.add_right_comm p 1 k] using ih (p + 1) h.1

private theorem multiplierBridge_nonneg {n : ℕ} {a b : ℝ≥0} (ha : 0 < a) (hab : a < b)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ multiplierBridge (Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) ((b - a) / b) (div_pos
      (tsub_pos_of_lt hab) (ha.trans hab)) x y := by
  -- Undo the column normalization and use positivity of the killed chamber kernel.
  let r := Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)
  have he := gaussian_transition_det_relative r ((b - a) / b) x y
  have ht : (Matrix.of fun i j => gaussianPDFReal (r * x i) ((b - a) / b) (y j) /
      gaussianPDFReal 0 1 (y j)).det = multiplierBridge r ((b - a) / b) (div_pos (tsub_pos_of_lt
        hab) (ha.trans hab)) x y := by
    rw [multiplierBridge, ← Matrix.det_transpose]
    rfl
  rw [ht, ← gaussianDet_brownian_time_normalization ha hab] at he
  have hscale (c : ℝ≥0) (hc : 0 < c) (z : Fin n → ℝ) (hz : StrictMono z) :
      StrictMono (fun i => Real.sqrt (c : ℝ) * z i) :=
    fun _ _ hij => mul_lt_mul_of_pos_left (hz hij) (Real.sqrt_pos.2 (by exact_mod_cast hc))
  have hn := brownian_chamber_det_nonneg_unconditional (b - a) (tsub_pos_of_lt hab)
    ⟨_, hscale a ha x hx⟩ ⟨_, hscale b (ha.trans hab) y hy⟩
  exact nonneg_of_mul_nonneg_right (he ▸ mul_nonneg (by positivity) hn)
    (Finset.prod_pos fun j _ => gaussianPDFReal_pos 0 1 (y j) (by norm_num))

/-- The normalized Brownian chamber history has the determinant of bounded
weighted Hermite overlaps, using `brownianChamberEntranceHistoryLaw_hermite_polynomial_density`
and the Andréief reduction in `integral_hermite_multiplier_history_first_slice`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (K : ℝ) (hK : 1 ≤ K)
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hqK : ∀ l x, |q l x| ≤ K) :
    ∃ f : Fin (k + 1) → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ (l : Fin k) i x,
        let r := Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
        let μ := gaussianReal (r * x) ((t l.succ - t l.castSucc) / t l.succ)
        Integrable (fun y => f l.castSucc i y * q l.castSucc y) μ ∧
        f l.succ i x = ∫ y, f l.castSucc i y * q l.castSucc y ∂μ) ∧
      (∀ i j : Fin n, Integrable (fun y =>
        (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) (gaussianReal 0 1)) ∧
      Integrable (fun Y => ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ))) (brownianChamberEntranceHistoryLaw n t (k + 1)) ∧
      (∫ Y, ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ)) ∂brownianChamberEntranceHistoryLaw n t (k + 1)) =
        (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
          Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
          (Matrix.of fun i j : Fin n => ∫ y,
            (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y ∂gaussianReal 0
              1).det := by
  classical
  let r (j : ℕ) := if j < k then Real.sqrt (t j : ℝ) / Real.sqrt (t (j + 1) : ℝ) else 0
  let Q (j : ℕ) := if h : j < k + 1 then q ⟨j, h⟩ else fun _ => 1
  have hQ' (l : Fin (k + 1)) : Q l.val = q l := dite_eq_left l.isLt
  have hQzero : Q 0 = q 0 := hQ' 0
  have hQc (l : Fin k) : Q l.val = q l.castSucc := hQ' l.castSucc
  have hQs (l : Fin k) : Q (l.val + 1) = q l.succ := hQ' l.succ
  have hQk : Q k = q (Fin.last k) := hQ' (Fin.last k)
  have hQ (j : ℕ) : Measurable (Q j) := by
    unfold Q
    split <;> simp_all
  have hQK (j : ℕ) (x : ℝ) : |Q j x| ≤ K := by
    unfold Q
    split
    · exact hqK _ x
    · simpa only [abs_one] using hK
  have ha (l : Fin k) : 0 < t l.castSucc := ht.trans_le (hs.monotone (Fin.zero_le _))
  have hab (l : Fin k) : t l.castSucc < t l.succ := hs Fin.castSucc_lt_succ
  have hr' (l : Fin k) : r l.val = Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
    := ite_eq_left l.isLt
  -- Normalize each positive time increment to the affine Gaussian variance.
  have hr (j : ℕ) : (r j) ^ 2 < 1 := by
    by_cases hj : j < k
    · let l : Fin k := ⟨j, hj⟩
      change (r l.val) ^ 2 < 1
      have hv := brownian_normalized_variance (ha l) (hab l)
      rw [hr']
      have hp : 0 < ((t l.succ - t l.castSucc) / t l.succ : ℝ≥0) :=
        div_pos (tsub_pos_of_lt (hab l)) ((ha l).trans (hab l))
      exact sub_pos.mp (hv ▸ (show (0 : ℝ) < _ from NNReal.coe_pos.mpr hp))
    · simp [r, hj]
  let v (p : ℕ) : ℝ≥0 := ⟨1 - (r p) ^ 2, (sub_pos.mpr (hr p)).le⟩
  have hv (l : Fin k) : v l.val = (t l.succ - t l.castSucc) / t l.succ := by
    apply NNReal.eq
    change 1 - (r l.val) ^ 2 = _
    rw [hr']
    exact (brownian_normalized_variance (ha l) (hab l)).symm
  -- Construct the weighted overlaps with their transition and terminal guards.
  obtain ⟨f, hzero, hm, hf, hT⟩ := exists_hermite_signed_multiplier_overlaps n r hr K (by linarith)
    Q hQ hQK
  refine ⟨fun l => f l.val, hzero, fun l => hm l.val, ?_, ?_, ?_⟩
  · intro l i x
    have h := hf l.castSucc i x
    change Integrable _ (gaussianReal _ (v l.val)) ∧ _ = ∫ y, _ ∂gaussianReal _ (v l.val) at h
    simpa only [hv, hr', Fin.val_succ, Fin.val_castSucc, hQc] using h
  · intro i j
    simpa only [hQk, Fin.val_last] using hT k i j
  let C := ∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
    Real.sqrt (t l.castSucc : ℝ)) ^ i.val
  have hC : 0 < C := Finset.prod_pos fun l _ => Finset.prod_pos fun i _ =>
    pow_pos (div_pos (Real.sqrt_pos.2 (by exact_mod_cast (ha l).trans (hab l)))
      (Real.sqrt_pos.2 (by exact_mod_cast ha l))) _
  let P (z : Fin (k + 1) → Fin n → ℝ) :=
    (Matrix.of fun i j : Fin n => hermitePolynomialMode j (z 0 i)).det *
      (Matrix.of fun i j : Fin n => hermitePolynomialMode j (z (Fin.last k) i)).det
  let D (z : Fin (k + 1) → Fin n → ℝ) :=
    (∏ l, ∏ j, gaussianPDFReal 0 1 (z l j)) * P z *
      (∏ l : Fin k, multiplierBridge (r l.val) (v l.val) (NNReal.coe_pos.mp (sub_pos.mpr (hr
        l.val))) (z l.castSucc) (z l.succ)) * C
  let B : Set (Fin (k + 1) → Fin n → ℝ) := {z | ∀ l, StrictMono (z l)}
  have hB : MeasurableSet B := by
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => by
      change MeasurableSet ((fun z : Fin (k + 1) → Fin n → ℝ => z l) ⁻¹' {y | StrictMono y})
      exact (measurable_pi_apply l) (measurableSet_brownian_chamber n)
  have hμ : multiplierReference n k = volume.restrict B := by
    rw [multiplierReference, show (volume : Measure (Fin (k + 1) → Fin n → ℝ)) =
      Measure.pi (fun _ : Fin (k + 1) => (volume : Measure (Fin n → ℝ))) from volume_pi]
    have hBpi : Set.univ.pi (fun _ : Fin (k + 1) => {y : Fin n → ℝ | StrictMono y}) = B := by
      ext z
      exact Set.mem_univ_pi
    rw [← hBpi, Measure.restrict_pi_pi]
  let ν := (brownianChamberEntranceHistoryLaw n t (k + 1)).map
    (fun Y (l : Fin (k + 1)) i => (Y l).val i / Real.sqrt (t l : ℝ))
  -- Identify the normalized history density using the transposed bridge convention.
  have hν : ν = (multiplierReference n k).withDensity (fun z => ENNReal.ofReal (D z)) := by
    rw [hμ]
    unfold ν
    rw [brownianChamberEntranceHistoryLaw_hermite_polynomial_density n k t ht hs]
    congr 1
    funext z
    congr 1
    simp only [D, P, C, multiplierBridge, hr', hv]
    congr 2
    apply Finset.prod_congr rfl
    intro l _
    rw [← Matrix.det_transpose]
    rfl
  let := brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht (k + 1)
  have hνprob : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  have hD : Measurable D := by
    unfold D P multiplierBridge gaussianPDFReal
    simp only [Matrix.det_apply', Matrix.of_apply]
    have hh (j : ℕ) := (hermitePolynomialMode_polynomial_envelope j).1
    fun_prop
  have hDn : 0 ≤ᵐ[multiplierReference n k] D := by
    change ∀ᵐ z ∂multiplierReference n k, 0 ≤ D z
    rw [hμ, ae_restrict_iff' hB]
    filter_upwards with z hz
    -- Positivity follows from the two Vandermondes and the chamber transitions.
    have hP : 0 ≤ P z := by
      unfold P
      rw [hermitePolynomialMode_det, hermitePolynomialMode_det]
      exact mul_nonneg
        (mul_nonneg (by positivity) (vandermonde_det_pos_of_strictMono _ (hz 0)).le)
        (mul_nonneg (by positivity) (vandermonde_det_pos_of_strictMono _ (hz (Fin.last k))).le)
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _) hP)
      (Finset.prod_nonneg fun l _ => by
        simpa only [hr', hv] using multiplierBridge_nonneg (ha l) (hab l)
          (z l.castSucc) (z l.succ) (hz _) (hz _))) hC.le
  let T (z : Fin (k + 1) → Fin n → ℝ) := ∏ l, ∏ i, q l (z l i)
  have hTm : Measurable T := by
    unfold T
    fun_prop
  have hTbound (z) : |T z| ≤ (K ^ n) ^ (k + 1) := by
    unfold T
    simp only [Finset.abs_prod]
    have he : (K ^ n) ^ (k + 1) = ∏ _l : Fin (k + 1), ∏ _i : Fin n, K := by
      simp only [Finset.prod_const, Finset.card_fin]
    rw [he]
    gcongr with l i
    exact hqK l _
  have htest : Integrable T ν := by
    apply (integrable_const ((K ^ n) ^ (k + 1))).mono' hTm.aestronglyMeasurable
    filter_upwards with z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (K ^ n) ^ (k + 1))] using
      hTbound z
  have hfin : ∀ᵐ z ∂multiplierReference n k, ENNReal.ofReal (D z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  -- Transfer the bounded test through the normalized history density.
  have htest' : Integrable (fun z => D z * T z) (multiplierReference n k) := by
    rw [hν] at htest
    have h := (integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal hfin).1 htest
    apply h.congr
    filter_upwards [hDn] with z hz
    simp [ENNReal.toReal_ofReal hz, smul_eq_mul]
  -- Place the initial multiplier in the determinant columns.
  have hweight : (fun z => D z * T z) = fun z => multiplierWeight r v (fun p => NNReal.coe_pos.mp
    (sub_pos.mpr (hr p))) Q f 0 z * C := by
    funext z
    have hmode (x : Fin n → ℝ) :
        (Matrix.of fun i j : Fin n => hermitePolynomialMode i (x j)).det =
          (Matrix.of fun i j : Fin n => hermitePolynomialMode j (x i)).det := by
      rw [← Matrix.det_transpose]
      rfl
    have hdet := Matrix.det_mul_row (fun j : Fin n => q 0 (z 0 j))
      (Matrix.of fun i j : Fin n => hermitePolynomialMode i (z 0 j))
    simp only [Matrix.of_apply] at hdet
    rw [multiplierWeight]
    simp only [hzero, Nat.zero_add, hQzero, hQs]
    simp_rw [mul_comm (hermitePolynomialMode _ _) (q 0 _)]
    rw [hdet]
    simp only [hmode]
    simp only [D, P, T, Fin.prod_univ_succ, Finset.prod_mul_distrib]
    ring
  rw [hweight] at htest'
  have hi : Integrable (multiplierWeight r v (fun p => NNReal.coe_pos.mp (sub_pos.mpr (hr p))) Q f
    0) (multiplierReference n k) :=
    (integrable_mul_const_iff (isUnit_iff_ne_zero.mpr hC.ne') _).1 htest'
  -- Transfer the bounded test through the normalized law and iterate the slices.
  have hmap : Measurable (fun (Y : Fin (k + 1) → BrownianChamber n) (l : Fin (k + 1)) i =>
      (Y l).val i
    / Real.sqrt (t l : ℝ)) := by
    apply Measurable.of_eval
    intro l
    apply Measurable.of_eval
    intro i
    exact (((measurable_pi_apply i).comp (measurable_subtypeVal.comp (measurable_pi_apply
      l))).div_const _)
  have hmapint := htest.comp_aemeasurable hmap.aemeasurable
  refine ⟨hmapint, ?_⟩
  rw [← integral_map hmap.aemeasurable hTm.aestronglyMeasurable]
  change (∫ z, T z ∂ν) = _
  rw [hν, integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal hfin]
  have he : (fun z => (ENNReal.ofReal (D z)).toReal • T z) =ᵐ[multiplierReference n k] (fun z => D z
    * T z) := by
    filter_upwards [hDn] with z hz
    simp [ENNReal.toReal_ofReal hz, smul_eq_mul]
  rw [integral_congr_ae he, hweight, integral_mul_const, multiplierWeight_integral r hr Q hQ f hm hf
    hT k 0 hi]
  simp only [Nat.zero_add, hQk, Fin.val_last]
  rw [mul_comm]


/-- The normalized Brownian chamber history has the determinant of bounded
weighted Hermite overlaps, using `brownianChamberEntranceHistoryLaw_hermite_polynomial_density`
and the Andréief reduction in `integral_hermite_multiplier_history_first_slice`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_multitime_multiplier (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hq0 : ∀ l x, 0 ≤ q l x) (hq1 : ∀ l x, q l x ≤ 1) :
    ∃ f : Fin (k + 1) → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ (l : Fin k) i x,
        let r := Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
        let μ := gaussianReal (r * x) ((t l.succ - t l.castSucc) / t l.succ)
        Integrable (fun y => f l.castSucc i y * q l.castSucc y) μ ∧
        f l.succ i x = ∫ y, f l.castSucc i y * q l.castSucc y ∂μ) ∧
      (∀ i j : Fin n, Integrable (fun y =>
        (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) (gaussianReal 0 1)) ∧
      Integrable (fun Y => ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ))) (brownianChamberEntranceHistoryLaw n t (k + 1)) ∧
      (∫ Y, ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ)) ∂brownianChamberEntranceHistoryLaw n t (k + 1)) =
        (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
          Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
          (Matrix.of fun i j : Fin n => ∫ y,
            (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y ∂gaussianReal 0
              1).det := by
  -- The original nonnegative multipliers satisfy the absolute bound one.
  apply brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier n k t ht hs 1
    (le_refl _) q hq
  intro l x
  exact abs_le.mpr ⟨by linarith [hq0 l x], hq1 l x⟩

end PathLaws
