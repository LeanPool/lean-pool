/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRayCoefficientLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualClockCountLaw

/-! # DV airy all order ray moments -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal

namespace PathLaws.DL

open Classical in
/-- Finite PGF coefficient extraction gives all factorial moments in DV Eq. (3),
using `brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm`. -/
theorem brownianChamberEntranceHistoryLaw_interval_count_all_factorial_moments (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (B : Set ℝ) (hB : MeasurableSet B) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let ν := brownianChamberEntranceHistoryLaw N t 1
    let C (Y : Fin 1 → BrownianChamber N) := (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card
    let D (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    Integrable D (Measure.pi fun _ => μ) ∧
    Integrable (fun Y => ((C Y).descFactorial m : ℝ)) ν ∧
    (∫ Y, ((C Y).descFactorial m : ℝ) ∂ν) =
      ∫ x, D x ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ ν C D
  let : IsProbabilityMeasure ν := brownianChamberEntranceHistoryLaw_isProbabilityMeasure N t ht 1
  -- The count is measurable and bounded by the number of particles.
  have hC : Measurable C := by
    have hi (i : Fin N) : MeasurableSet {Y : Fin 1 → BrownianChamber N |
        (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B} := by
      have hm : Measurable (fun Y : Fin 1 → BrownianChamber N =>
          (Y 0).val i / Real.sqrt (t 0 : ℝ)) :=
        ((measurable_pi_apply i).comp (measurable_subtypeVal.comp
          (measurable_pi_apply (0 : Fin 1)))).div_const _
      exact hm hB
    have he : C = fun Y => ∑ i : Fin N, if (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B then 1 else 0 := by
      funext Y
      simp only [C, Finset.card_filter]
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.piecewise (hi i) measurable_const)
  have hCN (Y) : C Y ≤ N := by
    simpa [C] using (Finset.card_filter_le (s := Finset.univ)
      (p := fun i : Fin N => (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B))
  let p (j : ℕ) := ν.real {Y | C Y = j}
  let a (j : ℕ) := (1 / (j.factorial : ℝ)) *
    ∫ x : Fin j → X, (Matrix.of fun i k =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x k).2 *
        (if (x k).2 ∈ B then 1 else 0)).det ∂(Measure.pi fun _ => μ)
  -- The finite Fredholm identity gives the shifted polynomial on an interval.
  have hpoly : ∀ s ∈ Ioo (-1 : ℝ) 0,
      (∑ j ∈ Finset.range (N + 1), p j * (1 + s)^j) =
        ∑ j ∈ Finset.range (N + 1), a j * s^j := by
    intro s hs
    have hz₀ : 0 ≤ 1 + s := by linarith [hs.1]
    have hz₁ : 1 + s ≤ 1 := by linarith [hs.2]
    have hF := (brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm
      N t ht B hB (1 + s) hz₀ hz₁).2.2
    rw [(integral_of_bounded_count ν N C hC hCN (fun j => (1 + s)^j)).2] at hF
    convert hF using 1; simp only [a, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hI := (brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm
    N t ht B hB 1 (by norm_num) (by norm_num)).2.1 m
  refine ⟨hI, (integral_of_bounded_count ν N C hC hCN
    (fun j => (j.descFactorial m : ℝ))).1, ?_⟩
  -- Multiply the degree-m coefficient by m!, including degrees above rank.
  rw [(integral_of_bounded_count ν N C hC hCN
    (fun j => (j.descFactorial m : ℝ))).2]
  have hh : (∑ j ∈ Finset.range (N + 1), p j * (j.descFactorial m : ℝ)) =
      (m.factorial : ℝ) * ∑ j ∈ Finset.range (N + 1), p j * (j.choose m : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  rw [hh, finite_count_pgf_expansion_coeff N N p a hpoly m]
  by_cases hn : m ≤ N
  · simp only [hn, ite_true, a]
    have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp
    rfl
  · have hz : D = 0 := by
      funext x
      exact masked_hermite_equalTime_det_eq_zero (by omega) (fun i => (x i).2) B
    simp [hn, hz]

open Classical in
/-- All normalized ray factorial moments follow by reversal from
`brownianChamberEntranceHistoryLaw_interval_count_all_factorial_moments` (DV Eq. (3)). -/
theorem brownianMelonLaw_ray_count_all_factorial_moments_normalized (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (b : ℝ) (m : ℕ) :
    let B := Set.Ioi b
    letI : DecidablePred (· ∈ B) := Classical.decPred _
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      w i (t 0) / Real.sqrt (t 0 : ℝ) ∈ Set.Ioi b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    Integrable (D m) (Measure.pi fun _ => μ) ∧
    Integrable (fun w => ((C w).descFactorial m : ℝ)) (brownianMelonLaw N : Measure _) ∧
    (∫ w, ((C w).descFactorial m : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin m → X, D m x ∂(Measure.pi fun _ => μ) := by
  classical
  intro B C X μ D
  let : DecidablePred (fun v : ℝ => v ∈ B) := Classical.decPred _
  let E (w : Fin N → NonnegativePath) (l : Fin 1) (i : Fin N) :=
    w (Fin.rev i) (t l)
  let V (Y : Fin 1 → BrownianChamber N) (l : Fin 1) := (Y l).val
  let Q (v : Fin 1 → Fin N → ℝ) := (Finset.univ.filter (fun i : Fin N =>
    v 0 i / Real.sqrt (t 0 : ℝ) ∈ B)).card
  let R (Y : Fin 1 → BrownianChamber N) := Q (V Y)
  have hE : Measurable E := Measurable.of_eval fun _ => Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply (Fin.rev i))
  have hV : Measurable V := Measurable.of_eval fun l =>
    measurable_subtypeVal.comp (measurable_pi_apply l)
  -- The ray count is a finite sum of measurable indicators on the common carrier.
  have hQ : Measurable Q := by
    have hi (i : Fin N) : MeasurableSet {v : Fin 1 → Fin N → ℝ |
        v 0 i / Real.sqrt (t 0 : ℝ) ∈ B} := by
      have hm : Measurable (fun v : Fin 1 → Fin N → ℝ => v 0 i / Real.sqrt (t 0 : ℝ)) :=
        ((measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1))).div_const _
      exact hm measurableSet_Ioi
    have he : Q = fun v => ∑ i : Fin N,
        if v 0 i / Real.sqrt (t 0 : ℝ) ∈ B then 1 else 0 := by
      funext v
      simp only [Q, Finset.card_filter]
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.piecewise (hi i) measurable_const)
  have hs : StrictMono (fun l : Fin 1 => t l) := by
    intro i j hij
    have : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim
  have hobs := brownianMelonLaw_reversed_history N 0 t (fun l => by
    have hl : (l : ℕ) = 0 := by omega
    simpa [hl] using ht) hs
  change Measure.map E _ = Measure.map V _ at hobs
  -- Reversal permutes the particles and preserves the upper-ray count.
  have hcount : Q ∘ E = C := by
    funext w
    dsimp only [Q, Function.comp_apply, E, C, Fin.val_zero]
    apply Finset.card_equiv (Fin.revPerm : Fin N ≃ Fin N)
    intro i
    simp [Fin.revPerm, B]
  let f (n : ℕ) : ℝ := n.descFactorial m
  have hf : Measurable (fun v => f (Q v)) := (measurable_of_countable f).comp hQ
  obtain ⟨hD, hI, hM⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_all_factorial_moments N t ht B
      measurableSet_Ioi m
  have hI' : Integrable (fun Y => f (R Y)) (brownianChamberEntranceHistoryLaw N t 1) := by
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter] using hI
  -- Transfer integrability and the moment integral through the common law.
  have htransfer (u : ℕ → ℝ) (hu : Measurable (fun v => u (Q v)))
      (hI : Integrable (fun Y => u (R Y)) (brownianChamberEntranceHistoryLaw N t 1)) :
      Integrable (fun w => u (C w)) (brownianMelonLaw N : Measure _) ∧
      (∫ w, u (C w) ∂(brownianMelonLaw N : Measure _)) =
        ∫ Y, u (R Y) ∂(brownianChamberEntranceHistoryLaw N t 1) := by
    have hmap : Integrable (fun v => u (Q v))
        ((brownianChamberEntranceHistoryLaw N t 1).map V) :=
      (integrable_map_measure hu.aestronglyMeasurable hV.aemeasurable).2 hI
    constructor
    · have h := (integrable_map_measure hu.aestronglyMeasurable hE.aemeasurable).1
        (hobs.symm ▸ hmap)
      have hw : ∀ w, Q (E w) = C w := congrFun hcount
      simp only [Function.comp_def, hw] at h
      exact h
    · have he := integral_map (μ := (brownianMelonLaw N : Measure _))
        hE.aemeasurable hu.aestronglyMeasurable
      have hv := integral_map (μ := brownianChamberEntranceHistoryLaw N t 1) hV.aemeasurable
        hu.aestronglyMeasurable
      rw [hobs] at he
      have hw : ∀ w, Q (E w) = C w := congrFun hcount
      simpa only [Function.comp_def, hw, R] using he.symm.trans hv
  obtain ⟨hfI, hfM⟩ := htransfer f hf hI'
  refine ⟨?_, hfI, ?_⟩
  · simpa only [D, μ, X] using hD
  · rw [hfM]
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter, D, μ, X] using hM

open Classical in
/-- Positive affine transport of `brownianMelonLaw_ray_count_all_factorial_moments_normalized` gives
the scaled factorial moments (DV Eq. (3)). -/
theorem brownianMelonLaw_ray_count_all_factorial_moments_scaled (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale b : ℝ) (hscale : 0 < scale) (m : ℕ) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioi b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let φ (x : ℝ) := (center + scale * x) / Real.sqrt (t 0 : ℝ)
    let K (x y : X) := (scale / Real.sqrt (t 0 : ℝ)) *
      hermiteExtendedFiniteKernel N 0 (φ x.2) (φ y.2) *
        (if y.2 ∈ Set.Ioi b then 1 else 0)
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j => K (x i) (x j)).det
    Integrable (D m) (Measure.pi fun _ => μ) ∧
    Integrable (fun w => ((C w).descFactorial m : ℝ)) (brownianMelonLaw N : Measure _) ∧
    (∫ w, ((C w).descFactorial m : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin m → X, D m x ∂(Measure.pi fun _ => μ) := by
  classical
  intro C X μ φ K D
  let p := scale / Real.sqrt (t 0 : ℝ)
  let q := center / Real.sqrt (t 0 : ℝ)
  let B := Set.Ioi (φ b)
  let : DecidablePred (fun x : ℝ => x ∈ B) := Classical.decPred _
  let F (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
    hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
      (if (x j).2 ∈ B then 1 else 0)).det
  have hp : 0 < p := div_pos hscale (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hφ (x : ℝ) : p * x + q = φ x := by
    dsimp [p, q, φ]
    ring
  -- The positive affine map preserves the interval's strict and weak endpoints.
  have hmask (x : ℝ) : φ x ∈ B ↔ x ∈ Set.Ioi b := by
    simp only [B, Set.mem_Ioi, ← hφ, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hp]
  obtain ⟨hF, hC, hM⟩ :=
    brownianMelonLaw_ray_count_all_factorial_moments_normalized N t ht (φ b) m
  have hcount (w : Fin N → NonnegativePath) :
      (Finset.univ.filter (fun i : Fin N =>
        w i (t 0) / Real.sqrt (t 0 : ℝ) ∈ B)).card = C w := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Set.mem_Ioi]
    have htpos : 0 < Real.sqrt (t 0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    dsimp only [φ]
    rw [div_lt_div_iff_of_pos_right htpos, lt_div_iff₀ hscale]
    constructor <;> intro hh <;> linarith
  have hFI : Integrable (F m) (Measure.pi fun _ => μ) := by
    simpa only [F, B, φ, μ, X] using hF
  -- Extract the Jacobian from every determinant column and transport its integral.
  have hcoef : Integrable (D m) (Measure.pi fun _ => μ) ∧
      (∫ x : Fin m → X, D m x ∂(Measure.pi fun _ => μ)) =
        ∫ x : Fin m → X, F m x ∂(Measure.pi fun _ => μ) := by
    apply affine_count_product_integral m (fun _ : Fin 1 => p) (fun _ => q)
      (fun _ => hp) (F m) (D m) hFI
    intro x
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (φ (x i).2) (φ (x j).2) *
        (if (x j).2 ∈ Set.Ioi b then 1 else 0)
    have hentry : (Matrix.of fun i j => K (x i) (x j)) =
        Matrix.of fun i j => (1 : ℝ)⁻¹ * (1 * p * A i j) := by
      ext i j
      simp only [Matrix.of_apply, K, A, p, inv_one, one_mul]
      ring
    dsimp only [D]
    rw [hentry, fredholm_det_column_conjugation _ _ _ _ (fun _ => one_ne_zero)]
    simp only [hφ, F, A, hmask]
  simp only [B] at hcount
  simp only [hcount] at hC hM
  refine ⟨hcoef.1, ?_, ?_⟩
  · simpa only [C] using hC
  · rw [hcoef.2]
    simpa only [C, F, B, φ, μ, X] using hM


open Classical in
/-- The finite-clock strict-ray factorial moments converge at every order to the
physical Airy determinant (DV Eq. (3)); the finite PGF coefficient extraction is
brownianChamberEntranceHistoryLaw_interval_count_all_factorial_moments. -/
theorem tendsto_finiteClockCount_all_factorial_moments (s a : ℝ) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let C (n : ℕ) (w : Fin n → NonnegativePath) :=
      finiteClockCount s (fun _ : Fin (1 * 1) => a) n w 0
    let L (x y : X) := physicalAirySpectralKernel 0 x.2 y.2 *
      (if a < y.2 then 1 else 0)
    let D (p : Fin m → X) := (Matrix.of fun i j => L (p i) (p j)).det
    Integrable D (Measure.pi fun _ => μ) ∧
    (∀ᶠ n in atTop, Integrable (fun w => ((C n w).descFactorial m : ℝ))
      (brownianMelonLaw n : Measure _)) ∧
    Tendsto (fun n => ∫ w, ((C n w).descFactorial m : ℝ)
      ∂(brownianMelonLaw n : Measure _)) atTop
      (𝓝 (∫ p, D p ∂(Measure.pi fun _ => μ))) := by
  classical
  intro X μ C L D
  let h (n : ℕ) := (n : ℝ)^(-(1 / 3 : ℝ))
  let t (n : ℕ) : ℝ≥0 := Real.toNNReal (1 + 2*s*h n)
  let center (n : ℕ) := 2*Real.sqrt n + 2*s*(n : ℝ)^(1/6 : ℝ)
  have hhlim : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have htlim : Tendsto (fun n => 1 + 2*s*h n) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hhlim.const_mul (2*s))
  have ht : ∀ᶠ n in atTop, 0 < 1 + 2*s*h n := htlim.eventually (Ioi_mem_nhds (by norm_num))
  -- Positive physical time and scale allow the exact affine change of variables.
  have hm : ∀ᶠ n in atTop,
      Integrable (fun w => ((C n w).descFactorial m : ℝ)) (brownianMelonLaw n : Measure _) ∧
      (∫ w, ((C n w).descFactorial m : ℝ) ∂(brownianMelonLaw n : Measure _)) =
        ∫ p : Fin m → X, (Matrix.of fun i j =>
          (Real.sqrt (h n) / Real.sqrt (1 + 2*s*h n)) *
          hermiteExtendedFiniteKernel n 0
            ((center n + Real.sqrt (h n) * (p i).2) / Real.sqrt (1 + 2*s*h n))
            ((center n + Real.sqrt (h n) * (p j).2) / Real.sqrt (1 + 2*s*h n)) *
          (if a-s^2 < (p j).2 then 1 else 0)).det ∂(Measure.pi fun _ => μ) := by
    filter_upwards [ht, eventually_gt_atTop 0] with n htn hn
    have hh : 0 < Real.sqrt (h n) := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn)
      _)
    have htn' : 0 < t n := Real.toNNReal_pos.mpr htn
    have H := brownianMelonLaw_ray_count_all_factorial_moments_scaled n (fun _ => t n) htn'
      (center n) (Real.sqrt (h n)) (a-s^2) hh m
    simpa only [t, Real.coe_toNNReal _ htn.le, Set.mem_Ioi, C, finiteClockCount,
      h, center, X, μ] using H.2
  -- Coefficient convergence and translation by the parabola identify the limit.
  have hc := tendsto_brownian_edge_ray_coefficient s (-a) m
  have hd := brownian_edge_ray_detrend_coefficient s (-a) m
  refine ⟨?_, hm.mono (fun _ hn => hn.1), ?_⟩
  · simpa only [neg_neg, L, D, X, μ] using hd.1
  · have hc' := hc.2.2
    simp only [neg_neg] at hc'
    have heq : (∫ p, D p ∂(Measure.pi fun _ => μ)) =
        ∫ p : Fin m → X, (Matrix.of fun i j =>
          physicalAirySpectralKernel 0 ((p i).2+s^2) ((p j).2+s^2) *
            (if a-s^2 < (p j).2 then 1 else 0)).det ∂(Measure.pi fun _ => μ) := by
      simpa only [neg_neg, L, D, X, μ] using hd.2
    rw [heq]
    apply hc'.congr'
    filter_upwards [hm] with n hn
    simpa only [neg_neg, h, center, X, μ] using hn.2.symm

end PathLaws.DL
