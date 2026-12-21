/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Variance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountMoments

/-! # Brownian airy ordered FDD -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace PathLaws

open Classical in
open PathLaws.DL in
open Classical in
/-- Auxiliary H2/H3 moment transfer for the actual one-clock melon count.
Inputs are `brownianMelonLaw_interval_count_moments_normalized` and the
accepted affine change-of-variables lemma `affine_count_product_integral`.
Scaling convention: DOV `T:airy-line`. -/
theorem brownianMelonLaw_interval_count_moments_scaled (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale a b : ℝ) (hscale : 0 < scale) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioc a b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let φ (x : ℝ) := (center + scale * x) / Real.sqrt (t 0 : ℝ)
    let K (x y : X) := (scale / Real.sqrt (t 0 : ℝ)) *
      hermiteExtendedFiniteKernel N 0 (φ x.2) (φ y.2) *
        (if y.2 ∈ Set.Ioc a b then 1 else 0)
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j => K (x i) (x j)).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    Integrable (fun w => (C w : ℝ)) (brownianMelonLaw N : Measure _) ∧
    Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1)) (brownianMelonLaw N : Measure _) ∧
    (∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 1 → X, D 1 x ∂(Measure.pi fun _ => μ) ∧
    (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 2 → X, D 2 x ∂(Measure.pi fun _ => μ) := by
  classical
  intro C X μ φ K D
  let p := scale / Real.sqrt (t 0 : ℝ)
  let q := center / Real.sqrt (t 0 : ℝ)
  let B := Set.Ioc (φ a) (φ b)
  let : DecidablePred (fun x : ℝ => x ∈ B) := Classical.decPred _
  let F (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
    hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
      (if (x j).2 ∈ B then 1 else 0)).det
  have hp : 0 < p := div_pos hscale (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hφ (x : ℝ) : p * x + q = φ x := by
    dsimp [p, q, φ]
    ring
  -- The positive affine map preserves the interval's strict and weak endpoints.
  have hmask (x : ℝ) : φ x ∈ B ↔ x ∈ Set.Ioc a b := by
    simp only [B, Set.mem_Ioc, ← hφ, add_lt_add_iff_right, add_le_add_iff_right,
      mul_lt_mul_iff_right₀ hp, mul_le_mul_iff_right₀ hp]
  obtain ⟨hF, hC₁, hC₂, hM₁, hM₂⟩ :=
    brownianMelonLaw_interval_count_moments_normalized N t ht center scale a b hscale
  have hFI (m : ℕ) : Integrable (F m) (Measure.pi fun _ => μ) := by
    simpa only [F, B, φ, μ, X] using hF m
  -- Extract the Jacobian from every determinant column and transport its integral.
  have hcoef (m : ℕ) : Integrable (D m) (Measure.pi fun _ => μ) ∧
      (∫ x : Fin m → X, D m x ∂(Measure.pi fun _ => μ)) =
        ∫ x : Fin m → X, F m x ∂(Measure.pi fun _ => μ) := by
    apply affine_count_product_integral m (fun _ : Fin 1 => p) (fun _ => q)
      (fun _ => hp) (F m) (D m) (hFI m)
    intro x
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (φ (x i).2) (φ (x j).2) *
        (if (x j).2 ∈ Set.Ioc a b then 1 else 0)
    have hentry : (Matrix.of fun i j => K (x i) (x j)) =
        Matrix.of fun i j => (1 : ℝ)⁻¹ * (1 * p * A i j) := by
      ext i j
      simp only [Matrix.of_apply, K, A, p, inv_one, one_mul]
      ring
    dsimp only [D]
    rw [hentry, fredholm_det_column_conjugation _ _ _ _ (fun _ => one_ne_zero)]
    simp only [hφ, F, A, hmask]
  refine ⟨fun m => (hcoef m).1, ?_, ?_, ?_, ?_⟩
  · simpa only [C] using hC₁
  · simpa only [C] using hC₂
  · rw [(hcoef 1).2]
    simpa only [C, F, B, φ, μ, X] using hM₁
  · rw [(hcoef 2).2]
    simpa only [C, F, B, φ, μ, X] using hM₂

open Classical in
open PathLaws.DL in
open Classical in
/-- Auxiliary H2 variance estimate for the actual scaled interval count. It
uses `brownianMelonLaw_interval_count_moments_scaled` and the symmetric-kernel
bound `airy_equal_time_det_second_moment_le`. Scaling convention: DOV
`T:airy-line`. -/
theorem brownianMelonLaw_interval_count_variance_le_mean (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale a b : ℝ) (hscale : 0 < scale) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioc a b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let φ (x : ℝ) := (center + scale * x) / Real.sqrt (t 0 : ℝ)
    let K (x y : X) := (scale / Real.sqrt (t 0 : ℝ)) *
      hermiteExtendedFiniteKernel N 0 (φ x.2) (φ y.2)
    let B : Set X := {x | x.2 ∈ Set.Ioc a b}
    letI : DecidablePred (· ∈ B) := Classical.decPred _
    Integrable (fun x => K x x * (if x ∈ B then 1 else 0)) μ ∧
    Integrable (fun w => (C w : ℝ) ^ 2) (brownianMelonLaw N : Measure _) ∧
    (∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x, K x x * (if x ∈ B then 1 else 0) ∂μ ∧
    ProbabilityTheory.variance (fun w => (C w : ℝ)) (brownianMelonLaw N : Measure _) ≤
      ∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _) := by
  classical
  intro C X μ φ K B
  let : DecidablePred (fun x : X => x ∈ B) := Classical.decPred _
  let P : Measure (Fin N → NonnegativePath) := brownianMelonLaw N
  let : IsProbabilityMeasure P := inferInstance
  let D (m : ℕ) (z : Fin m → X) := (Matrix.of fun i j =>
    K (z i) (z j) * (if z j ∈ B then 1 else 0)).det
  let d (x : X) := K x x * (if x ∈ B then 1 else 0)
  obtain ⟨hD, hC₁, hC₂, hM₁, hM₂⟩ :=
    brownianMelonLaw_interval_count_moments_scaled N t ht center scale a b hscale
  -- Identify the set-valued column mask with the interval mask in the moment theorem.
  let L (m : ℕ) (z : Fin m → X) := (Matrix.of fun i j =>
    (scale / Real.sqrt (t 0 : ℝ)) * hermiteExtendedFiniteKernel N 0 (φ (z i).2) (φ (z j).2) *
      @ite ℝ ((z j).2 ∈ Set.Ioc a b) Set.decidableMemIoc 1 0).det
  have hDL (m : ℕ) : D m = L m := by
    funext z
    dsimp only [D, L]
    congr 1
    ext i j
    simp only [Matrix.of_apply, K]
    by_cases hz : (z j).2 ∈ Set.Ioc a b
    · have hz' : z j ∈ B := hz
      rw [ite_eq_left hz', ite_eq_left hz]
    · have hz' : z j ∉ B := hz
      rw [ite_eq_right hz', ite_eq_right hz]
  have hDi (m : ℕ) : Integrable (D m) (Measure.pi fun _ => μ) := by
    rw [hDL]
    simpa only [L, μ, φ] using hD m
  have h1 : (∫ w, (C w : ℝ) ∂P) = ∫ z : Fin 1 → X, D 1 z ∂(Measure.pi fun _ => μ) := by
    rw [hDL]
    simpa only [L, μ, φ, P, C] using hM₁
  have h2 : (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂P) =
      ∫ z : Fin 2 → X, D 2 z ∂(Measure.pi fun _ => μ) := by
    rw [hDL]
    simpa only [L, μ, φ, P, C] using hM₂
  -- The one-point product measure is the original measure, and its determinant is the diagonal.
  let e : (Fin 1 → X) ≃ᵐ X := MeasurableEquiv.funUnique (Fin 1) X
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ := measurePreserving_funUnique μ (Fin 1)
  have hinv : MeasurePreserving e.symm μ (Measure.pi fun _ => μ) := he.symm e
  have hdiag : Integrable d μ := by
    have h := hinv.integrable_comp_of_integrable (hDi 1)
    convert h using 1
    funext x
    simp only [Function.comp_def, D, d, e, MeasurableEquiv.funUnique, Matrix.det_fin_one]
    split_ifs <;> simp_all
  have hmean : (∫ w, (C w : ℝ) ∂P) = ∫ x, d x ∂μ := by
    rw [h1, ← he.integral_comp e.measurableEmbedding d]
    congr 1
    funext z
    simp [D, d, e, MeasurableEquiv.funUnique]
  -- The occupied equal-time kernel is a symmetric sum of products of Hermite modes.
  have hsym (x y : X) : K x y = K y x := by
    dsimp [K]
    rw [hermiteExtendedFiniteKernel_nonpos _ _ _ _ (le_refl _),
      hermiteExtendedFiniteKernel_nonpos _ _ _ _ (le_refl _)]
    congr 1
    simp only [hermiteOccupied]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfact : (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂P) ≤
      (∫ w, (C w : ℝ) ∂P)^2 := by
    rw [h2, hmean]
    simpa only [D, d] using airy_equal_time_det_second_moment_le μ K B hsym hdiag (hDi 2)
  -- Add the first moment to the factorial moment to obtain the square moment.
  have hsq : Integrable (fun w => (C w : ℝ) ^ 2) P := by
    have h : Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1) + (C w : ℝ)) P := hC₂.add hC₁
    convert h using 1
    funext w
    ring
  have hlp : MemLp (fun w => (C w : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq hC₁.aestronglyMeasurable).2 hsq
  have heq : (∫ w, (C w : ℝ) ^ 2 ∂P) =
      (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂P) + ∫ w, (C w : ℝ) ∂P := by
    rw [← integral_add hC₂ hC₁]
    congr 1
    funext w
    ring
  refine ⟨hdiag, hsq, hmean, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hlp]
  simp only [Pi.pow_apply]
  rw [heq]
  linarith

open PathLaws.DL in
open Classical in
/-- Auxiliary compact kernel bound for the H3 estimate, using the accepted
`brownian_edge_count_cutoff_uniform_bound`. Scaling
convention: DOV `T:airy-line`. -/
theorem brownian_scaled_equal_time_kernel_compact_bound (y M : ℝ) (_hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, -M ≤ u → -M ≤ v →
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      0 < τ ∧
      |(Real.sqrt h / Real.sqrt τ) * hermiteExtendedFiniteKernel n 0
        ((center + Real.sqrt h * u) / Real.sqrt τ)
        ((center + Real.sqrt h * v) / Real.sqrt τ)| ≤ A := by
  classical
  -- Take the one-clock cutoff envelope with a zero threshold weight.
  obtain ⟨C, c₁, c₂, c₃, hC, hc₁, hc₂, hc₃, _, hbound⟩ :=
    brownian_edge_count_cutoff_uniform_bound (k := 0) (r := 1)
      (fun _ => y) (fun _ _ => -M - 1) (fun _ _ => 0)
      (by intros; norm_num) (by intros; norm_num) (-M)
  let B := Real.exp (c₁ * M) + Real.exp (c₂ * M) + Real.exp (c₃ * M)
  refine ⟨C * B * B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hbound] with n hn
  intro u v hu hv
  -- Each decreasing exponential is bounded by its value at the cutoff.
  have hw (z : ℝ) (hz : -M ≤ z) :
      Real.exp (-c₁ * z) + Real.exp (-c₂ * z) + Real.exp (-c₃ * z) ≤ B := by
    dsimp [B]
    have h₁ : Real.exp (-c₁ * z) ≤ Real.exp (c₁ * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h₂ : Real.exp (-c₂ * z) ≤ Real.exp (c₂ * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h₃ : Real.exp (-c₃ * z) ≤ Real.exp (c₃ * M) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hv' : -M - 1 < v := by linarith
  -- On the retained range the mask, cutoff and equal-time gauge simplify.
  have hb := hn (0, u) (0, v)
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul,
    Fin.prod_univ_one, ite_eq_left hu, ite_eq_left hv,
    ite_eq_left (show -M ≤ u ∧ -M ≤ v from ⟨hu, hv⟩), ite_eq_left hv',
    sub_zero, mul_one] at hb
  refine ⟨hb.1, ?_⟩
  refine hb.2.2.trans ?_
  gcongr
  · exact hw u hu
  · exact hw v hv

open Classical in
open PathLaws.DL in
open Classical in
/-- Auxiliary H3 Markov estimate: the actual interval count probability of at
least two particles is bounded by half its second factorial moment. Input:
`brownianMelonLaw_interval_count_moments_scaled`. -/
theorem brownianMelonLaw_interval_count_two_le_factorial_moment (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale a b : ℝ) (hscale : 0 < scale) :
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioc a b)).card
    let P : Measure (Fin N → NonnegativePath) := brownianMelonLaw N
    Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1)) P ∧
    2 * P.real {w | 2 ≤ C w} ≤ ∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂P := by
  classical
  intro C P
  have hI := (brownianMelonLaw_interval_count_moments_scaled
    N t ht center scale a b hscale).2.2.1
  have hnonneg : 0 ≤ᵐ[P] fun w => (C w : ℝ) * ((C w : ℝ) - 1) := by
    filter_upwards with w
    by_cases h : C w = 0
    · simp [h]
    · have hn : 1 ≤ C w := by omega
      have hn' : (1 : ℝ) ≤ C w := by exact_mod_cast hn
      exact mul_nonneg (by positivity) (by linarith)
  have hset : {w | (2 : ℝ) ≤ (C w : ℝ) * ((C w : ℝ) - 1)} = {w | 2 ≤ C w} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra! hc
      have hc' : C w = 0 ∨ C w = 1 := by omega
      rcases hc' with hc' | hc' <;> norm_num [hc'] at h
    · intro h
      have hc : (2 : ℝ) ≤ C w := by exact_mod_cast h
      nlinarith [sq_nonneg ((C w : ℝ) - 2)]
  -- Markov's inequality turns the integer factorial bound into a probability bound.
  refine ⟨hI, ?_⟩
  have hm := mul_meas_ge_le_integral_of_nonneg hnonneg hI 2
  rwa [hset] at hm

open Classical in
/-- Auxiliary Lean determinant estimate for the H3 interval-square bound. It
uses the accepted product-measure transfer `measurePreserving_finTwoArrow`
and bounds the two determinant terms by a uniform kernel bound. -/
theorem masked_two_point_determinant_integral_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) (B : Set X)
    (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤) (A : ℝ) (_hA : 0 ≤ A)
    (hK : ∀ x y, x ∈ B → y ∈ B → |K x y| ≤ A)
    (hD : Integrable (fun z : Fin 2 → X => (Matrix.of fun i j =>
      K (z i) (z j) * (if z j ∈ B then 1 else 0)).det) (Measure.pi fun _ => μ)) :
    Integrable (fun x => A * (if x ∈ B then 1 else 0)) μ ∧
    (∫ z : Fin 2 → X, (Matrix.of fun i j =>
      K (z i) (z j) * (if z j ∈ B then 1 else 0)).det ∂(Measure.pi fun _ => μ)) ≤
        2 * (A * μ.real B)^2 := by
  let g (x : X) := A * (if x ∈ B then 1 else 0)
  -- The mask has finite measure, so its constant majorant is integrable.
  have hg : Integrable g μ := by
    have h := (integrableOn_const hBfin : IntegrableOn (fun _ : X => A) B μ)
    have hi := h.integrable_indicator hB
    convert hi using 1
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  let e : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have hp : Integrable (fun z : Fin 2 → X => 2 * (g (z 0) * g (z 1)))
      (Measure.pi fun _ => μ) :=
    (he.integrable_comp_of_integrable (hg.mul_prod hg)).const_mul 2
  refine ⟨hg, ?_⟩
  calc
    _ ≤ ∫ z : Fin 2 → X, 2 * (g (z 0) * g (z 1)) ∂(Measure.pi fun _ => μ) := by
      -- When both columns are inside the mask, bound each determinant term.
      apply integral_mono hD hp
      intro z
      dsimp only
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      by_cases h0 : z 0 ∈ B <;> by_cases h1 : z 1 ∈ B
      · have h00 := abs_le.mp (hK (z 0) (z 0) h0 h0)
        have h01 := abs_le.mp (hK (z 0) (z 1) h0 h1)
        have h10 := abs_le.mp (hK (z 1) (z 0) h1 h0)
        have h11 := abs_le.mp (hK (z 1) (z 1) h1 h1)
        simp only [h0, h1, ↓reduceIte, mul_one, g]
        nlinarith [mul_nonneg (sub_nonneg.mpr h00.2) (sub_nonneg.mpr h11.1),
          mul_nonneg (add_nonneg (by linarith : 0 ≤ K (z 0) (z 0) + A)
            (by linarith : 0 ≤ A - K (z 0) (z 0)))
            (show 0 ≤ A by exact _hA),
          mul_self_nonneg (K (z 0) (z 0) - K (z 1) (z 1)),
          mul_self_nonneg (K (z 0) (z 1) + K (z 1) (z 0)),
          mul_self_nonneg (K (z 0) (z 1) - K (z 1) (z 0))]
      · simp [h0, h1, g]
      · simp [h0, h1, g]
      · simp [h0, h1, g]
    _ = 2 * (∫ x, g x ∂μ)^2 := by
      rw [integral_const_mul]
      have hpint := he.integral_comp e.measurableEmbedding (fun p : X × X => g p.1 * g p.2)
      change (∫ z : Fin 2 → X, g (z 0) * g (z 1) ∂(Measure.pi fun _ => μ)) = _ at hpint
      rw [hpint, integral_prod_mul, pow_two]
    _ = _ := by
      have hi : g = B.indicator (fun _ => A) := by
        funext x
        simp [g, Set.indicator]
      rw [hi, integral_indicator_const A hB, smul_eq_mul]
      ring

open Classical in
open PathLaws.DL in
open Classical in
/-- Auxiliary Lean finite-law two-particle probability estimate on compact
height intervals. It uses
`brownian_scaled_equal_time_kernel_compact_bound`,
`masked_two_point_determinant_integral_le`, and
`brownianMelonLaw_interval_count_two_le_factorial_moment`. It supplies an input
to the direct prelimit proof of Corwin–Hammond H3, alongside their limiting
simplicity argument in Proposition 3.12. Scaling convention: DOV
`T:airy-line`. -/
theorem brownianMelonLaw_compact_interval_two_probability (y M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, -M ≤ a → a ≤ b →
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      let P : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
      let C (w : Fin n → NonnegativePath) := (Finset.univ.filter (fun i : Fin n =>
        (w i (Real.toNNReal τ) - center) / Real.sqrt h ∈ Set.Ioc a b)).card
      0 < τ ∧ Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1)) P ∧
      (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂P) ≤ 2 * (A * (b - a))^2 ∧
      2 * P.real {w | 2 ≤ C w} ≤ 2 * (A * (b - a))^2 := by
  obtain ⟨A, hA, hK⟩ := brownian_scaled_equal_time_kernel_compact_bound y M hM
  refine ⟨A, hA, ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with n hn hnpos
  intro a b ha hab
  let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
  let τ := 1 + 2 * y * h
  let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
  let t : ℕ → ℝ≥0 := fun _ => Real.toNNReal τ
  let X := Fin 1 × ℝ
  let μ : Measure X := Measure.count.prod volume
  let B : Set X := Set.univ ×ˢ Set.Ioc a b
  let K (x z : X) := (Real.sqrt h / Real.sqrt τ) * hermiteExtendedFiniteKernel n 0
    ((center + Real.sqrt h * x.2) / Real.sqrt τ)
    ((center + Real.sqrt h * z.2) / Real.sqrt τ)
  let D (z : Fin 2 → X) := (Matrix.of fun i j =>
    K (z i) (z j) * (if z j ∈ B then 1 else 0)).det
  have ht : 0 < τ := (hn a a ha ha).1
  have ht' : 0 < t 0 := Real.toNNReal_pos.mpr ht
  have htval : (t 0 : ℝ) = τ := by simp [t, ht.le]
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _)
  have hB : MeasurableSet B := MeasurableSet.univ.prod measurableSet_Ioc
  -- The finite clock contributes mass one; Lebesgue measure gives interval length.
  have hmeasure : μ B = ENNReal.ofReal (b - a) := by
    change (Measure.count : Measure (Fin 1)).prod volume
      (Set.univ ×ˢ Set.Ioc a b) = _
    rw [Measure.prod_prod]
    simp [Real.volume_Ioc]
  have hfin : μ B ≠ ⊤ := by rw [hmeasure]; exact ENNReal.ofReal_ne_top
  have hreal : μ.real B = b - a := by
    rw [measureReal_def, hmeasure, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hkernel (x z : X) (hx : x ∈ B) (hz : z ∈ B) : |K x z| ≤ A := by
    have hx' : -M ≤ x.2 := le_trans ha (Set.mem_Ioc.mp hx.2).1.le
    have hz' : -M ≤ z.2 := le_trans ha (Set.mem_Ioc.mp hz.2).1.le
    exact (hn x.2 z.2 hx' hz').2
  obtain ⟨hD, _, _, _, hM₂⟩ :=
    brownianMelonLaw_interval_count_moments_scaled n t ht' center (Real.sqrt h) a b hs
  have hDi : Integrable D (Measure.pi fun _ => μ) := by
    simpa only [D, K, B, Set.mem_prod, Set.mem_univ, true_and, htval, μ, X] using hD 2
  let : DecidablePred (fun x : X => x ∈ B) := Classical.decPred _
  have hDJ : D = (fun z : Fin 2 → X => (Matrix.of fun i j =>
      K (z i) (z j) * (if z j ∈ B then 1 else 0)).det) := by
    funext z
    dsimp only [D]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    split_ifs <;> rfl
  have hDi' : Integrable (fun z : Fin 2 → X => (Matrix.of fun i j =>
      K (z i) (z j) * (if z j ∈ B then 1 else 0)).det) (Measure.pi fun _ => μ) := by
    rw [← hDJ]
    exact hDi
  have hdet := masked_two_point_determinant_integral_le μ K B hB hfin A hA.le hkernel hDi'
  rw [← hDJ] at hdet
  have hprob := brownianMelonLaw_interval_count_two_le_factorial_moment
    n t ht' center (Real.sqrt h) a b hs
  have hm : (∫ w : Fin n → NonnegativePath, (((Finset.univ.filter (fun i : Fin n =>
      (w i (t 0) - center) / Real.sqrt h ∈ Set.Ioc a b)).card : ℝ) *
      (((Finset.univ.filter (fun i : Fin n =>
      (w i (t 0) - center) / Real.sqrt h ∈ Set.Ioc a b)).card : ℝ) - 1))
      ∂(brownianMelonLaw n : Measure (Fin n → NonnegativePath))) =
      ∫ z : Fin 2 → X, D z ∂(Measure.pi fun _ => μ) := by
    simpa only [D, K, B, Set.mem_prod, Set.mem_univ, true_and, htval, μ, X] using hM₂
  refine ⟨ht, hprob.1, ?_, ?_⟩
  · rw [hm, ← hreal]
    exact hdet.2
  · calc
      _ ≤ ∫ z : Fin 2 → X, D z ∂(Measure.pi fun _ => μ) := by
        rw [← hm]
        exact hprob.2
      _ ≤ 2 * (A * μ.real B)^2 := hdet.2
      _ = _ := by rw [hreal]

open Classical in
/-- Auxiliary Lean padded-interval covering geometry used in the H3 compact
gap estimate. -/
theorem close_pair_mem_padded_interval (R δ x y : ℝ) (hδ : 0 < δ)
    (hx₀ : -R ≤ x) (hx₁ : x ≤ R) (hxy : x ≤ y) (hgap : y - x ≤ δ) :
    ∃ k : ℕ, k < ⌊2 * R / δ⌋₊ + 1 ∧
      x ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ) ∧
      y ∈ Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ) := by
  let k := ⌊(x + R) / δ⌋₊
  have hz : 0 ≤ (x + R) / δ := div_nonneg (by linarith) hδ.le
  have hklo : (k : ℝ) * δ ≤ x + R := by
    exact (le_div_iff₀ hδ).mp (Nat.floor_le hz)
  have hkhi : x + R < ((k : ℝ) + 1) * δ := by
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x + R) / δ))
  have hkle : k ≤ ⌊2 * R / δ⌋₊ := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  -- Padding by one mesh on the left makes the lower endpoint strict.
  refine ⟨k, by omega, ?_, ?_⟩
  · simp only [Set.mem_Ioc]
    constructor <;> nlinarith
  · simp only [Set.mem_Ioc]
    constructor <;> nlinarith

open Classical in
open PathLaws.DL in
open Classical in
/-- Auxiliary Lean finite interval cover and union bound for the direct
prelimit H3 estimate. It sums
`brownianMelonLaw_compact_interval_two_probability` over the padded grid.
Scaling convention: DOV `T:airy-line`. -/
theorem brownianMelonLaw_padded_interval_union_bound (y R : ℝ) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
      let τ := 1 + 2 * y * h
      let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
      let P : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
      let E (k : ℕ) := {w : Fin n → NonnegativePath | 2 ≤
        (Finset.univ.filter (fun i : Fin n =>
          (w i (Real.toNNReal τ) - center) / Real.sqrt h ∈
            Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ))).card}
      0 < τ ∧ P.real (⋃ k ∈ Finset.range (⌊2 * R / δ⌋₊ + 1), E k) ≤
        9 * A^2 * (2 * R + δ) * δ := by
  obtain ⟨A, hA, hbound⟩ :=
    brownianMelonLaw_compact_interval_two_probability y (R + 1) (by linarith)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with n hn
  intro δ hδ hδ₁
  let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
  let τ := 1 + 2 * y * h
  let center := 2 * Real.sqrt n + 2 * y * (n : ℝ) ^ (1 / 6 : ℝ)
  let P : Measure (Fin n → NonnegativePath) := brownianMelonLaw n
  let E (k : ℕ) := {w : Fin n → NonnegativePath | 2 ≤
    (Finset.univ.filter (fun i : Fin n =>
      (w i (Real.toNNReal τ) - center) / Real.sqrt h ∈
        Set.Ioc (-R - δ + k * δ) (-R + (k + 2) * δ))).card}
  have ht : 0 < τ := (hn (-R) (-R) (by linarith) (le_refl _)).1
  -- Each grid interval lies above the envelope cutoff and has length `3δ`.
  have hE (k : ℕ) : P.real (E k) ≤ (A * (3 * δ))^2 := by
    have hlow : -(R + 1) ≤ -R - δ + k * δ := by
      have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have horder : -R - δ + k * δ ≤ -R + (k + 2) * δ := by nlinarith
    have hk := (hn (-R - δ + k * δ) (-R + (k + 2) * δ) hlow horder).2.2.2
    change 2 * P.real (E k) ≤ _ at hk
    have hl : (-R + ((k : ℝ) + 2) * δ) - (-R - δ + k * δ) = 3 * δ := by ring
    rw [hl] at hk
    linarith
  have hcount : (⌊2 * R / δ⌋₊ + 1 : ℝ) * δ ≤ 2 * R + δ := by
    have hh := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (by positivity : 0 ≤ 2 * R) hδ.le))
    nlinarith
  refine ⟨ht, ?_⟩
  -- Apply the finite union bound and then sum the common interval bound.
  calc
    _ ≤ ∑ k ∈ Finset.range (⌊2 * R / δ⌋₊ + 1), P.real (E k) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊2 * R / δ⌋₊ + 1), (A * (3 * δ))^2 := by
      apply Finset.sum_le_sum
      intro k _
      exact hE k
    _ = 9 * A^2 * ((⌊2 * R / δ⌋₊ + 1 : ℝ) * δ) * δ := by simp; ring
    _ ≤ _ := by gcongr

end PathLaws
