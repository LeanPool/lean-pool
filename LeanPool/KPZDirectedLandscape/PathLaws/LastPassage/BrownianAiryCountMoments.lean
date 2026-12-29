/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmIdentity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryCountGenerating

/-! # Brownian airy count moments -/

@[expose] public section

open Polynomial Set
open scoped NNReal

namespace PathLaws

/-- Auxiliary Lean polynomial extraction for the interval PGF used in the H2/H3
count derivation supporting Corwin–Hammond Proposition 3.12, H2/H3. The PGF
input is the accepted
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`; finite
count support supplies its polynomial degree bound. -/
theorem finite_count_pgf_expansion_coeff (N K : ℕ) (p a : ℕ → ℝ)
    (h : ∀ s ∈ Ioo (-1 : ℝ) 0,
      (∑ j ∈ Finset.range (N + 1), p j * (1 + s) ^ j) =
        ∑ j ∈ Finset.range (K + 1), a j * s ^ j) (k : ℕ) :
    (∑ j ∈ Finset.range (N + 1), p j * (j.choose k : ℝ)) =
      if k ≤ K then a k else 0 := by
  let P : ℝ[X] := ∑ j ∈ Finset.range (N + 1), C (p j) * (1 + X)^j
  let Q : ℝ[X] := ∑ j ∈ Finset.range (K + 1), C (a j) * X^j
  -- Equality on an interval identifies the two polynomials.
  have he : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 0)).mono ?_
    intro s hs
    simpa [P, Q, eval_finsetSum] using h s hs
  -- Extract the binomial coefficient from each shifted power.
  have hP : P.coeff k = ∑ j ∈ Finset.range (N + 1), p j * (j.choose k : ℝ) := by
    dsimp only [P]
    rw [← lcoeff_apply, map_sum]
    simp [lcoeff_apply, coeff_C_mul, coeff_one_add_X_pow]
  have hQ : Q.coeff k = if k ≤ K then a k else 0 := by
    classical
    dsimp only [Q]
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  rw [← hP, he, hQ]



open Classical in
/-- Auxiliary Lean specialization of the accepted signed Hermite Fredholm
identity to an interval count, supporting the H2/H3 finite-count arguments.
This is an auxiliary Lean derivation for Corwin–Hammond Proposition 3.12,
H2/H3. The source scaling is DOV `T:airy-line`; the accepted analytic input is
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem brownianChamberEntranceHistoryLaw_interval_count_fredholm (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (B : Set ℝ) (hB : MeasurableSet B)
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    let X := Fin 1 × ℝ
    let μ : MeasureTheory.Measure X := MeasureTheory.Measure.count.prod MeasureTheory.volume
    let H (Y : Fin 1 → BrownianChamber N) := z ^
      (Finset.univ.filter (fun i : Fin N => (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card
    let K (x y : X) := hermiteExtendedFiniteKernel N 0 x.2 y.2 *
      (if y.2 ∈ B then 1 - z else 0)
    MeasureTheory.Integrable H (brownianChamberEntranceHistoryLaw N t 1) ∧
    (∀ m, MeasureTheory.Integrable (fun x : Fin m → X =>
      (Matrix.of fun i j => K (x i) (x j)).det) (MeasureTheory.Measure.pi fun _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(MeasureTheory.Measure.pi fun _
        => μ)|) ∧
    (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t 1) =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(MeasureTheory.Measure.pi fun _
          => μ) := by
  classical
  intro X μ H K
  let q : Fin 1 → ℝ → ℝ := fun _ x => if x ∈ B then z else 1
  -- The interval mask is measurable and bounded by one.
  have hq (l : Fin 1) : Measurable (q l) :=
    measurable_const.piecewise hB measurable_const
  have hb (l : Fin 1) (x : ℝ) : |q l x| ≤ 1 := by
    by_cases hx : x ∈ B
    · simp [q, hx, abs_of_nonneg hz₀, hz₁]
    · simp [q, hx]
  have hs : StrictMono (fun l : Fin 1 => t l) := by
    intro a b hab
    exact (not_lt_of_ge (Subsingleton.elim a b).ge hab).elim
  obtain ⟨hI, hD, hS, hE⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity N 0 t ht hs 1 le_rfl q hq hb
  -- Multiplying the mask over particles gives the interval count power.
  have hH (Y : Fin 1 → BrownianChamber N) :
      (∏ l : Fin 1, ∏ i : Fin N, q l ((Y l).val i / Real.sqrt (t l : ℝ))) = H Y := by
    simp only [Fin.prod_univ_one, q, H]
    rw [← Finset.prod_filter]
    simp
  -- At a single clock all time differences vanish.
  have hK (x y : X) : hermiteExtendedFiniteKernel N
      (Real.log (t y.1 : ℝ) / 2 - Real.log (t x.1 : ℝ) / 2) x.2 y.2 *
      (1 - q y.1 y.2) = K x y := by
    have he : x.1 = y.1 := Subsingleton.elim _ _
    rw [he]
    by_cases hy : y.2 ∈ B <;> simp [q, K, hy]
  exact ⟨by simpa only [hH] using hI, by simpa only [hK] using hD,
    by simpa only [hK] using hS, by simpa only [hH, hK] using hE⟩

open Classical in
/-- Auxiliary Lean conversion of the interval-count PGF to powers of `z - 1`,
used for H2/H3. It follows from
`brownianChamberEntranceHistoryLaw_interval_count_fredholm`, which specializes
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem brownianChamberEntranceHistoryLaw_interval_count_shifted_fredholm (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (B : Set ℝ) (hB : MeasurableSet B)
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    let X := Fin 1 × ℝ
    let μ : MeasureTheory.Measure X := MeasureTheory.Measure.count.prod MeasureTheory.volume
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    MeasureTheory.Integrable (fun Y => z ^ (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card)
        (brownianChamberEntranceHistoryLaw N t 1) ∧
    (∀ m, MeasureTheory.Integrable (D m) (MeasureTheory.Measure.pi fun _ => μ)) ∧
    (∫ Y, z ^ (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card ∂
        brownianChamberEntranceHistoryLaw N t 1) =
      ∑' m : ℕ, (z - 1)^m / m.factorial *
        ∫ x : Fin m → X, D m x ∂(MeasureTheory.Measure.pi fun _ => μ) := by
  classical
  intro X μ D
  -- At zero, the accepted identity supplies integrability of each coefficient.
  obtain ⟨_, hD, _, _⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_fredholm N t ht B hB 0 (le_refl _) (by
      norm_num)
  have hI : ∀ m, MeasureTheory.Integrable (D m) (MeasureTheory.Measure.pi fun _ => μ) := by
    simpa [D] using hD
  obtain ⟨hPGF, _, _, hE⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_fredholm N t ht B hB z hz₀ hz₁
  refine ⟨hPGF, hI, ?_⟩
  -- Factor the common mask scalar out of every row of each determinant.
  have hdet (m : ℕ) (x : Fin m → X) :
      (Matrix.of fun i j => hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 - z else 0)).det = (1 - z)^m * D m x := by
    have hm : (Matrix.of fun i j => hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 - z else 0)) =
        (1 - z) • (Matrix.of fun i j => hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
          (if (x j).2 ∈ B then 1 else 0)) := by
      ext i j
      by_cases h : (x j).2 ∈ B <;> simp [h, mul_comm]
    rw [hm, Matrix.det_smul]
    simp [D]
  -- Move the scalar through the integral and combine the two signs.
  convert hE using 1
  apply tsum_congr
  intro m
  simp_rw [hdet, MeasureTheory.integral_const_mul]
  have hs : (-1 : ℝ)^m * (1 - z)^m = (z - 1)^m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [← hs]
  ring

open Classical in
/-- Auxiliary Lean occupied-mode rank argument: masked determinants above the
particle count vanish. This truncates the interval PGF polynomial used in the
H2/H3 count derivation; its Fredholm input is
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem masked_hermite_equalTime_det_eq_zero {N m : ℕ} (hNm : N < m)
    (x : Fin m → ℝ) (B : Set ℝ) :
    (Matrix.of fun i j => hermiteExtendedFiniteKernel N 0 (x i) (x j) *
      (if x j ∈ B then 1 else 0 : ℝ)).det = 0 := by
  let A : Matrix (Fin m) (Fin N) ℝ := fun i p => hermiteMode p.val (x i)
  let C : Matrix (Fin N) (Fin m) ℝ := fun p j =>
    hermiteMode p.val (x j) * (if x j ∈ B then 1 else 0)
  -- Factor the equal-time kernel through the N occupied Hermite modes.
  have hfactor : (Matrix.of fun i j => hermiteExtendedFiniteKernel N 0 (x i) (x j) *
      (if x j ∈ B then 1 else 0 : ℝ)) = A * C := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hermiteExtendedFiniteKernel_nonpos _ _ _ _ le_rfl, hermiteOccupied,
      mul_zero, Real.exp_zero, one_mul, Matrix.of_apply,
      A, C, ← mul_assoc, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun p => hermiteMode p (x i) * hermiteMode p (x j))]
  -- A nonzero determinant would force rank m, exceeding the N columns.
  rw [hfactor]
  by_contra hdet
  have hm := Matrix.rank_of_det_ne_zero hdet
  have hN : (A * C).rank ≤ N := (Matrix.rank_mul_le_left A C).trans (Matrix.rank_le_width A)
  rw [hm, Fintype.card_fin] at hN
  exact (Nat.not_le_of_lt hNm) hN

open Classical in
/-- Auxiliary finite Fredholm expansion for the H2/H3 interval-count argument,
using `brownianChamberEntranceHistoryLaw_interval_count_shifted_fredholm` and
`masked_hermite_equalTime_det_eq_zero`. The accepted Fredholm input is
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (B : Set ℝ) (hB : MeasurableSet B)
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    let X := Fin 1 × ℝ
    let μ : MeasureTheory.Measure X := MeasureTheory.Measure.count.prod MeasureTheory.volume
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    MeasureTheory.Integrable (fun Y => z ^ (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card)
        (brownianChamberEntranceHistoryLaw N t 1) ∧
    (∀ m, MeasureTheory.Integrable (D m) (MeasureTheory.Measure.pi fun _ => μ)) ∧
    (∫ Y, z ^ (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card ∂
        brownianChamberEntranceHistoryLaw N t 1) =
      ∑ m ∈ Finset.range (N + 1), (z - 1)^m / m.factorial *
        ∫ x : Fin m → X, D m x ∂(MeasureTheory.Measure.pi fun _ => μ) := by
  classical
  intro X μ D
  obtain ⟨hPGF, hI, hE⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_shifted_fredholm N t ht B hB z hz₀ hz₁
  refine ⟨hPGF, hI, hE.trans ?_⟩
  -- The determinant vanishes whenever its size exceeds the number of modes.
  apply tsum_eq_sum
  intro m hm
  change (z - 1)^m / m.factorial *
    ∫ x : Fin m → X, D m x ∂(MeasureTheory.Measure.pi fun _ => μ) = 0
  have hNm : N < m := by simpa using hm
  have hzero : D m = 0 := by
    funext x
    exact masked_hermite_equalTime_det_eq_zero hNm (fun i => (x i).2) B
  simp [hzero]

open Classical in
/-- The bounded-count integral identity obtained by partitioning the space into
the finitely many measurable count atoms and integrating each atom. -/
theorem integral_of_bounded_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (N : ℕ) (count : Ω → ℕ) (hcount : Measurable count)
    (hN : ∀ ω, count ω ≤ N) (g : ℕ → ℝ) :
    MeasureTheory.Integrable (fun ω => g (count ω)) μ ∧
    (∫ ω, g (count ω) ∂μ) =
      ∑ j ∈ Finset.range (N + 1), μ.real {ω | count ω = j} * g j := by
  classical
  let E (j : ℕ) : Set Ω := {ω | count ω = j}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    hcount (measurableSet_singleton j)
  have hpart : (fun ω => g (count ω)) =
      fun ω => ∑ j ∈ Finset.range (N + 1), (E j).indicator (fun _ => g j) ω := by
    funext ω
    symm
    rw [Finset.sum_eq_single (count ω)]
    · simp [E]
    · intro j _ hj
      exact Set.indicator_of_notMem (show ω ∉ E j from Ne.symm hj) _
    · exact fun h => (h (Finset.mem_range_succ_iff.mpr (hN ω))).elim
  -- The finite sum of atom indicators is integrable.
  have hI : MeasureTheory.Integrable (fun ω => g (count ω)) μ := by
    rw [hpart]
    exact MeasureTheory.integrable_finsetSum _ (fun j _ =>
      (MeasureTheory.integrable_const (g j)).indicator (hE j))
  refine ⟨hI, ?_⟩
  -- Integrate the finite atom partition term by term.
  rw [hpart, MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_indicator_const _ (hE j), smul_eq_mul]
  · intro j _
    exact (MeasureTheory.integrable_const (g j)).indicator (hE j)

open Classical in
/-- Auxiliary Lean extraction of the first two interval-count factorial
moments from the finite Fredholm PGF. It uses
`brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm`, the
bounded-count partition identity `integral_of_bounded_count`, and
`finite_count_pgf_expansion_coeff`; the PGF ultimately uses the accepted
`brownianChamberEntranceHistoryLaw_hermite_signed_fredholm_identity`. -/
theorem brownianChamberEntranceHistoryLaw_interval_count_moments (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (B : Set ℝ) (hB : MeasurableSet B) :
    let X := Fin 1 × ℝ
    let μ : MeasureTheory.Measure X := MeasureTheory.Measure.count.prod MeasureTheory.volume
    let ν := brownianChamberEntranceHistoryLaw N t 1
    let C (Y : Fin 1 → BrownianChamber N) := (Finset.univ.filter (fun i : Fin N =>
      (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B)).card
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    (∀ m, MeasureTheory.Integrable (D m) (MeasureTheory.Measure.pi fun _ => μ)) ∧
    MeasureTheory.Integrable (fun Y => (C Y : ℝ)) ν ∧
    MeasureTheory.Integrable (fun Y => (C Y : ℝ) * ((C Y : ℝ) - 1)) ν ∧
    (∫ Y, (C Y : ℝ) ∂ν) =
      ∫ x : Fin 1 → X, D 1 x ∂(MeasureTheory.Measure.pi fun _ => μ) ∧
    (∫ Y, (C Y : ℝ) * ((C Y : ℝ) - 1) ∂ν) =
      ∫ x : Fin 2 → X, D 2 x ∂(MeasureTheory.Measure.pi fun _ => μ) := by
  classical
  intro X μ ν C D
  let : MeasureTheory.IsProbabilityMeasure ν :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure N t ht 1
  -- The count is a finite sum of measurable membership indicators.
  have hC : Measurable C := by
    have hi (i : Fin N) : MeasurableSet {Y : Fin 1 → BrownianChamber N |
        (Y 0).val i / Real.sqrt (t 0 : ℝ) ∈ B} := by
      have hm : Measurable (fun Y : Fin 1 → BrownianChamber N =>
          (Y 0).val i / Real.sqrt (t 0 : ℝ)) :=
        ((measurable_pi_apply i).comp (measurable_subtypeVal.comp
          (measurable_pi_apply (0 : Fin 1)))).div_const _
      exact hB.preimage hm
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
    ∫ x : Fin j → X, D j x ∂(MeasureTheory.Measure.pi fun _ => μ)
  -- The finite Fredholm identity gives the shifted polynomial on an interval.
  have hpoly : ∀ s ∈ Ioo (-1 : ℝ) 0,
      (∑ j ∈ Finset.range (N + 1), p j * (1 + s) ^ j) =
        ∑ j ∈ Finset.range (N + 1), a j * s ^ j := by
    intro s hs
    have hz₀ : 0 ≤ 1 + s := by linarith [hs.1]
    have hz₁ : 1 + s ≤ 1 := by linarith [hs.2]
    have hF := (brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm
      N t ht B hB (1 + s) hz₀ hz₁).2.2
    rw [(integral_of_bounded_count ν N C hC hCN (fun j => (1 + s) ^ j)).2] at hF
    convert hF using 1; simp only [a, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hI := (brownianChamberEntranceHistoryLaw_interval_count_finite_fredholm
    N t ht B hB 1 (by norm_num) (by norm_num)).2.1
  refine ⟨hI, (integral_of_bounded_count ν N C hC hCN (fun j => (j : ℝ))).1,
    (integral_of_bounded_count ν N C hC hCN (fun j => (j : ℝ) * ((j : ℝ) - 1))).1, ?_, ?_⟩
  -- Extract the first coefficient, including the zero-particle case.
  · rw [(integral_of_bounded_count ν N C hC hCN (fun j => (j : ℝ))).2]
    have h := finite_count_pgf_expansion_coeff N N p a hpoly 1
    simp only [Nat.choose_one_right] at h
    rw [h]
    by_cases hn : 1 ≤ N
    · simp [hn, a]
    · have hz : D 1 = 0 := by
        funext x
        exact masked_hermite_equalTime_det_eq_zero (by omega) (fun i => (x i).2) B
      simp [hn, hz]
  -- Twice the second coefficient is the second factorial moment.
  · rw [(integral_of_bounded_count ν N C hC hCN (fun j => (j : ℝ) * ((j : ℝ) - 1))).2]
    have h := finite_count_pgf_expansion_coeff N N p a hpoly 2
    have hh : (∑ j ∈ Finset.range (N + 1), p j * ((j : ℝ) * ((j : ℝ) - 1))) =
        2 * (∑ j ∈ Finset.range (N + 1), p j * (j.choose 2 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_choose_two]
      ring
    rw [hh, h]
    by_cases hn : 2 ≤ N
    · simp [hn, a]
    · have hz : D 2 = 0 := by
        funext x
        exact masked_hermite_equalTime_det_eq_zero (by omega) (fun i => (x i).2) B
      simp [hn, hz]

open Classical in
/-- The positive affine rescaling identifies a physical interval count with
its normalized Hermite-coordinate interval. Scaling convention: DOV
`T:airy-line`. -/
theorem brownian_edge_interval_count_eq (N : ℕ) (x : Fin N → ℝ)
    (center scale time a b : ℝ) (hscale : 0 < scale) (htime : 0 < time) :
    (Finset.univ.filter (fun i : Fin N => (x i - center) / scale ∈ Set.Ioc a b)).card =
      (Finset.univ.filter (fun i : Fin N => x i / time ∈
        Set.Ioc ((center + scale * a) / time) ((center + scale * b) / time))).card := by
  classical
  -- Both affine transformations preserve the lower and upper comparisons.
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioc,
    lt_div_iff₀ hscale, div_le_iff₀ hscale, div_lt_div_iff_of_pos_right htime,
    div_le_div_iff_of_pos_right htime]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

open MeasureTheory in
open Classical in
/-- Auxiliary Lean variance estimate from the symmetric equal-time kernel.
`measurePreserving_finTwoArrow` identifies the coordinate integral with the
product integral; this supplies the count variance input for H2. -/
theorem airy_equal_time_det_second_moment_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) (B : Set X)
    (hK : ∀ x y, K x y = K y x)
    (hD : Integrable (fun x => K x x * (if x ∈ B then 1 else 0)) μ)
    (h₂ : Integrable (fun z : Fin 2 → X =>
      (Matrix.of fun i j => K (z i) (z j) * (if z j ∈ B then 1 else 0)).det)
        (Measure.pi fun _ => μ)) :
    (∫ z : Fin 2 → X,
      (Matrix.of fun i j => K (z i) (z j) * (if z j ∈ B then 1 else 0)).det
        ∂(Measure.pi fun _ => μ)) ≤
      (∫ x, K x x * (if x ∈ B then 1 else 0) ∂μ)^2 := by
  let d (x : X) := K x x * (if x ∈ B then 1 else 0)
  let e : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e (Measure.pi fun _ => μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  -- The product of the diagonal terms is integrable on the two-point space.
  have hp : Integrable (fun z : Fin 2 → X => d (z 0) * d (z 1))
      (Measure.pi fun _ => μ) :=
    he.integrable_comp_of_integrable (hD.mul_prod hD)
  calc
    _ ≤ ∫ z : Fin 2 → X, d (z 0) * d (z 1) ∂(Measure.pi fun _ => μ) := by
      -- Symmetry makes the off-diagonal contribution a nonnegative square.
      apply integral_mono h₂ hp
      intro z
      dsimp only
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply]
      change d (z 0) * d (z 1) -
        (K (z 0) (z 1) * (if z 1 ∈ B then 1 else 0)) *
        (K (z 1) (z 0) * (if z 0 ∈ B then 1 else 0)) ≤ d (z 0) * d (z 1)
      rw [sub_le_self_iff, hK (z 1) (z 0)]
      split_ifs <;> simp [← sq, sq_nonneg]
    _ = ∫ p : X × X, d p.1 * d p.2 ∂(μ.prod μ) :=
      he.integral_comp e.measurableEmbedding (fun p : X × X => d p.1 * d p.2)
    _ = _ := by
      -- Fubini factors the remaining integral into the square of the mean.
      rw [integral_prod_mul]
      exact (pow_two _).symm

open MeasureTheory in
open Classical in
open PathLaws.DL in
open Classical in
/-- The actual melon interval-count moments transfer from the chamber law via
`brownianMelonLaw_reversed_history` and
`brownianChamberEntranceHistoryLaw_interval_count_moments`, with the interval
identity `brownian_edge_interval_count_eq`. Scaling convention: DOV
`T:airy-line`; these are auxiliary H2/H3 count estimates. -/
theorem brownianMelonLaw_interval_count_moments_normalized (N : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (center scale a b : ℝ) (hscale : 0 < scale) :
    let B := Set.Ioc ((center + scale * a) / Real.sqrt (t 0 : ℝ))
      ((center + scale * b) / Real.sqrt (t 0 : ℝ))
    letI : DecidablePred (· ∈ B) := Classical.decPred _
    let C (w : Fin N → NonnegativePath) := (Finset.univ.filter (fun i : Fin N =>
      (w i (t 0) - center) / scale ∈ Set.Ioc a b)).card
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod volume
    let D (m : ℕ) (x : Fin m → X) := (Matrix.of fun i j =>
      hermiteExtendedFiniteKernel N 0 (x i).2 (x j).2 *
        (if (x j).2 ∈ B then 1 else 0)).det
    (∀ m, Integrable (D m) (Measure.pi fun _ => μ)) ∧
    Integrable (fun w => (C w : ℝ)) (brownianMelonLaw N : Measure _) ∧
    Integrable (fun w => (C w : ℝ) * ((C w : ℝ) - 1))
      (brownianMelonLaw N : Measure _) ∧
    (∫ w, (C w : ℝ) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 1 → X, D 1 x ∂(Measure.pi fun _ => μ) ∧
    (∫ w, (C w : ℝ) * ((C w : ℝ) - 1) ∂(brownianMelonLaw N : Measure _)) =
      ∫ x : Fin 2 → X, D 2 x ∂(Measure.pi fun _ => μ) := by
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
  -- The interval count is a finite sum of measurable indicators on the common carrier.
  have hQ : Measurable Q := by
    have hi (i : Fin N) : MeasurableSet {v : Fin 1 → Fin N → ℝ |
        v 0 i / Real.sqrt (t 0 : ℝ) ∈ B} := by
      have hm : Measurable (fun v : Fin 1 → Fin N → ℝ => v 0 i / Real.sqrt (t 0 : ℝ)) :=
        ((measurable_pi_apply i).comp (measurable_pi_apply (0 : Fin 1))).div_const _
      exact measurableSet_Ioc.preimage hm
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
  -- Reversal permutes the particles, and positive scaling gives the exact endpoints.
  have htpos : 0 < Real.sqrt (t 0 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  have hcount : Q ∘ E = C := by
    funext w
    dsimp only [Q, Function.comp_apply, E, B, Fin.val_zero]
    have hedge := (brownian_edge_interval_count_eq N (fun i => w (Fin.rev i) (t 0))
      center scale (Real.sqrt (t 0 : ℝ)) a b hscale htpos).symm
    have hedge' : (Finset.univ.filter (fun i : Fin N =>
        w (Fin.rev i) (t 0) / Real.sqrt (t 0 : ℝ) ∈ B)).card =
        (Finset.univ.filter (fun i : Fin N =>
        (w (Fin.rev i) (t 0) - center) / scale ∈ Set.Ioc a b)).card := by
      convert hedge using 1
      congr 1
      ext i
      simp [B]
    rw [hedge']
    apply Finset.card_equiv (Fin.revPerm : Fin N ≃ Fin N)
    intro i
    simp [Fin.revPerm]
  let f (n : ℕ) : ℝ := n
  let g (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hf : Measurable (fun v => f (Q v)) := (measurable_of_countable f).comp hQ
  have hg : Measurable (fun v => g (Q v)) := hf.mul (hf.sub measurable_const)
  obtain ⟨hD, hI₁, hI₂, hM₁, hM₂⟩ :=
    brownianChamberEntranceHistoryLaw_interval_count_moments N t ht B measurableSet_Ioc
  have hI₁' : Integrable (fun Y => f (R Y)) (brownianChamberEntranceHistoryLaw N t 1) := by
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter] using hI₁
  have hI₂' : Integrable (fun Y => g (R Y)) (brownianChamberEntranceHistoryLaw N t 1) := by
    simpa only [g, R, Q, V, Fin.val_zero, Finset.card_filter] using hI₂
  -- Transfer both integrabilities and both moment integrals through the common law.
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
  obtain ⟨hfI, hfM⟩ := htransfer f hf hI₁'
  obtain ⟨hgI, hgM⟩ := htransfer g hg hI₂'
  refine ⟨?_, hfI, hgI, ?_, ?_⟩
  · simpa only [D, μ, X] using hD
  · rw [hfM]
    simpa only [f, R, Q, V, Fin.val_zero, Finset.card_filter, D, μ, X] using hM₁
  · rw [hgM]
    simpa only [g, R, Q, V, Fin.val_zero, Finset.card_filter, D, μ, X] using hM₂

end PathLaws
