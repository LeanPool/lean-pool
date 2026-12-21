/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLogTimeCellTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGeneralOnePointTail
public import Mathlib.Analysis.PSeries

/-! Measurability for the global log-time barrier, Brownian tail route Step 6. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

/-- A strict continuous crossing is witnessed at a rational time
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem continuous_strict_crossing_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hc : ∀ ω, Continuous (fun t => F t ω))
    (hm : ∀ t, Measurable (F t)) :
    MeasurableSet {ω | ∃ t : ℝ, a t < F t ω} := by
  classical
  -- Global measurability: reduce a strict crossing to rational times.
  have heq : {ω | ∃ t : ℝ, a t < F t ω} =
      ⋃ q : ℚ, {ω | a q < F q ω} := by
    ext ω
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨q, _, _, hq⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
        Rat.cast_strictMono.monotone t
      have hlim : Filter.Tendsto (fun k => F (q k) ω - a (q k)) Filter.atTop
          (nhds (F t ω - a t)) :=
        ((hc ω).continuousAt.tendsto.comp hq).sub (ha.continuousAt.tendsto.comp hq)
      obtain ⟨k, hk⟩ := (hlim.eventually (eventually_gt_nhds (sub_pos.mpr ht))).exists
      exact Set.mem_iUnion.mpr ⟨q k, sub_pos.mp hk⟩
    · intro h
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h
      exact ⟨q, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (hm q)

/-- The strict global log-time barrier event is measurable (DOV `P:cross-prob`). -/
theorem measurableSet_brownian_global_log_time_barrier (n : ℕ+) (m B : ℝ) :
    MeasurableSet {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
      m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^
        ((2 : ℝ) / 3) <
      (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.exp (-u / 2) * shortExitBulkValue n 0
          (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt (n.val : ℝ))} := by
  apply continuous_strict_crossing_measurable
  · have harg : Continuous (fun u : ℝ => 1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) * |u|) :=
      continuous_const.add (continuous_const.mul continuous_abs)
    have hlog := harg.log (fun u => (show 0 < 1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) * |u| by
      have : 0 ≤ (n.val : ℝ) ^ ((1 : ℝ) / 3) * |u| := mul_nonneg (Real.rpow_nonneg (by positivity)
        _) (abs_nonneg _)
      linarith).ne')
    exact continuous_const.add (continuous_const.mul
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp hlog))
  · intro g
    exact continuous_const.mul (((Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul
      (continuous_shortExitBulkValue_log n g)).sub continuous_const)
  · intro u
    exact (((measurable_shortExitBulkValue n 0 (Real.toNNReal (Real.exp u))
      zero_le).const_mul (Real.exp (-u / 2))).sub_const _).const_mul _

/-- A three-halves power of a sum dominates half the sum of the powers
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem half_sum_rpow_le_rpow_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ ((3 : ℝ) / 2) + y ^ ((3 : ℝ) / 2)) / 2 ≤
      (x + y) ^ ((3 : ℝ) / 2) := by
  have hxp := Real.rpow_le_rpow hx (show x ≤ x + y by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hyp := Real.rpow_le_rpow hy (show y ≤ x + y by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

/-- The logarithmic allowance turns each three-halves tail into a summable
inverse-square weight (Brownian tail route Step 6, `P:cross-prob`). -/
theorem log_allowance_exp_bound (c b m : ℝ) (k : ℕ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hlarge : 4 ≤ c * b ^ ((3 : ℝ) / 2)) :
    Real.exp (-c * (m + b * (Real.log (1 + (k : ℝ))) ^ ((2 : ℝ) / 3)) ^
      ((3 : ℝ) / 2)) ≤
      Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2)) / (1 + (k : ℝ)) ^ 2 := by
  -- Logarithmic summation: extract an inverse-square cell weight.
  have hk : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hl : 0 ≤ Real.log (1 + (k : ℝ)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hlpow : ((Real.log (1 + (k : ℝ))) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      Real.log (1 + (k : ℝ)) := by
    rw [← Real.rpow_mul hl]
    norm_num
  have hp : (b * (Real.log (1 + (k : ℝ))) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      b ^ ((3 : ℝ) / 2) * Real.log (1 + (k : ℝ)) := by
    rw [Real.mul_rpow hb (Real.rpow_nonneg hl _), hlpow]
  have hsum := half_sum_rpow_le_rpow_add hm
    (mul_nonneg hb (Real.rpow_nonneg hl ((2 : ℝ) / 3)))
  rw [hp] at hsum
  have hprod : 4 * Real.log (1 + (k : ℝ)) ≤
      (c * b ^ ((3 : ℝ) / 2)) * Real.log (1 + (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hlarge hl
  have hexp : -c * (m + b * (Real.log (1 + (k : ℝ))) ^ ((2 : ℝ) / 3)) ^
      ((3 : ℝ) / 2) ≤ -(c / 2) * m ^ ((3 : ℝ) / 2) -
        2 * Real.log (1 + (k : ℝ)) := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hsum)]
  calc
    _ ≤ Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2) -
        2 * Real.log (1 + (k : ℝ))) := Real.exp_le_exp.mpr hexp
    _ = _ := by
      rw [Real.exp_sub, show 2 * Real.log (1 + (k : ℝ)) =
        Real.log ((1 + (k : ℝ)) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (pow_pos hk 2)]

/-- The one-point tail in the exact log-time normalization (Brownian tail route
Step 6, `P:cross-prob`). -/
theorem brownian_log_time_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ (u m : ℝ), 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g |
          m ≤ |(n.val : ℝ) ^ ((1 : ℝ) / 6) *
            (Real.exp (-u / 2) * shortExitBulkValue n 0
              (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt (n.val : ℝ))|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_bulk_general_one_point_tail
  -- One-point normalization: invert the exact Brownian scaling factor.
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind u m hm
  let N : ℝ := n.val
  let t : ℝ≥0 := Real.toNNReal (Real.exp u)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have ht : 0 < t := by dsimp [t]; exact Real.toNNReal_pos.mpr (Real.exp_pos u)
  have htval : (t : ℝ) = Real.exp u := by simp [t, Real.toNNReal_of_nonneg (Real.exp_pos u).le]
  have hs : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have he : Real.exp (-u / 2) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add]; simp only [show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
  have hn : N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  have hf : 0 ≤ N ^ ((1 : ℝ) / 6) * Real.exp (-u / 2) := by positivity
  have hd : 0 ≤ Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6) := by positivity
  have hprod : (Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6)) *
      (N ^ ((1 : ℝ) / 6) * Real.exp (-u / 2)) = 1 := by
    rw [htval, hs]
    calc
      _ = (Real.exp (-u / 2) * Real.exp (u / 2)) *
          (N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) := by ring
      _ = 1 := by rw [he, hn]; norm_num
  have hid (w : ℝ) : N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) * w - 2 * Real.sqrt N) =
      (N ^ ((1 : ℝ) / 6) * Real.exp (-u / 2)) *
        (w - 2 * Real.sqrt (N * (t : ℝ))) := by
    rw [htval, Real.sqrt_mul hN.le, hs]
    calc
      _ = (N ^ ((1 : ℝ) / 6) * Real.exp (-u / 2)) *
          (w - 2 * (Real.sqrt N * Real.exp (u / 2))) + 2 * N ^ ((1 : ℝ) / 6) * Real.sqrt N *
          (Real.exp (-u / 2) * Real.exp (u / 2) - 1) := by ring
      _ = _ := by rw [he]; ring
  have hsub : {g | m ≤ |N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
      shortExitBulkValue n 0 t zero_le g - 2 * Real.sqrt N)|} ⊆
      {g | m * (Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6)) ≤
        |shortExitBulkValue n 0 t zero_le g - 2 * Real.sqrt (N * (t : ℝ))|} := by
    intro g hg
    have hh := mul_le_mul_of_nonneg_left hg hd
    rw [hid, abs_mul, abs_of_nonneg hf, ← mul_assoc, hprod, one_mul] at hh
    change m * (Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6)) ≤ _
    simpa only [mul_comm] using hh
  let : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  exact (MeasureTheory.measureReal_mono hsub).trans (htail n t ht P hB hind m hm)

/-- Every real log-time lies in a positive or negative closed cell, with its
index bounded by its scaled distance from zero (Brownian tail route Step 6,
`P:cross-prob`). -/
theorem real_mem_signed_cell (δ u : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 ∧
      (u = δ * ((k : ℝ) + s) ∨ u = -(δ * ((k : ℝ) + s))) ∧
      (k : ℝ) ≤ |u| / δ := by
  let x := |u| / δ
  have hx : 0 ≤ x := div_nonneg (abs_nonneg u) hδ.le
  let k : ℕ := ⌊x⌋₊
  have hk : (k : ℝ) ≤ x := Nat.floor_le hx
  have hk' : x < (k : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one x
    simpa only [Nat.cast_add, Nat.cast_one] using h
  refine ⟨k, x - k, ⟨sub_nonneg.mpr hk, by linarith⟩, ?_, hk⟩
  have hval : δ * ((k : ℝ) + (x - k)) = |u| := by
    dsimp [x]
    field_simp
    ring
  rcases le_total 0 u with hu | hu
  · left
    rw [hval, abs_of_nonneg hu]
  · right
    rw [hval, abs_of_nonpos hu, neg_neg]

/-- The inverse-square weights for the log-time cells are summable
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem summable_log_time_cell_weights :
    Summable (fun k : ℕ => 1 / (1 + (k : ℝ)) ^ 2) := by
  have h := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h

/-- A positive excursion on a log-time cell is controlled by its left endpoint
and its oscillation (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_log_time_cell_upper_tail :
    ∃ K c A b : ℝ, 0 < K ∧ 0 < c ∧ 0 < A ∧ 0 < b ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ (u m : ℝ), 0 ≤ m →
        let N : ℝ := n.val
        let δ := N ^ (-(1 : ℝ) / 3)
        let C := 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))
        let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
          (Real.exp (-(u + δ * s) / 2) * shortExitBulkValue n 0
            (Real.toNNReal (Real.exp (u + δ * s))) zero_le g - 2 * Real.sqrt N)
        (rectangleBrownianInputLaw n P).real {g | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          2 * C * m < F s g} ≤
          K * Real.exp (-c * (C * m) ^ ((3 : ℝ) / 2)) +
            A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨K, c, hK, hc, hpoint⟩ := brownian_log_time_one_point_tail
  obtain ⟨A, b, hA, hb, hcell⟩ := brownian_log_time_cell_tail
  refine ⟨K, c, A, b, hK, hc, hA, hb, ?_⟩
  intro n P _ hB hind u m hm
  dsimp only
  let N : ℝ := n.val
  let δ := N ^ (-(1 : ℝ) / 3)
  let C : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))
  let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
    (Real.exp (-(u + δ * s) / 2) * shortExitBulkValue n 0
      (Real.toNNReal (Real.exp (u + δ * s))) zero_le g - 2 * Real.sqrt N)
  let ν := rectangleBrownianInputLaw n P
  let : MeasureTheory.IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P
    hB hind
  have hC : 0 < C := by
    dsimp [C]
    have hq : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    positivity
  have hsub : {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, 2 * C * m < F s g} ⊆
      {g | C * m ≤ |F 0 g|} ∪
      {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        C * m < |F s g - F t g|} := by
    intro g ⟨s, hs, hgt⟩
    by_cases ha : C * m ≤ |F 0 g|
    · exact Or.inl ha
    · right
      refine ⟨s, hs, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hF := le_abs_self (F s g - F 0 g)
      have h0 := le_abs_self (F 0 g)
      have hnot := not_le.mp ha
      nlinarith only [hgt, hF, h0, hnot]
  have hp : ν.real {g | C * m ≤ |F 0 g|} ≤
      K * Real.exp (-c * (C * m) ^ ((3 : ℝ) / 2)) := by
    simpa only [F, mul_zero, add_zero] using hpoint n P hB hind u (C * m) (mul_nonneg hC.le hm)
  have ho : ν.real {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      C * m < |F s g - F t g|} ≤ A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
    exact (hcell n P hB hind u m hm).2
  exact (MeasureTheory.measureReal_mono hsub).trans
    ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add hp ho))

/-- Uniform three-halves upper tail for the supremum on one log-time cell
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_log_time_cell_sup_tail :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ (u r : ℝ), 0 ≤ r →
        let N : ℝ := n.val
        let δ := N ^ (-(1 : ℝ) / 3)
        let F := fun s (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
          (Real.exp (-(u + δ * s) / 2) * shortExitBulkValue n 0
            (Real.toNNReal (Real.exp (u + δ * s))) zero_le g - 2 * Real.sqrt N)
        (rectangleBrownianInputLaw n P).real {g | ∃ s ∈ Set.Icc (0 : ℝ) 1,
          r < F s g} ≤ A * Real.exp (-c * r ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, A, b, hK, hc, hA, hb, hcell⟩ := brownian_log_time_cell_upper_tail
  let C : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))
  have hC : 0 < C := by
    dsimp [C]
    have hq : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    positivity
  let d : ℝ := min (c * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2))
    (b * (1 / (2 * C)) ^ ((3 : ℝ) / 2))
  have hd : 0 < d := by
    dsimp [d]
    exact lt_min (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos hb (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨K + A, d, add_pos hK hA, hd, ?_⟩
  intro n P _ hB hind u r hr
  dsimp only
  have hhalf : C * (r / (2 * C)) = (1 / 2) * r := by
    field_simp
  have hfull : 2 * C * (r / (2 * C)) = r := by
    field_simp
  have hpoint : K * Real.exp (-c * (C * (r / (2 * C))) ^ ((3 : ℝ) / 2)) ≤
      K * Real.exp (-d * r ^ ((3 : ℝ) / 2)) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Real.exp_le_exp.mpr
    rw [hhalf, Real.mul_rpow (by norm_num) hr]
    have hh : d ≤ c * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) := min_le_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.rpow_nonneg hr ((3 : ℝ) / 2))]
  have hosc : A * Real.exp (-b * (r / (2 * C)) ^ ((3 : ℝ) / 2)) ≤
      A * Real.exp (-d * r ^ ((3 : ℝ) / 2)) := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.exp_le_exp.mpr
    rw [show r / (2 * C) = (1 / (2 * C)) * r by ring,
      Real.mul_rpow (by positivity) hr]
    have hh : d ≤ b * (1 / (2 * C)) ^ ((3 : ℝ) / 2) := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Real.rpow_nonneg hr ((3 : ℝ) / 2))]
  have hh := hcell n P hB hind u (r / (2 * C)) (div_nonneg hr (by positivity))
  dsimp only at hh
  rw [hfull] at hh
  exact hh.trans ((add_le_add hpoint hosc).trans_eq (by ring))

/-- The Brownian bulk satisfies the global log-time upper barrier with a
three-halves tail (DOV `P:cross-prob`, Brownian tail route Step 6). -/
theorem brownian_global_log_time_barrier :
    ∃ A c B : ℝ, 0 < A ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ m : ℝ, 0 ≤ m →
        let N : ℝ := n.val
        let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ u : ℝ,
          m + B * (Real.log (1 + N ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) <
            N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
              shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt N)}
        MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤
          A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨A, c, hA, hc, hcell⟩ := brownian_log_time_cell_sup_tail
  let B : ℝ := 1 + 4 / c
  let Q : ℝ := ∑' k : ℕ, 1 / (1 + (k : ℝ)) ^ 2
  have hB : 1 ≤ B := by dsimp [B]; have := div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc.le; linarith
  have hlarge : 4 ≤ c * B ^ ((3 : ℝ) / 2) := by
    have hp : B ≤ B ^ ((3 : ℝ) / 2) := Real.self_le_rpow_of_one_le hB (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hp hc.le
    have hid : c * B = c + 4 := by dsimp [B]; field_simp
    linarith
  have hQ : 0 ≤ Q := tsum_nonneg fun k => by positivity
  refine ⟨2 * A * (Q + 1), c / 2, B, by positivity, by positivity, by positivity, ?_⟩
  intro n P _ hBrown hind m hm
  dsimp only
  constructor
  · exact measurableSet_brownian_global_log_time_barrier n m B
  · -- Cover both directions by cells and apply the uniform cell tail.
    let N : ℝ := n.val
    let δ : ℝ := N ^ (-(1 : ℝ) / 3)
    let ν := rectangleBrownianInputLaw n P
    let : MeasureTheory.IsProbabilityMeasure ν :=
      isProbabilityMeasure_rectangleBrownianInputLaw n P hBrown hind
    let X := fun u (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) => N ^ ((1 : ℝ) / 6) *
      (Real.exp (-u / 2) * shortExitBulkValue n 0
        (Real.toNNReal (Real.exp u)) zero_le g - 2 * Real.sqrt N)
    let r : ℕ → ℝ := fun k => m + B * (Real.log (1 + (k : ℝ))) ^ ((2 : ℝ) / 3)
    let ep : ℕ → Set (Fin (n.val + 1) → C(ℝ≥0, ℝ)) := fun k =>
      {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, r k < X (δ * (k : ℝ) + δ * s) g}
    let en : ℕ → Set (Fin (n.val + 1) → C(ℝ≥0, ℝ)) := fun k =>
      {g | ∃ s ∈ Set.Icc (0 : ℝ) 1, r k < X (-(δ * ((k : ℝ) + 1)) + δ * s) g}
    have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
    have hδ : 0 < δ := Real.rpow_pos_of_pos hN _
    have hscale : N ^ ((1 : ℝ) / 3) * δ = 1 := by
      dsimp [δ]
      rw [← Real.rpow_add hN]
      norm_num
    have hrad (u : ℝ) : |u| / δ = N ^ ((1 : ℝ) / 3) * |u| := by
      apply (div_eq_iff hδ.ne').2
      calc
        _ = (N ^ ((1 : ℝ) / 3) * δ) * |u| := by rw [hscale, one_mul]
        _ = _ := by ring
    have hr (k : ℕ) : 0 ≤ r k := by
      dsimp [r]
      have hlog : 0 ≤ Real.log (1 + (k : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg k))
      exact add_nonneg hm (mul_nonneg (by linarith) (Real.rpow_nonneg hlog _))
    have hsub : {g | ∃ u : ℝ,
        m + B * (Real.log (1 + N ^ ((1 : ℝ) / 3) * |u|)) ^ ((2 : ℝ) / 3) < X u g} ⊆
        ⋃ k, (ep k ∪ en k) := by
      intro g ⟨u, hu⟩
      obtain ⟨k, s, hs, hsign, hk⟩ := real_mem_signed_cell δ u hδ
      rw [hrad] at hk
      have hlog : Real.log (1 + (k : ℝ)) ≤
          Real.log (1 + N ^ ((1 : ℝ) / 3) * |u|) := by
        apply Real.log_le_log (by positivity)
        linarith
      have hlog0 : 0 ≤ Real.log (1 + (k : ℝ)) :=
        Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
      have hpow := Real.rpow_le_rpow hlog0 hlog (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hbound : r k < X u g := by
        dsimp [r]
        nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ B by linarith)]
      apply Set.mem_iUnion.mpr
      refine ⟨k, ?_⟩
      rcases hsign with hpos | hneg
      · left
        refine ⟨s, hs, ?_⟩
        have heq : δ * (k : ℝ) + δ * s = u := by rw [hpos]; ring
        rwa [heq]
      · right
        refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        have heq : -(δ * ((k : ℝ) + 1)) + δ * (1 - s) = u := by rw [hneg]; ring
        rwa [heq]
    let w : ℕ → ℝ := fun k => 1 / (1 + (k : ℝ)) ^ 2
    let D : ℝ := 2 * A * Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2))
    have hw : Summable w := summable_log_time_cell_weights
    have hmajor (k : ℕ) : ν.real (ep k ∪ en k) ≤ D * w k := by
      have hplus : ν.real (ep k) ≤ A * Real.exp (-c * (r k) ^ ((3 : ℝ) / 2)) := by
        exact hcell n P hBrown hind (δ * k) (r k) (hr k)
      have hminus : ν.real (en k) ≤ A * Real.exp (-c * (r k) ^ ((3 : ℝ) / 2)) := by
        exact hcell n P hBrown hind (-(δ * ((k : ℝ) + 1))) (r k) (hr k)
      have hexp := log_allowance_exp_bound c B m k hc.le (by linarith : 0 ≤ B) hm hlarge
      have hmul := mul_le_mul_of_nonneg_left hexp hA.le
      calc
        _ ≤ ν.real (ep k) + ν.real (en k) := MeasureTheory.measureReal_union_le _ _
        _ ≤ A * Real.exp (-c * (r k) ^ ((3 : ℝ) / 2)) +
            A * Real.exp (-c * (r k) ^ ((3 : ℝ) / 2)) := add_le_add hplus hminus
        _ ≤ A * (Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2)) / (1 + (k : ℝ)) ^ 2) +
            A * (Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2)) / (1 + (k : ℝ)) ^ 2) := by
          exact add_le_add hmul hmul
        _ = D * w k := by dsimp [D, w]; ring
    -- Probability assembly: sum the two cell directions with the common law.
    have hsum : ν.real (⋃ k, ep k ∪ en k) ≤ ∑' k, D * w k :=
      PathLaws.measureReal_iUnion_le_tsum_majorant ν _ _
        (fun k => mul_nonneg (by dsimp [D]; positivity) (by dsimp [w]; positivity))
        (hw.mul_left D) hmajor
    have hbound : ν.real (⋃ k, ep k ∪ en k) ≤
        2 * A * (Q + 1) * Real.exp (-(c / 2) * m ^ ((3 : ℝ) / 2)) := by
      rw [tsum_mul_left] at hsum
      dsimp [Q] at hQ ⊢
      dsimp [D] at hsum
      nlinarith [Real.exp_pos (-(c / 2) * m ^ ((3 : ℝ) / 2))]
    exact (MeasureTheory.measureReal_mono hsub).trans hbound

end PathLaws.DL
end
