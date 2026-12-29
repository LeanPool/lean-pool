/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTimeBarrier
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBarrierOptimization

/-! Measurability and tails for normalized short-slice last passage. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

-- Simultaneous event measurability, including the zero endpoint.
/-- The normalized short-slice strict crossing event is measurable, including
zero time (`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian tail route Step 6). -/
theorem measurableSet_brownian_short_slice (n : ℕ+) (C m : ℝ)
    (hC : 0 ≤ C) (hm : 0 ≤ m) :
    MeasurableSet {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      C + m + m ^ (2 : ℕ) / ((n.val : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) <
        (n.val : ℝ) ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))} := by
  let K : ℝ := C + m + m ^ (2 : ℕ) / ((n.val : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have heq : {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      K < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))} =
      {g | ∃ u : ℝ, K < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le g -
          Real.sqrt (n.val : ℝ) * (1 + Real.exp u))} := by
    ext g
    constructor
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro h
        subst t
        simp only [NNReal.coe_zero, add_zero, mul_one, shortExitBulkValue_zero_duration] at ht
        have hh : (n.val : ℝ) ^ ((1 : ℝ) / 6) * (0 - Real.sqrt (n.val : ℝ)) ≤ 0 := by
          exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) (sub_nonpos.mpr
            (Real.sqrt_nonneg _))
        linarith
      have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht0)
      refine ⟨Real.log (t : ℝ), ?_⟩
      rw [Real.exp_log htpos, Real.toNNReal_coe]
      exact ht
    · rintro ⟨u, hu⟩
      refine ⟨Real.toNNReal (Real.exp u), ?_⟩
      simpa only [Real.coe_toNNReal _ (Real.exp_pos u).le] using hu
  change MeasurableSet {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      K < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))}
  rw [heq]
  apply continuous_strict_crossing_measurable
  · exact continuous_const
  · intro g
    exact continuous_const.mul ((continuous_shortExitBulkValue_log n g).sub
      (continuous_const.mul (continuous_const.add Real.continuous_exp)))
  · intro u
    exact ((measurable_shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le).sub_const
      _).const_mul _


-- Normalized shape and logarithm.
private theorem short_slice_barrier_bound (n : ℕ+) (B C m : ℝ)
    (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hopt : ∀ M q m : ℝ, 1 ≤ M → 0 ≤ q → 0 ≤ m →
      - M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) +
        q * (0 + m + B * (Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) *
          |Real.log q|)) ^ ((2 : ℝ) / 3)) ≤ C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ))
    (t : ℝ≥0) :
    (n.val : ℝ) ^ ((1 : ℝ) / 6) *
      (2 * Real.sqrt ((n.val : ℝ) * (t : ℝ)) + Real.sqrt (t : ℝ) *
        (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
          |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) -
        Real.sqrt (n.val : ℝ) * (1 + (t : ℝ))) ≤
      C + m + m ^ (2 : ℕ) / ((n.val : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
  let N : ℝ := n.val
  let M : ℝ := N ^ ((1 : ℝ) / 3)
  let q : ℝ := Real.sqrt (t : ℝ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast n.pos
  have hNp : 0 < N := by linarith
  have hM : 1 ≤ M := by dsimp [M]; exact Real.one_le_rpow hN (by norm_num)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ (2 : ℕ) = (t : ℝ) := Real.sq_sqrt t.val_nonneg
  have hpow : N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hNp]; norm_num
  have hshape : N ^ ((1 : ℝ) / 6) * Real.sqrt N = M ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNp]
    dsimp [M]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    norm_num
  have hroot : M ≤ (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (show 0 ≤ M ^ (3 : ℕ) by positivity)
      (show M ^ (3 : ℕ) ≤ M ^ (3 : ℕ) + 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have he : (M ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ M)]
      norm_num
    rwa [he] at h
  have hlog : |Real.log (t : ℝ)| = 2 * |Real.log q| := by
    rw [← hq2, Real.log_pow, abs_mul]
    norm_num
  have hl : Real.log (1 + M * |Real.log (t : ℝ)|) ≤
      Real.log (1 + 2 * (M ^ (3 : ℕ) + 1) ^ ((1 : ℝ) / 3) * |Real.log q|) := by
    apply Real.log_le_log (by positivity)
    rw [hlog]
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (abs_nonneg (Real.log q))]
  have hl0 : 0 ≤ Real.log (1 + M * |Real.log (t : ℝ)|) := by
    apply Real.log_nonneg
    have := mul_nonneg (show 0 ≤ M by linarith) (abs_nonneg (Real.log (t : ℝ)))
    linarith
  have hp := Real.rpow_le_rpow hl0 hl (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hterm := mul_le_mul_of_nonneg_left hp (mul_nonneg hq hB)
  have ho := hopt M q m hM hq hm
  rw [Real.sqrt_mul hNp.le]
  change N ^ ((1 : ℝ) / 6) *
    (2 * (Real.sqrt N * q) + q * N ^ (-(1 : ℝ) / 6) *
      (m + B * (Real.log (1 + M * |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) -
        Real.sqrt N * (1 + (t : ℝ))) ≤ _
  have hid : N ^ ((1 : ℝ) / 6) *
      (2 * (Real.sqrt N * q) + q * N ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + M * |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) -
          Real.sqrt N * (1 + (t : ℝ))) =
      -M ^ (2 : ℕ) * (q - 1) ^ (2 : ℕ) +
        q * (m + B * (Real.log (1 + M * |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) := by
    calc
      _ = (N ^ ((1 : ℝ) / 6) * Real.sqrt N) * (2 * q - 1 - (t : ℝ)) +
          (N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) * q *
            (m + B * (Real.log (1 + M * |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) := by ring
      _ = _ := by rw [hshape, hpow, ← hq2]; ring
  rw [hid]
  change _ ≤ C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ)
  nlinarith only [hterm, ho]


-- Simultaneous event containment and tail assembly.
/-- The normalized short-slice bulk last-passage value has a simultaneous
three-halves upper tail (`P:cross-prob`, `L:tail-lpp`, `E:ln-1`, Brownian
tail route Step 6). -/
theorem brownian_short_slice_tail :
    ∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ m : ℝ, 0 ≤ m →
        let N : ℝ := n.val
        let M := N ^ ((1 : ℝ) / 3)
        let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
          C + m + m ^ (2 : ℕ) / M ^ (2 : ℕ) <
            N ^ ((1 : ℝ) / 6) *
              (shortExitBulkValue n 0 t zero_le g - Real.sqrt N * (1 + (t : ℝ)))}
        MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤
          A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨A, c, B, hA, hc, hB, hbarrier⟩ := brownian_time_barrier
  obtain ⟨C, hC, hopt⟩ := brownian_barrier_optimization B 0 hB.le (le_refl 0)
  refine ⟨A, c, C, hA, hc, hC, ?_⟩
  intro n P _ hBrown hind m hm
  dsimp only
  refine ⟨measurableSet_brownian_short_slice n C m hC hm, ?_⟩
  let : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hBrown hind
  have hsub : {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      C + m + m ^ (2 : ℕ) / ((n.val : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) <
        (n.val : ℝ) ^ ((1 : ℝ) / 6) *
          (shortExitBulkValue n 0 t zero_le g - Real.sqrt (n.val : ℝ) * (1 + (t : ℝ)))} ⊆
      {g | ∃ t : ℝ≥0,
        2 * Real.sqrt ((n.val : ℝ) * (t : ℝ)) + Real.sqrt (t : ℝ) *
          (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
          (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
            |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) < shortExitBulkValue n 0 t zero_le g} := by
    intro g hg
    obtain ⟨t, ht⟩ := hg
    refine ⟨t, ?_⟩
    by_contra hn
    have hb := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_right hb (Real.sqrt (n.val : ℝ) * (1 + (t : ℝ))))
      (Real.rpow_nonneg (by positivity : 0 ≤ (n.val : ℝ)) ((1 : ℝ) / 6))
    have hbound := short_slice_barrier_bound n B C m hB.le hm hopt t
    linarith only [ht, hmul, hbound]
  exact (MeasureTheory.measureReal_mono hsub).trans (hbarrier n P hBrown hind m hm).2

end PathLaws.DL
end
