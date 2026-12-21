/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianGlobalLogTimeBarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Real-time Brownian barrier, Brownian tail route Step 6. -/

@[expose] public section

open scoped NNReal

namespace PathLaws.DL

-- Zero endpoint and continuous extension.
/-- The bulk value on the zero-length interval is zero (Brownian tail route
Step 6, `P:cross-prob`). -/
theorem shortExitBulkValue_zero_duration (n : ℕ+)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    shortExitBulkValue n 0 0 zero_le g = 0 := by
  let f := shortExitBulkProfiles n g
  obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary f (shortExitInterval 0 0 zero_le)
  change lastPassage f (shortExitInterval 0 0 zero_le) = 0
  rw [← hγ]
  have he (j : Fin (n.val - 1 + 2)) :
      Simplex.withEndpoints (n.val - 1) 0 0 γ.val j = 0 := by
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
      exact le_antisymm (γ.property.1.2 i) (γ.property.1.1 i)
  simp only [pathLength, shortExitInterval, NNReal.coe_zero, he, sub_self, Finset.sum_const_zero]

-- Positive-time normalization and event equality.
/-- The real-time crossing inequality at exponential time is exactly its
log-time normalization (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_time_barrier_normalization (n : ℕ+) (u a w : ℝ) :
    2 * Real.sqrt ((n.val : ℝ) * Real.exp u) +
        Real.sqrt (Real.exp u) * (n.val : ℝ) ^ (-(1 : ℝ) / 6) * a < w ↔
      a < (n.val : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.exp (-u / 2) * w - 2 * Real.sqrt (n.val : ℝ)) := by
  let N : ℝ := n.val
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hs : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have he : Real.exp (-u / 2) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add]; simp only [show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
  have hn : N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  let d := Real.sqrt (Real.exp u) * N ^ (-(1 : ℝ) / 6)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : d * N ^ ((1 : ℝ) / 6) = Real.exp (u / 2) := by
    dsimp [d]
    rw [hs]
    calc
      _ = Real.exp (u / 2) * (N ^ ((1 : ℝ) / 6) * N ^ (-(1 : ℝ) / 6)) := by ring
      _ = _ := by rw [hn, mul_one]
  have hid : d * (N ^ ((1 : ℝ) / 6) *
      (Real.exp (-u / 2) * w - 2 * Real.sqrt N)) =
      w - 2 * Real.sqrt (N * Real.exp u) := by
    rw [Real.sqrt_mul hN.le, hs]
    calc
      _ = (d * N ^ ((1 : ℝ) / 6) * Real.exp (-u / 2)) * w -
          2 * Real.sqrt N * (d * N ^ ((1 : ℝ) / 6)) := by ring
      _ = _ := by
        rw [hc, show Real.exp (u / 2) * Real.exp (-u / 2) = 1 by rw [mul_comm, he]]
        ring
  change 2 * Real.sqrt (N * Real.exp u) + d * a < w ↔
    a < N ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) * w - 2 * Real.sqrt N)
  constructor
  · intro h
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hd.le
    rw [hid] at hh
    linarith only [h, hh]
  · intro h
    have h' := mul_lt_mul_of_pos_left h hd
    rw [hid] at h'
    linarith only [h']

/-- The strict real-time crossing event, including zero, is the global
log-time crossing event (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_time_barrier_event_eq (n : ℕ+) (m B : ℝ) :
    {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
      2 * Real.sqrt ((n.val : ℝ) * (t : ℝ)) +
        Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
          (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
            |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) <
        shortExitBulkValue n 0 t zero_le g} =
    {g | ∃ u : ℝ,
      m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) * |u|)) ^
        ((2 : ℝ) / 3) <
      (n.val : ℝ) ^ ((1 : ℝ) / 6) * (Real.exp (-u / 2) *
        shortExitBulkValue n 0 (Real.toNNReal (Real.exp u)) zero_le g -
          2 * Real.sqrt (n.val : ℝ))} := by
  ext g
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h
      subst t
      simp only [NNReal.coe_zero, mul_zero, Real.sqrt_zero, zero_mul,
        zero_add, shortExitBulkValue_zero_duration, lt_self_iff_false] at ht
    have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht0)
    refine ⟨Real.log (t : ℝ), ?_⟩
    have h := (brownian_time_barrier_normalization n (Real.log (t : ℝ))
      (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
        |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3))
      (shortExitBulkValue n 0 t zero_le g)).mp
    rw [Real.exp_log htpos] at h
    have htime : Real.toNNReal (Real.exp (Real.log (t : ℝ))) = t := by
      rw [Real.exp_log htpos, Real.toNNReal_coe]
    rw [htime]
    exact h ht
  · rintro ⟨u, hu⟩
    refine ⟨Real.toNNReal (Real.exp u), ?_⟩
    have ht : ((Real.toNNReal (Real.exp u) : ℝ≥0) : ℝ) = Real.exp u :=
      Real.coe_toNNReal _ (Real.exp_pos u).le
    rw [ht, Real.log_exp]
    exact (brownian_time_barrier_normalization n u _ _).mpr hu

-- Measurable event and simultaneous probability bound.
/-- The real-time strict crossing event is measurable and has a uniform
three-halves tail (Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_time_barrier :
    ∃ A c B : ℝ, 0 < A ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ m : ℝ, 0 ≤ m →
        let N : ℝ := n.val
        let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
          2 * Real.sqrt (N * (t : ℝ)) + Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6) *
            (m + B * (Real.log (1 + N ^ ((1 : ℝ) / 3) *
              |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) <
            shortExitBulkValue n 0 t zero_le g}
        MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤
          A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨A, c, B, hA, hc, hB, hglobal⟩ := brownian_global_log_time_barrier
  refine ⟨A, c, B, hA, hc, hB, ?_⟩
  intro n P _ hBrown hind m hm
  dsimp only
  rw [brownian_time_barrier_event_eq]
  exact hglobal n P hBrown hind m hm

/-- With the same tail constants the bulk obeys the barrier simultaneously
at every nonnegative time, including zero (Brownian tail route Step 6,
`P:cross-prob`). -/
theorem brownian_time_barrier_simultaneous :
    ∃ A c B : ℝ, 0 < A ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ+) (P : MeasureTheory.Measure (StationaryOCY.LastPassageModel n.val))
        [MeasureTheory.IsProbabilityMeasure P],
        (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
        ProbabilityTheory.iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val
          i) P →
        ∀ m : ℝ, 0 ≤ m →
        let N : ℝ := n.val
        let G := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∀ t : ℝ≥0,
          shortExitBulkValue n 0 t zero_le g ≤
          2 * Real.sqrt (N * (t : ℝ)) + Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6) *
            (m + B * (Real.log (1 + N ^ ((1 : ℝ) / 3) *
              |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3))}
        MeasurableSet G ∧ 1 - A * Real.exp (-c * m ^ ((3 : ℝ) / 2)) ≤
          (rectangleBrownianInputLaw n P).real G := by
  obtain ⟨A, c, B, hA, hc, hB, hbarrier⟩ := brownian_time_barrier
  refine ⟨A, c, B, hA, hc, hB, ?_⟩
  intro n P _ hBrown hind m hm
  dsimp only
  let E := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0,
    2 * Real.sqrt ((n.val : ℝ) * (t : ℝ)) +
      Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
          |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3)) <
      shortExitBulkValue n 0 t zero_le g}
  have h := hbarrier n P hBrown hind m hm
  change MeasurableSet E ∧ (rectangleBrownianInputLaw n P).real E ≤ _ at h
  have hG : {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | ∀ t : ℝ≥0,
      shortExitBulkValue n 0 t zero_le g ≤
        2 * Real.sqrt ((n.val : ℝ) * (t : ℝ)) +
        Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
          (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
            |Real.log (t : ℝ)|)) ^ ((2 : ℝ) / 3))} = Eᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_lt, E]
  rw [hG]
  refine ⟨h.1.compl, ?_⟩
  let : MeasureTheory.IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
    isProbabilityMeasure_rectangleBrownianInputLaw n P hBrown hind
  have hadd := MeasureTheory.measureReal_add_measureReal_compl (μ := rectangleBrownianInputLaw n P)
    h.1
  rw [MeasureTheory.probReal_univ] at hadd
  linarith only [h.2, hadd]

/-- The deterministic real-time barrier extends continuously to zero from
positive times (Brownian tail route Step 6, `P:cross-prob`). -/
theorem tendsto_brownian_time_barrier_zero (n : ℕ+) (m B : ℝ)
    (hm : 0 ≤ m) (hB : 0 ≤ B) :
    Filter.Tendsto (fun t : ℝ =>
      2 * Real.sqrt ((n.val : ℝ) * t) + Real.sqrt t * (n.val : ℝ) ^ (-(1 : ℝ) / 6) *
        (m + B * (Real.log (1 + (n.val : ℝ) ^ ((1 : ℝ) / 3) *
          |Real.log t|)) ^ ((2 : ℝ) / 3)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let N : ℝ := n.val
  let k : ℝ := N ^ ((1 : ℝ) / 3)
  let d : ℝ := N ^ (-(1 : ℝ) / 6)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hk : 0 ≤ k := Real.rpow_nonneg hN _
  have hd : 0 ≤ d := Real.rpow_nonneg hN _
  have hs : Filter.Tendsto (fun t : ℝ => Real.sqrt t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog : Filter.Tendsto (fun t : ℝ => Real.sqrt t * |Real.log t|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).norm
    have he : (fun t : ℝ => ‖Real.log t * t ^ ((1 : ℝ) / 2)‖) =
        (fun t : ℝ => Real.sqrt t * |Real.log t|) := by
      funext t
      rw [← Real.sqrt_eq_rpow, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t), mul_comm]
    rw [he] at h
    simpa only [norm_zero] using h
  have hmajor : Filter.Tendsto (fun t : ℝ =>
      (d * (m + B)) * Real.sqrt t + (d * B * k) * (Real.sqrt t * |Real.log t|))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hs.const_mul (d * (m + B))).add (hlog.const_mul (d * B *
      k))
  have hpert : Filter.Tendsto (fun t : ℝ => Real.sqrt t * d *
      (m + B * (Real.log (1 + k * |Real.log t|)) ^ ((2 : ℝ) / 3)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply squeeze_zero (fun t => ?_) (fun t => ?_) hmajor
    · have hl : 0 ≤ Real.log (1 + k * |Real.log t|) :=
        Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hk (abs_nonneg _)))
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg t) hd)
        (add_nonneg hm (mul_nonneg hB (Real.rpow_nonneg hl _)))
    · have hx : 0 ≤ k * |Real.log t| := mul_nonneg hk (abs_nonneg _)
      have hl : 0 ≤ Real.log (1 + k * |Real.log t|) := Real.log_nonneg (by linarith)
      have hlb : Real.log (1 + k * |Real.log t|) ≤ k * |Real.log t| := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + k * |Real.log t| by linarith)
        linarith
      have hp : (Real.log (1 + k * |Real.log t|)) ^ ((2 : ℝ) / 3) ≤
          1 + Real.log (1 + k * |Real.log t|) := by
        by_cases h : Real.log (1 + k * |Real.log t|) ≤ 1
        · have := Real.rpow_le_one hl h (by norm_num : (0 : ℝ) ≤ 2 / 3)
          linarith
        · have := Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num : (2 : ℝ) / 3 ≤ 1)
          linarith
      have hb : m + B * (Real.log (1 + k * |Real.log t|)) ^ ((2 : ℝ) / 3) ≤
          m + B * (1 + k * |Real.log t|) := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left (hp.trans (by linarith)) hB
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.sqrt_nonneg t) hd)
      nlinarith only [hh]
  have hshape : Filter.Tendsto (fun t : ℝ => 2 * Real.sqrt (N * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Real.sqrt_mul hN, mul_assoc, mul_zero] using hs.const_mul (2 * Real.sqrt N)
  simpa only [N, k, d, add_zero] using hshape.add hpert

/-- Log-time normalization uses the reciprocal square root at positive time
(Brownian tail route Step 6, `P:cross-prob`). -/
theorem brownian_exp_neg_half_log (t : ℝ) (ht : 0 < t) :
    Real.exp (-Real.log t / 2) = 1 / Real.sqrt t := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, one_div, ← Real.exp_neg]
  congr 1
  ring

end PathLaws.DL
end
