/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryRankRigidity

/-! # DV airy increment chord tail -/

@[expose] public section
open Filter MeasureTheory Set
open ProbabilityTheory
open scoped Topology
namespace PathLaws.DL

/-- The deterministic chord inclusion in Dauvergne–Virág Lemma 6.1,
    equation (54), before applying the rank tails. -/
theorem dv_airy_chord_event_inclusion (b s L0 Lr a : ℝ)
    (hb : 0 < b) (hs : 0 < s)
    (hchord : b / 2 ≤ (s / (b / (8 * s))) * (L0 - Lr)) :
    Lr + (b / (8 * s)) ^ 2 ≤ -a - b ^ 2 / (64 * s ^ 2) ∨
      -a + b ^ 2 / (32 * s ^ 2) ≤ L0 := by
  -- Multiply the chord inequality by the positive clock separation.
  have hr : 0 < b / (8 * s) := by positivity
  have hmul : b / 2 * (b / (8 * s)) ≤ s * (L0 - Lr) := by
    rw [div_mul_eq_mul_div] at hchord
    exact (le_div_iff₀ hr).mp hchord
  -- Subtract the parabolic correction to obtain the gap between clock values.
  have hdiff : 3 * b ^ 2 / (64 * s ^ 2) ≤ L0 - (Lr + (b / (8 * s)) ^ 2) := by
    have hsne : s ≠ 0 := ne_of_gt hs
    field_simp at hmul ⊢
    nlinarith [sq_nonneg (b - 8 * s * (L0 - Lr))]
  -- If both tails fail, the clock gap is strictly smaller.
  by_contra h
  push Not at h
  have heq : 3 * b ^ 2 / (64 * s ^ 2) =
      b ^ 2 / (64 * s ^ 2) + b ^ 2 / (32 * s ^ 2) := by ring
  linarith

/-- The chord event in Dauvergne–Virág Lemma 6.1, equation (54), has a
uniform Gaussian tail under the two actual rectangular clock readouts. The
constant and eligibility arithmetic uses the full absolute rank tail
`detrended_clock_rank_tail`. -/
theorem dv_airy_increment_chord_tail :
    ∃ β C d : ℝ, 0 < β ∧ 0 < C ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
        (Z0 Zr : Ω → (ℕ → ℝ)), Measurable Z0 → Measurable Zr →
      ∀ (s v : ℝ) (i : ℕ+),
        0 < s → s < 1 → 0 < v → 64 * β * (i.val : ℝ) < v ^ 2 →
        (∀ (q N : ℕ) (rank : Fin 1 → Fin q → ℕ) (hN : ∀ j l, rank j l < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 => (0 : ℝ)) rank hN) atTop
            (𝓝 ((P.map Z0).map (fun z (j : Fin (1 * q)) =>
              z (rank (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) - (0 : ℝ) ^ 2)))) →
        (∀ (q N : ℕ) (rank : Fin 1 → Fin q → ℕ) (hN : ∀ j l, rank j l < N + 1),
          Tendsto (orderedRectangleLaw (fun _ : Fin 1 =>
            (v * Real.sqrt s + s ^ 2) / (8 * s)) rank hN) atTop
            (𝓝 ((P.map Zr).map (fun z (j : Fin (1 * q)) =>
              z (rank (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) -
                ((v * Real.sqrt s + s ^ 2) / (8 * s)) ^ 2)))) →
        (P : Measure Ω).real {ω |
          (v * Real.sqrt s + s ^ 2) / 2 ≤
            (s / ((v * Real.sqrt s + s ^ 2) / (8 * s))) *
              (Z0 ω (i.val - 1) - (Zr ω (i.val - 1) -
                ((v * Real.sqrt s + s ^ 2) / (8 * s)) ^ 2))} ≤
          C * Real.exp (-d * v ^ 2) := by
  obtain ⟨β, A, hβ, hA, htail⟩ := detrended_clock_rank_tail
  refine ⟨β, 2 * A, 1 / 320, hβ, by positivity, by norm_num, ?_⟩
  intro Ω _ P Z0 Zr hZ0 hZr s v i hs hs1 hv hlarge hP0 hPr
  let k : ℝ := i.val
  let b := v * Real.sqrt s + s ^ 2
  let r := b / (8 * s)
  let a := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3) * k ^ ((2 : ℝ) / 3)
  let m := (v ^ 2 / 64) * k ^ ((1 : ℝ) / 3)
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt i.pos))
  have hb : 0 < b := by dsimp [b]; positivity
  -- The rank factor is at least one, and log (k + 1) is at most k.
  have hroot : 1 ≤ k ^ ((1 : ℝ) / 3) := by
    exact Real.one_le_rpow hk (by norm_num)
  have hlog : Real.log (k + 1) ≤ k := by
    have h := Real.log_le_sub_one_of_pos (show 0 < k + 1 by positivity)
    linarith
  have hm : β * Real.log (k + 1) < m := by
    dsimp [m]
    have hv2 : 0 ≤ v ^ 2 / 64 := by positivity
    have hp := mul_le_mul_of_nonneg_left hroot hv2
    nlinarith [mul_le_mul_of_nonneg_left hlog hβ.le]
  -- The reciprocal rank power makes the absolute excursion threshold v²/64.
  have hcancel : m * k ^ (-(1 : ℝ) / 3) = v ^ 2 / 64 := by
    dsimp [m]
    rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < k)]
    norm_num
  -- Compare the chord thresholds with the common absolute excursion.
  have hsqrt : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
  have hb2 : v ^ 2 * s ≤ b ^ 2 := by
    dsimp [b]
    nlinarith [sq_nonneg (v * Real.sqrt s), sq_nonneg (s ^ 2),
      mul_nonneg (mul_nonneg hv.le (Real.sqrt_nonneg s)) (sq_nonneg s)]
  have hscale : v ^ 2 / 64 ≤ b ^ 2 / (64 * s ^ 2) := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    apply (le_div_iff₀ (by positivity : 0 < 64 * s ^ 2)).2
    nlinarith [mul_nonneg (sq_nonneg v) (mul_nonneg hs.le (sub_nonneg.mpr hs1.le))]
  let E : Set (ℕ → ℝ) := {z | v ^ 2 / 64 ≤ |z (i.val - 1) + a|}
  have hE : MeasurableSet E := by
    dsimp [E]
    exact measurableSet_le measurable_const ((measurable_pi_apply _).add measurable_const).abs
  -- Apply the accepted rank tail at both mapped physical clocks.
  have h0 := htail 0 i m (P.map Z0) hP0 hm
  have hr := htail r i m (P.map Zr) hPr hm
  rw [hcancel] at h0 hr
  change ((P.map Z0 : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).real E ≤ A * Real.exp (-m / 5)
    at h0
  change ((P.map Zr : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).real E ≤ A * Real.exp (-m / 5)
    at hr
  -- Pull the measurable excursions back to the same underlying measure.
  have hmap0 : (P : Measure Ω).real (Z0 ⁻¹' E) ≤ A * Real.exp (-m / 5) := by
    rw [measureReal_def, ← Measure.map_apply hZ0 hE, ← ProbabilityMeasure.toMeasure_map]
    exact h0
  have hmapr : (P : Measure Ω).real (Zr ⁻¹' E) ≤ A * Real.exp (-m / 5) := by
    rw [measureReal_def, ← Measure.map_apply hZr hE, ← ProbabilityMeasure.toMeasure_map]
    exact hr
  -- The common parameter yields a uniform Gaussian exponent.
  have hexp : Real.exp (-m / 5) ≤ Real.exp (-(1 / 320 : ℝ) * v ^ 2) := by
    apply Real.exp_le_exp.mpr
    dsimp [m]
    nlinarith [mul_le_mul_of_nonneg_left hroot (show 0 ≤ v ^ 2 / 64 by positivity)]
  -- The deterministic inclusion and the union bound require no independence.
  calc
    _ ≤ (P : Measure Ω).real (Z0 ⁻¹' E ∪ Zr ⁻¹' E) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      have hc := dv_airy_chord_event_inclusion b s (Z0 ω (i.val - 1))
        (Zr ω (i.val - 1) - r ^ 2) a hb hs hω
      simp only [Set.mem_union, Set.mem_preimage, E, Set.mem_ofPred_eq]
      rcases hc with hc | hc
      · right
        apply le_trans hscale
        apply le_trans _ (neg_le_abs _)
        dsimp [r] at hc
        linarith
      · left
        apply le_trans hscale
        apply le_trans _ (le_abs_self _)
        have heq : b ^ 2 / (32 * s ^ 2) = 2 * (b ^ 2 / (64 * s ^ 2)) := by ring
        nlinarith [show 0 ≤ b ^ 2 / (64 * s ^ 2) by positivity]
    _ ≤ (P : Measure Ω).real (Z0 ⁻¹' E) + (P : Measure Ω).real (Zr ⁻¹' E) :=
      measureReal_union_le _ _
    _ ≤ (2 * A) * Real.exp (-(1 / 320 : ℝ) * v ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hexp hA.le]

end PathLaws.DL
