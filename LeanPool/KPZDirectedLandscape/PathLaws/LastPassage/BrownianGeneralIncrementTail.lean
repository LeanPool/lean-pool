/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianUniformIncrementTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkTimeTransfer
import Mathlib.Tactic

/-! General-time Brownian increment tails, Brownian tail route Step 5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem scaling_arithmetic (A N t h : ℝ) (hN : 0 < N) (ht : 0 < t)
    (hh : 0 ≤ h) (hscale : h ≤ A * t * N ^ (-(1 : ℝ) / 3)) :
  -- Normalize the time and duration by Brownian scaling.
    let a := Real.sqrt (t / N)
    let H := h / a ^ 2
    0 < a ∧ a ^ 2 * N = t ∧ a ^ 2 * H = h ∧
    a * H = h * Real.sqrt (N / t) ∧ a * Real.sqrt H = Real.sqrt h ∧
    H ≤ A * N ^ ((2 : ℝ) / 3) := by
  dsimp only
  -- Normalize the time and duration by Brownian scaling.
  let a := Real.sqrt (t / N)
  let H := h / a ^ 2
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos ht hN)
  have ha2 : a ^ 2 = t / N := Real.sq_sqrt (div_nonneg ht.le hN.le)
  have hbase : a ^ 2 * N = t := by rw [ha2]; field_simp
  have hH : 0 ≤ H := div_nonneg hh (sq_nonneg a)
  have htime : a ^ 2 * H = h := by dsimp [H]; field_simp
  have hrecip : Real.sqrt (N / t) = 1 / a := by
    rw [Real.sqrt_div hN.le]
    dsimp [a]
    rw [Real.sqrt_div ht.le]
    field_simp
  have hcenter : a * H = h * Real.sqrt (N / t) := by
    rw [hrecip]
    dsimp [H]
    field_simp
  have hsqrt : a * Real.sqrt H = Real.sqrt h := by
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a), htime]
  -- The power identity transports the admissible duration range.
  have hp : N * N ^ (-(1 : ℝ) / 3) = N ^ ((2 : ℝ) / 3) := by
    calc
      _ = N ^ (1 : ℝ) * N ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = N ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := (Real.rpow_add hN _ _).symm
      _ = _ := by norm_num
  have hrange : H ≤ A * N ^ ((2 : ℝ) / 3) := by
    dsimp [H]
    rw [ha2]
    apply (div_le_iff₀ (div_pos ht hN)).2
    rw [← hp]
    have := hscale
    field_simp
    nlinarith
  exact ⟨ha, hbase, htime, hcenter, hsqrt, hrange⟩


/-- General-time weak increment tail, with the corrected order in DOV `P:dyson-tails`. -/
theorem brownian_bulk_increment_general_tail (A : ℝ) (hA : 0 < A) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (t h : ℝ≥0), 0 < t → 0 < h →
        (h : ℝ) ≤ A * (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 3) →
        ∀ (m : ℝ), 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
          |shortExitBulkValue n 0 (t + h) zero_le g -
            shortExitBulkValue n 0 t zero_le g -
            (h : ℝ) * Real.sqrt ((n.val : ℝ) / (t : ℝ))|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, hb⟩ := brownian_bulk_increment_uniform_tail A hA
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind t h ht hh hscale m hm
  let N : ℝ := n.val
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let a : ℝ := Real.sqrt ((t : ℝ) / N)
  let H : ℝ≥0 := h / (NNReal.mk a (Real.sqrt_nonneg _)) ^ 2
  have hs := scaling_arithmetic A N t h hN ht' h.val_nonneg hscale
  dsimp only at hs
  change 0 < a ∧ a ^ 2 * N = t ∧ a ^ 2 * ((h : ℝ) / a ^ 2) = h ∧
    a * ((h : ℝ) / a ^ 2) = (h : ℝ) * Real.sqrt (N / t) ∧
    a * Real.sqrt ((h : ℝ) / a ^ 2) = Real.sqrt h ∧
    (h : ℝ) / a ^ 2 ≤ A * N ^ ((2 : ℝ) / 3) at hs
  obtain ⟨ha, htbase, htime, hcenter, hsqrt, hrange⟩ := hs
  have hH : (H : ℝ) = (h : ℝ) / a ^ 2 := by simp [H]
  have hHpos : 0 < H := by
    apply NNReal.coe_pos.mp
    rw [hH]
    exact div_pos (by exact_mod_cast hh) (sq_pos_of_pos ha)
  have hbase : (NNReal.mk a ha.le)^2 * (n.val : ℝ≥0) = t := by
    apply NNReal.eq
    simpa [N] using htbase
  have hstep : (NNReal.mk a ha.le)^2 * H = h := by
    apply NNReal.eq
    simpa [hH] using htime
  have hsum : (NNReal.mk a ha.le)^2 * ((n.val : ℝ≥0) + H) = t + h := by
    rw [mul_add, hbase, hstep]
  -- Transport the joint two-time event and its corrected drift.
  have htransport := shortExit_bulk_increment_ge_dilate n a ha P hB hind
    (n.val : ℝ≥0) H (H : ℝ) (m * Real.sqrt (H : ℝ))
  rw [hsum, hbase, hH, hcenter] at htransport
  have hthreshold : a * (m * Real.sqrt ((h : ℝ) / a ^ 2)) = m * Real.sqrt (h : ℝ) := by
    rw [← hsqrt]
    ring
  rw [hthreshold] at htransport
  rw [← htransport]
  apply hb n P hB hind H hHpos
  · simpa [hH, N] using hrange
  · exact hm


/-- General-time strict increment tail, including zero duration, in DOV `P:dyson-tails`. -/
theorem brownian_bulk_increment_general_strict_tail (A : ℝ) (hA : 0 < A) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val))
        [IsProbabilityMeasure P],
        (∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P) →
        iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
        ∀ (t h : ℝ≥0), 0 < t →
        (h : ℝ) ≤ A * (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 3) →
        ∀ (m : ℝ), 0 ≤ m →
        (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) <
          |shortExitBulkValue n 0 (t + h) zero_le g -
            shortExitBulkValue n 0 t zero_le g -
            (h : ℝ) * Real.sqrt ((n.val : ℝ) / (t : ℝ))|} ≤
          K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨K, c, hK, hc, hb⟩ := brownian_bulk_increment_general_tail A hA
  refine ⟨K, c, hK, hc, ?_⟩
  intro n P _ hB hind t h ht hscale m hm
  -- The strict event is empty at zero; otherwise it is contained in the weak event.
  by_cases hh : h = 0
  · subst h
    simp only [NNReal.coe_zero, add_zero, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
      abs_zero, lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    positivity
  · have hp : 0 < h := pos_iff_ne_zero.mpr hh
    have : IsProbabilityMeasure (rectangleBrownianInputLaw n P) :=
      isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
    calc
      _ ≤ (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
          |shortExitBulkValue n 0 (t + h) zero_le g - shortExitBulkValue n 0 t zero_le g -
            (h : ℝ) * Real.sqrt ((n.val : ℝ) / (t : ℝ))|} := by
        apply measureReal_mono
        · intro g hg
          simp only [Set.mem_ofPred_eq] at hg ⊢
          exact le_of_lt hg
        · exact measure_ne_top _ _
      _ ≤ _ := hb n P hB hind t h ht hp hscale m hm

end PathLaws.DL
end
