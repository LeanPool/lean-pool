/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteUpperTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFullLowerTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkTimeTransfer

/-! One-point Brownian bulk tail (DOV `T:top-bd`, Brownian tail route Steps 2 and 4). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- At characteristic time the Brownian bulk has a two-sided three-halves tail
(DOV `T:top-bd`, Brownian tail route Steps 2 and 4). -/
theorem brownian_bulk_one_point_characteristic (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (m : ℝ) (hm : 0 ≤ m) :
    (rectangleBrownianInputLaw n P).real
      {g | m * (n.val : ℝ) ^ ((1 : ℝ) / 3) ≤
        |shortExitBulkValue n 0 (n.val : ℝ≥0) zero_le g - 2 * (n.val : ℝ)|} ≤
      9 * Real.exp (-(m ^ ((3 : ℝ) / 2) / (512 * (128 * 32 ^ 3)))) := by
  classical
  let N : ℝ := n.val
  let T : ℝ≥0 := n.val
  let ν := rectangleBrownianInputLaw n P
  let L := fun g => shortExitBulkValue n 0 T zero_le g
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hT : 0 < T := by dsimp [T]; exact_mod_cast n.pos
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hsqrt : Real.sqrt (N * (T : ℝ)) = N := by
    have he : (T : ℝ) = N := rfl
    rw [he, ← sq, Real.sqrt_sq hN.le]
  have hp : (N ^ ((1 : ℝ) / 4) * N ^ (-(3 : ℝ) / 4)) *
      (m * N ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = m ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow hm (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
    have he : ((1 : ℝ) / 3) * (3 / 2) = 1 / 2 := by norm_num
    rw [he]
    have he' : (1 : ℝ) / 4 + (-(3 : ℝ) / 4) = -(1 : ℝ) / 2 := by norm_num
    rw [← Real.rpow_add hN, he']
    calc
      _ = (N ^ (-(1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2) := by ring
      _ = _ := by rw [← Real.rpow_add hN]; norm_num
  have hu := brownian_bulk_upper_tail_three_halves n T hT
    (m * N ^ ((1 : ℝ) / 3)) (by positivity) P hB hind
  change ν.real {g | 2 * Real.sqrt (N * (T : ℝ)) + m * N ^ ((1 : ℝ) / 3) ≤ L g} ≤ _ at hu
  rw [hsqrt] at hu
  have hu' : ν.real {g | 2 * N + m * N ^ ((1 : ℝ) / 3) ≤ L g} ≤
      Real.exp (-((4 / 3 : ℝ) * m ^ ((3 : ℝ) / 2))) := by
    apply hu.trans
    apply Real.exp_le_exp.mpr
    have hrate : (4 / 3 : ℝ) * N ^ ((1 : ℝ) / 4) * (T : ℝ) ^ (-(3 : ℝ) / 4) *
        (m * N ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
        (4 / 3 : ℝ) * ((N ^ ((1 : ℝ) / 4) * N ^ (-(3 : ℝ) / 4)) *
          (m * N ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
      change (4 / 3 : ℝ) * N ^ ((1 : ℝ) / 4) * N ^ (-(3 : ℝ) / 4) * _ = _
      ring
    rw [hrate, hp]
  have hl := brownian_bulk_lower_tail n P hB hind m hm
  change ν.real {g | L g ≤ 2 * N - m * N ^ ((1 : ℝ) / 3)} ≤ _ at hl
  have hsplit : {g | m * N ^ ((1 : ℝ) / 3) ≤ |L g - 2 * N|} ⊆
      {g | 2 * N + m * N ^ ((1 : ℝ) / 3) ≤ L g} ∪
      {g | L g ≤ 2 * N - m * N ^ ((1 : ℝ) / 3)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    rcases (le_abs.mp hg) with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  have hexp : Real.exp (-((4 / 3 : ℝ) * m ^ ((3 : ℝ) / 2))) ≤
      Real.exp (-(m ^ ((3 : ℝ) / 2) / (512 * (128 * 32 ^ 3)))) := by
    apply Real.exp_le_exp.mpr
    have h := Real.rpow_nonneg hm ((3 : ℝ) / 2)
    linarith only [h]
  calc
    _ ≤ ν.real (_ ∪ _) := measureReal_mono hsplit
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by nlinarith only [hu', hl, hexp]

/-- The Brownian bulk has a uniform one-point three-halves tail at every positive
 time (DOV `T:top-bd`, Brownian tail route Steps 2 and 4). -/
theorem brownian_bulk_general_one_point_tail :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n : ℕ+) (t : ℝ≥0), 0 < t →
      ∀ (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P],
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) →
      iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P →
      ∀ m : ℝ, 0 ≤ m →
      (rectangleBrownianInputLaw n P).real
        {g | m * (Real.sqrt (t : ℝ) * (n.val : ℝ) ^ (-(1 : ℝ) / 6)) ≤
          |shortExitBulkValue n 0 t zero_le g -
            2 * Real.sqrt ((n.val : ℝ) * (t : ℝ))|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ) / 2)) := by
  classical
  refine ⟨9, 1 / (512 * (128 * 32 ^ 3)), by norm_num, by norm_num, ?_⟩
  intro n t ht P _ hB hind m hm
  let N : ℝ := n.val
  let T : ℝ≥0 := n.val
  let a := Real.sqrt ((t : ℝ) / N)
  let ν := rectangleBrownianInputLaw n P
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have ht' : 0 < (t : ℝ) := ht
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos ht' hN)
  have ha2 : a ^ 2 * N = t := by
    dsimp [a]; rw [Real.sq_sqrt (div_nonneg ht'.le hN.le)]
    field_simp
  have htime : (NNReal.mk a ha.le)^2 * T = t := by
    apply NNReal.eq
    change a ^ 2 * N = t
    exact ha2
  have hcenter : a * (2 * N) = 2 * Real.sqrt (N * (t : ℝ)) := by
    dsimp [a]
    rw [Real.sqrt_div ht'.le, Real.sqrt_mul hN.le]
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    have hspos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    field_simp
    nlinarith only [hs]
  have hscale : a * N ^ ((1 : ℝ) / 3) = Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6) := by
    dsimp [a]
    rw [Real.sqrt_div ht'.le, Real.sqrt_eq_rpow]
    have hp : N ^ (-(1 : ℝ) / 6) = N ^ ((1 : ℝ) / 3) / N ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_sub hN]
      congr 1; norm_num
    rw [hp, Real.sqrt_eq_rpow]
    ring
  -- Project one coordinate of the shared two-time scaling law.
  let S : Set (ℝ × ℝ) := {p | m * N ^ ((1 : ℝ) / 3) ≤ |p.1 - 2 * N|}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_const))
  have hF := (measurable_shortExitBulkValue n 0 T zero_le).prodMk
    (measurable_shortExitBulkValue n 0 (T + 0) zero_le)
  have hG := ((measurable_shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le).div_const
    a).prodMk
    ((measurable_shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + 0)) zero_le).div_const a)
  have he := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real S)
    (shortExit_bulk_two_time_map_dilate n a ha P hB hind T 0)
  simp only [measureReal_def, Measure.map_apply hF hS, Measure.map_apply hG hS] at he
  have hset : {g | (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
      shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + 0)) zero_le g / a) ∈ S} =
      {g | m * (Real.sqrt (t : ℝ) * N ^ (-(1 : ℝ) / 6)) ≤
        |shortExitBulkValue n 0 t zero_le g - 2 * Real.sqrt (N * (t : ℝ))|} := by
    ext g
    simp only [S, Set.mem_ofPred_eq, htime]
    have hx : shortExitBulkValue n 0 t zero_le g / a - 2 * N =
        (shortExitBulkValue n 0 t zero_le g - a * (2 * N)) / a := by field_simp
    rw [hx, abs_div, abs_of_pos ha, ← hcenter, ← hscale]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (le_div_iff₀ ha : m * N ^ ((1 : ℝ) / 3) ≤ _ / a ↔ _)
  change ν.real {g | (shortExitBulkValue n 0 T zero_le g,
      shortExitBulkValue n 0 (T + 0) zero_le g) ∈ S} =
    ν.real {g | (shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * T) zero_le g / a,
      shortExitBulkValue n 0 ((NNReal.mk a ha.le)^2 * (T + 0)) zero_le g / a) ∈ S} at he
  rw [hset] at he
  change ν.real {g | m * N ^ ((1 : ℝ) / 3) ≤ |shortExitBulkValue n 0 T zero_le g - 2 * N|} = _ at he
  have hb := brownian_bulk_one_point_characteristic n P hB hind m hm
  change ν.real {g | m * N ^ ((1 : ℝ) / 3) ≤ |shortExitBulkValue n 0 T zero_le g - 2 * N|} ≤ _ at hb
  change ν.real _ ≤ _
  rw [← he]
  convert hb using 1; congr 2; ring

end PathLaws.DL
end
