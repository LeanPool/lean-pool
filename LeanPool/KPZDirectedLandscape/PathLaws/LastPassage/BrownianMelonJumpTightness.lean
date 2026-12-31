/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpFixedRankTightness
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Brownian melon jump tightness -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal ProbabilityTheory
open PathLaws PathLaws.DL

noncomputable section

namespace PathLaws.LastPassage

variable (β : ProbabilityMeasure SheetBrownianEnvironment)

local macro "realJump(" n:term ", " B:term ", " j:term ", " x:term ", " y:term ", " hx:term ")" :
  term =>
  `(if hj : $j < $n then
      if hg : airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x ≤
        rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y then
        sheetMelonJumpAt (sheetBrownianMelon $n $B)
          ⟨(airySheetPhysicalStart ⟨$n + 1, Nat.succ_pos $n⟩ $x,
            rescaledMelonTime ⟨$n + 1, Nat.succ_pos $n⟩ $y), hg⟩
          (by
            have h : 0 < $x := $hx
            unfold airySheetPhysicalStart
            positivity) ⟨$j, hj⟩
      else 0
    else 0)

/-- DOV `L:zk-unif-bound`: a single larger rank gives an eventual lower tail.
Assumes `brownian_melon_jump_pointwise_summable` from
`DL-PROVE-DOV-MELON-JUMP-POINTWISE`. -/
theorem brownian_melon_jump_eventual_lower_tail_of_deps
    (h_brownian_melon_jump_pointwise_summable : ∀ (x : ℝ) (hx : 0 < x) (y : ℝ)
      (ε : ℝ) (_hε : 0 < ε),
      (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
        β.toMeasure {B | ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (j : ℕ) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ k : ℕ, j ≤ k ∧ ∃ L : ℝ, ∀ᶠ n : ℕ in atTop,
      β.toMeasure {B | realJump(n, B, k, x, y, hx) < L} ≤ η := by
  -- Summability makes the large-rank limsup smaller than the budget.
  have hs := h_brownian_melon_jump_pointwise_summable x hx y 1 (by norm_num)
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs
  have he := (tendsto_order.1 ht).2 η hη
  obtain ⟨K, hK⟩ := eventually_atTop.1 he
  let k := max j K
  have hk : j ≤ k := le_max_left _ _
  have hsmall := hK k (le_max_right _ _)
  refine ⟨k, hk, -Real.sqrt ((k + 1) / (2 * x)) - Real.sqrt (k + 1), ?_⟩
  have hev := eventually_lt_of_limsup_lt hsmall
  filter_upwards [hev] with n hn
  apply (measure_mono ?_).trans hn.le
  intro B h
  simp only [mem_ofPred_eq, one_mul] at *
  have : realJump(n, B, k, x, y, hx) + Real.sqrt ((k + 1) / (2 * x)) <
      -Real.sqrt (k + 1) := by linarith
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)


/-- DOV `L:zk-unif-bound`: the actual fixed-rank jump laws are tight.
Assumes `brownian_melon_jump_pointwise_summable` from
`DL-PROVE-DOV-MELON-JUMP-POINTWISE`. -/
theorem brownian_melon_jump_fixed_rank_tight_of_deps
    (h_brownian_melon_jump_pointwise_summable : ∀ (x : ℝ) (hx : 0 < x) (y : ℝ)
      (ε : ℝ) (_hε : 0 < ε),
      (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
        β.toMeasure {B | ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    (x : ℝ) (hx : 0 < x) (y : ℝ) (j : ℕ) :
    IsTightMeasureSet (range fun n : ℕ =>
      (β.map (fun B => realJump(n, B, j, x, y, hx))).toMeasure) := by
  -- Apply the fixed-rank criterion to the literal measurable jump readouts.
  refine melon_fixed_rank_tightness (fun _ => β)
    (fun n k B => realJump(n, B, k, x, y, hx)) ?_ j y ?_ ?_
  · intro n k
    split_ifs
    · have hstart : 0 ≤ airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x := by
        unfold airySheetPhysicalStart
        positivity
      exact (measurable_sheetMelonJumpAt _ hstart _).comp
        (continuous_sheetBrownianMelon n).measurable
    · exact measurable_const
    · exact measurable_const
  -- The reversed optimizer coordinates are ordered and bounded by the endpoint.
  · filter_upwards [eventually_sheetMelonWindow x y, eventually_gt_atTop j] with n hg hj
    intro k hjk hkn B
    simp only [dite_eq_left hj, dite_eq_left hkn, dite_eq_left hg]
    let t := greatestOptimizer (sheetMelonRows (sheetBrownianMelon n B))
      ⟨(airySheetPhysicalStart ⟨n + 1, Nat.succ_pos n⟩ x,
        rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y), hg⟩
    have hmono : t.val (⟨k, hkn⟩ : Fin n).rev ≤ t.val (⟨j, hj⟩ : Fin n).rev :=
      t.property.2 (Fin.rev_le_rev.mpr (by exact_mod_cast hjk))
    have hup := t.property.1.2 (⟨j, hj⟩ : Fin n).rev
    change t.val (⟨j, hj⟩ : Fin n).rev ≤ rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ y at hup
    have hd : 0 < 2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    constructor
    · exact div_le_div_of_nonneg_right (sub_le_sub_right hmono 1) hd.le
    · change (t.val (⟨j, hj⟩ : Fin n).rev - 1) / (2 * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 /
      3 : ℝ))) ≤ y
      unfold rescaledMelonTime at hup
      apply (div_le_iff₀ hd).2
      calc
        _ ≤ (1 + 2 * y * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ))) - 1
          := sub_le_sub_right hup 1
        _ = _ := by ring
  · exact brownian_melon_jump_eventual_lower_tail_of_deps β
      h_brownian_melon_jump_pointwise_summable x hx y j


/-- DOV `L:zk-unif-bound`: rational readouts of the common Brownian coupling
have tight marginal laws. Assumes `brownian_melon_jump_pointwise_summable`
from `DL-PROVE-DOV-MELON-JUMP-POINTWISE`. -/
theorem sheet_melon_jump_marginal_tight_of_deps
    (h_brownian_melon_jump_pointwise_summable : ∀ (x : ℝ) (hx : 0 < x) (y : ℝ)
      (ε : ℝ) (_hε : 0 < ε),
      (∑' j : ℕ, Filter.limsup (fun n : ℕ =>
        β.toMeasure {B | ε * Real.sqrt (j + 1) <
          |realJump(n, B, j, x, y, hx) + Real.sqrt ((j + 1) / (2 * x))|}) atTop) ≠ ∞)
    (a : SheetJumpIndex) :
    IsTightMeasureSet (range fun n : ℕ =>
      ((β.map (sheetBrownianJointReadout n)).map (fun q => q.2.2.1 a)).toMeasure) := by
  -- Push forward the common environment and identify its rational coordinate.
  have hx : (0 : ℝ) < (a.2.1.val : ℝ) := by exact_mod_cast a.2.1.property
  have ht := brownian_melon_jump_fixed_rank_tight_of_deps β
    h_brownian_melon_jump_pointwise_summable (a.2.1.val : ℝ) hx (a.2.2 : ℝ) a.1
  convert ht using 1
  congr 1
  funext n
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map]
  · congr 1
  · exact (measurable_pi_apply a).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · exact measurable_sheetBrownianJointReadout n

end PathLaws.LastPassage
