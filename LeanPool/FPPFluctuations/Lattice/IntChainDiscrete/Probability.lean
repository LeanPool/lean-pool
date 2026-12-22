/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.IntCuts.Scales
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Probability estimates for the rounded endpoint and the finitely many strip events. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem int_chain_measure_total_le (P : Measure (Config 1)) (μ : PtNorm 1)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t b q w C : ℝ)
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hC : 0 < C) (hb : |b| ≤ μ.val (pt2 0 1)) :
    let m := k * n
    let j := round ((m : ℝ) * t)
    let y := vtx m j
    let H := 2 * C * (32 : ℝ) ^ 2 + μ.val (pt2 0 1)
    P {ω | C * q * (32 : ℝ) ^ 2 * (intTimeFactor ((m : ℝ) / n) +
        Real.sqrt (|(j - t * m) / w|)) <
      |(passageTime ω 0 y : ℝ) - m * slopeCost μ ((j : ℝ) / m)|} ≤
      ENNReal.ofReal (Real.exp (-32)) →
    P {ω | H * Real.sqrt k < ((passageTime ω 0 y : ℝ) - scLinear μ t b y) / q} ≤
      ENNReal.ofReal (1 / 32) := by
  intro m j y H htail
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsk : 1 ≤ Real.sqrt (k : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hkR
  have hq₀ := zero_lt_one.trans_le hq
  have hV : 0 ≤ μ.val (pt2 0 1) := apply_nonneg _ _
  have hr : |(j : ℝ) - t * m| ≤ 1 / 2 := intCut_round_error m t
  have ht : intTimeFactor ((m : ℝ) / n) ≤ Real.sqrt k := by
    have he : (m : ℝ) / n = k := by simp [m, hnR.ne']
    rw [he, intTimeFactor]
    split
    · have hke : (k : ℝ) = 1 := le_antisymm (by assumption) hkR
      rw [hke, Real.one_rpow, Real.sqrt_one]
    · exact le_rfl
  have hy : Real.sqrt (|((j : ℝ) - t * m) / w|) ≤ 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hw), div_le_iff₀ (zero_lt_one.trans_le hw),
      one_mul]
    linarith only [hr, hw]
  have hnorm : (m : ℝ) * slopeCost μ ((j : ℝ) / m) - m * slopeCost μ t ≤ μ.val (pt2 0 1) / 2 := by
    have hd := abs_slopeCost_sub_le μ ((j : ℝ) / m) t
    have he : (m : ℝ) * ((j : ℝ) / m - t) = (j : ℝ) - t * m := by field_simp
    have hh := mul_le_mul_of_nonneg_left hd hm.le
    have he' : (m : ℝ) * |(j : ℝ) / m - t| = |(j : ℝ) - t * m| := by
      conv_lhs => lhs; rw [← abs_of_nonneg hm.le]
      rw [← abs_mul, he]
    rw [← mul_assoc, mul_comm (m : ℝ) (μ.val (pt2 0 1)), mul_assoc, he'] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hr hV)
    linarith only [hh',
      mul_le_mul_of_nonneg_left (le_abs_self (slopeCost μ ((j : ℝ) / m) - slopeCost μ t)) hm.le]
  refine (measure_mono (t := {ω | C * q * (32 : ℝ) ^ 2 * (intTimeFactor ((m : ℝ) / n) +
      Real.sqrt (|((j : ℝ) - t * m) / w|)) <
    |(passageTime ω 0 y : ℝ) - m * slopeCost μ ((j : ℝ) / m)|}) ?_).trans (htail.trans ?_)
  · intro ω hω
    change H * Real.sqrt k < ((passageTime ω 0 y : ℝ) - scLinear μ t b y) / q at hω
    change _ < |(passageTime ω 0 y : ℝ) - m * slopeCost μ ((j : ℝ) / m)|
    by_contra! h
    change |(passageTime ω 0 y : ℝ) - m * slopeCost μ ((j : ℝ) / m)| ≤ _ at h
    have hbound := mul_le_mul_of_nonneg_left (add_le_add ht (hy.trans hsk))
      (show 0 ≤ C * q * (32 : ℝ) ^ 2 by positivity)
    have hc : (passageTime ω 0 y : ℝ) - m * slopeCost μ t ≤
        (2 * C * (32 : ℝ) ^ 2) * q * Real.sqrt k + μ.val (pt2 0 1) / 2 := by
      linarith only [h.trans hbound, le_abs_self ((passageTime ω 0 y : ℝ) -
        m * slopeCost μ ((j : ℝ) / m)), hnorm]
    have hh := intCut_centered_le μ m t b (passageTime ω 0 y) _ hb hc
    have hV' := le_mul_of_one_le_right hV (one_le_mul_of_one_le_of_one_le hsk hq)
    have hω' := (lt_div_iff₀ hq₀).mp hω
    dsimp only [y] at hω'
    dsimp only [H] at hω'
    linarith only [hh, hV', hω']
  · apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 32)]
    linarith only [Real.add_one_le_exp (32 : ℝ)]

theorem int_chain_round_slope_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| ≤ 1) :
    |(round ((m : ℝ) * t) : ℝ) / m| ≤ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hm'), div_le_iff₀ (zero_lt_one.trans_le hm')]
  have h := abs_add_le ((round ((m : ℝ) * t) : ℝ) - t * m) (t * m)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (zero_le_one.trans hm')] at h
  have hh := mul_le_mul_of_nonneg_right ht (zero_le_one.trans hm')
  linarith only [h, hh, intCut_round_error m t, hm']

theorem int_chain_tail_eventually_small {A b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    {η : ℝ} (hη : 0 < η) :
    ∃ v : ℝ, 1 ≤ v ∧ A * Real.exp (-(b * v ^ θ)) ≤ η := by
  have hlim : Tendsto (fun v : ℝ => A * Real.exp (-(b * v ^ θ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hθ).const_mul_atTop hb))).const_mul A
    simpa only [Function.comp_def, mul_zero] using h
  exact ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually (gt_mem_nhds hη))).exists.imp
    fun _ h => ⟨h.1, h.2.le⟩

theorem int_chain_measure_biUnion_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (E : ι → Set Ω) (δ : ℝ≥0∞)
    (h : ∀ i ∈ s, P (E i) ≤ δ) : P (⋃ i ∈ s, E i) ≤ s.card * δ := by
  classical
  calc
    _ ≤ ∑ i ∈ s, P (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

theorem int_chain_measure_of_cover {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {G E₁ E₂ E₃ E₄ E₅ : Set Ω}
    (h₁ : P E₁ ≤ ENNReal.ofReal (1 / 32)) (h₂ : P E₂ ≤ ENNReal.ofReal (1 / 32))
    (h₃ : P E₃ ≤ ENNReal.ofReal (1 / 32)) (h₄ : P E₄ ≤ ENNReal.ofReal (1 / 32))
    (h₅ : P E₅ ≤ ENNReal.ofReal (1 / 32))
    (hcover : ∀ᵐ ω ∂P, ω ∈ G ∪ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅)) :
    ENNReal.ofReal (3 / 4) ≤ P G := by
  let E := E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅
  have he : P E ≤ ENNReal.ofReal (1 / 4) := calc
    _ ≤ P E₁ + P E₂ + P E₃ + P E₄ + P E₅ :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans (by
      repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
  have heq : G ∪ E =ᵐ[P] univ := hcover.mono fun _ h => by
    simp only [mem_univ]
    exact ⟨fun _ => trivial, fun _ => h⟩
  have htotal : 1 ≤ P G + ENNReal.ofReal (1 / 4) := by
    rw [← measure_univ (μ := P), ← measure_congr heq]
    exact (measure_union_le _ _).trans (add_le_add le_rfl he)
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  calc
    _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ ≤ _ := htotal

end FPPLattice
