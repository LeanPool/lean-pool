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
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.PowTree.Chain
import LeanPool.FPPFluctuations.Lattice.PowTree.Level
import LeanPool.FPPFluctuations.Lattice.PowTree.LevelSum
import LeanPool.FPPFluctuations.Lattice.PowTree.Terminal
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! The binary-tree estimate of `power.tex`, lines 512–524. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The uniform upper envelope from a fixed source to the full binary-tree window. -/
theorem pow_binary_tree_of_atom_lt_half_of_inputs
    (h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
          ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 2 →
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
            ∀ x : ℝ, 1 ≤ x →
              P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
                  |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
                ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
          ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ t w : ℝ, |t| ≤ 3 / 2 → 1 ≤ w → w ≤ n / 4 → ∀ k : ℤ,
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
        (∀ᵐ ω ∂P, ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 2 →
          (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
            powTangent μ t (point (vtx n y) - point (vtx 0 k)) ≤ V ω) := by
  classical
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  have hdiff := regDouble_chart_differentiable μ hC1
  obtain ⟨C, hC, htail⟩ :=
    h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨K, L, hK, hL, N₁, hN₁, hlevel⟩ :=
    powTree_exists_edge_envelope F hexp hatom P hP μ hμ hC1 hC htail
  obtain ⟨T, hT, hterm⟩ := powTree_exists_terminal_envelope F hexp P hP μ
  obtain ⟨S, hS, hsum⟩ := powTree_sum_dyadic_error
  obtain ⟨D, hD, N₂, _hN₂, hadditive⟩ := powTree_eventually_sum_additive_le hL.le
  obtain ⟨c, hc, hlow⟩ := powTree_error_scale_ge μ
  let M := μ.1 (pt2 0 1)
  have hM : 0 ≤ M := apply_nonneg _ _
  let A := K + T + 14 * M
  have hA : 0 < A := by dsimp [A]; positivity
  let N := max 8 (max N₁ N₂)
  refine ⟨K * S + 1 + A * (D / c), by positivity, N, (by decide : 2 ≤ 8).trans (le_max_left ..), ?_⟩
  intro n hn t w ht hw hwn k
  have hn₈ := (le_max_left 8 (max N₁ N₂)).trans hn
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  obtain ⟨J, hJ, hJ'⟩ := powTree_exists_depth hn₈
  let l := t - w / (2 * n)
  let u := t + w / (2 * n)
  let H := powErrorScale μ n t w
  let s (j : ℕ) := corDyadicScale n (j + 1)
  let e (j : ℕ) := ((j : ℝ) + 2) ^ 2 * (s j / n) ^ (1 / 10 : ℝ)
  let b := ((J : ℝ) + 2) ^ 2 + (n : ℝ) ^ (1 / 40 : ℝ) + Real.log n ^ L + 1
  let R := max (slopeCost μ l - slopeCost μ t - deriv (slopeCost μ) t * (l - t))
    (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (u - t))
  have hR : 0 ≤ R := by
    have hs := powTree_slope_support μ (hdiff t) l
    exact (show 0 ≤ slopeCost μ l - slopeCost μ t - deriv (slopeCost μ) t * (l - t) by
      linarith only [hs]).trans (le_max_left ..)
  have hHlow := hlow n hn₁ t w ht (by linarith) hwn (hdiff t)
  have hH : 0 ≤ H := (by positivity : 0 ≤ c * (n : ℝ) ^ (1 / 10 : ℝ)).trans hHlow
  have hE : (n : ℝ) * R ≤ H := by
    obtain ⟨hl, hu⟩ := powTree_boundary_slopes hn₁ ht (by linarith) hwn
    obtain ⟨c', _, hc', _, hB⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
    have hpos : 0 ≤ c' * 1 ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) := by positivity
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
    have hl' := hpos.trans (hB l (hl.trans (by norm_num)) 1 n le_rfl hn').1
    have hu' := hpos.trans (hB u (hu.trans (by norm_num)) 1 n le_rfl hn').1
    dsimp only [H, powErrorScale]
    change (n : ℝ) * R ≤
      (n : ℝ) * max (slopeCost μ l - slopeCost μ t + deriv (slopeCost μ) t * (w / (2 * n)))
        (slopeCost μ u - slopeCost μ t - deriv (slopeCost μ) t * (w / (2 * n))) +
        envelopeB μ (1 / 10) 1 n l + envelopeB μ (1 / 10) 1 n u
    have he : l - t = -(w / (2 * n)) ∧ u - t = w / (2 * n) := by dsimp [l, u]; constructor <;> ring
    dsimp only [R]
    rw [he.1, he.2, mul_neg, sub_neg_eq_add]
    linarith only [hl', hu']
  have hb : 0 ≤ b := by
    have hlog := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn₁)
    dsimp [b]
    positivity
  have hedges : ∀ j : ℕ, j < J → ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
      (∫ ω, V ω ∂P) ≤ K * (e j * H + b) ∧
      ∀ i < 2 ^ (j + 1), ∀ ω,
        let a := powTreeVertex n k l u j (i / 2)
        let z := powTreeVertex n k l u (j + 1) i
        a.1 + 2 ≤ z.1 ∧
          (stripTime a.1 z.1 ω a z).toReal - powTangent μ t (point z - point a) ≤
            V ω + s j * R + 14 * M := by
    intro j hj
    obtain ⟨V, hV, hV₀, hVmean, hVstep⟩ := hlevel n J
      (((le_max_left N₁ N₂).trans (le_max_right 8 _)).trans hn)
      hJ t w ht (by linarith) hwn (hdiff t) k j hj
    refine ⟨V, hV, hV₀, hVmean.trans ?_, hVstep⟩
    have hh : ((j : ℝ) + 2) ^ 2 ≤ ((J : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add_left (by exact_mod_cast hj.le) _) _
    dsimp only [e, b, s, H]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [hh]
  choose V hV hV₀ hVmean hVstep using hedges
  let W (j : ℕ) (ω : Config 1) := if hj : j < J then V j hj ω else 0
  have hW (j) (hj : j ∈ Finset.range J) : Integrable (W j) P := by
    simpa only [W, dite_eq_left (Finset.mem_range.mp hj)] using hV j (Finset.mem_range.mp hj)
  have hWs (j) (hj : j ∈ Finset.range J) (ω) : 0 ≤ W j ω := by
    simpa only [W, dite_eq_left (Finset.mem_range.mp hj)] using hV₀ j (Finset.mem_range.mp hj) ω
  have hWi (j) (hj : j ∈ Finset.range J) : (∫ ω, W j ω ∂P) ≤ K * (e j * H + b) := by
    simpa only [W, dite_eq_left (Finset.mem_range.mp hj)] using hVmean j (Finset.mem_range.mp hj)
  obtain ⟨U, hU, hU₀, hUmean, hUstep⟩ := hterm n J hn₈ hJ hJ' t w ht hw hwn k
  let D₀ := (n : ℝ) * R + 14 * M * J
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  refine ⟨fun ω => (∑ j ∈ Finset.range J, W j ω) + U ω + D₀,
    ((integrable_finsetSum _ hW).add hU).add (integrable_const _),
    ae_of_all _ fun ω => add_nonneg (add_nonneg (Finset.sum_nonneg fun j hj => hWs j hj ω)
      (hU₀ ω)) hD₀, ?_, ae_of_all _ fun ω y hy => ?_⟩
  · rw [integral_add (f := fun ω => (∑ j ∈ Finset.range J, W j ω) + U ω)
      ((integrable_finsetSum _ hW).add hU) (integrable_const D₀),
      integral_add (integrable_finsetSum _ hW) hU, integral_finsetSum _ hW]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsumMean := Finset.sum_le_sum hWi
    have hsumMean' : ∑ j ∈ Finset.range J, K * (e j * H + b) ≤ K * (S * H + (J : ℝ) * b) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_right (hsum n J hn₀) hH) _) hK.le
    have hbudget := hadditive n J (((le_max_right N₁ N₂).trans (le_max_right 8 _)).trans hn) hJ
    have hbudget' : ((J : ℝ) + 1) * b ≤ (D / c) * H := by
      exact hbudget.trans (by
        calc
          _ = (D / c) * (c * (n : ℝ) ^ (1 / 10 : ℝ)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hHlow (by positivity))
    have hsmall : K * ((J : ℝ) * b) + T * ((J : ℝ) + 2) ^ 2 + 14 * M * J ≤
        A * (((J : ℝ) + 1) * b) := by
      have h₁ : (J : ℝ) * b ≤ ((J : ℝ) + 1) * b :=
        mul_le_mul_of_nonneg_right (by linarith) hb
      have h₂ : ((J : ℝ) + 2) ^ 2 ≤ ((J : ℝ) + 1) * b := by
        have hsq : ((J : ℝ) + 2) ^ 2 ≤ b := by
          dsimp [b]
          have hp : 0 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by positivity
          have hl : 0 ≤ Real.log n ^ L := Real.rpow_nonneg
            (Real.log_nonneg (by exact_mod_cast hn₁)) _
          linarith only [hp, hl]
        exact hsq.trans (le_mul_of_one_le_left hb (le_add_of_nonneg_left (Nat.cast_nonneg J)))
      have h₃ : (J : ℝ) ≤ ((J : ℝ) + 1) * b := by
        have hb₁ : 1 ≤ b := by
          dsimp [b]
          have hp : 0 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by positivity
          have hl : 0 ≤ Real.log n ^ L := Real.rpow_nonneg
            (Real.log_nonneg (by exact_mod_cast hn₁)) _
          linarith only [sq_nonneg ((J : ℝ) + 2), hp, hl]
        exact (le_mul_of_one_le_right (Nat.cast_nonneg J) hb₁).trans h₁
      dsimp [A]
      nlinarith only [mul_le_mul_of_nonneg_left h₁ hK.le,
        mul_le_mul_of_nonneg_left h₂ hT.le, mul_le_mul_of_nonneg_left h₃
          (show 0 ≤ 14 * M by positivity)]
    have h := mul_le_mul_of_nonneg_left hbudget' hA.le
    dsimp only [D₀]
    change _ ≤ (K * S + 1 + A * (D / c)) * H
    nlinarith only [hsumMean.trans hsumMean', hUmean, hsmall, h, hE]
  · obtain ⟨i, hi, hstep⟩ := hUstep y hy
    let x := powTreeVertex n k l u J i
    have hx := powTree_column_mem n k l u J i
    have hk : InStrip 0 n (vtx 0 k) := ⟨le_rfl, Int.natCast_nonneg n⟩
    have hy' : InStrip 0 n (vtx n y) := ⟨Int.natCast_nonneg n, le_rfl⟩
    obtain ⟨hgap, hlast⟩ := hstep ω
    change x.1 + 2 ≤ (n : ℤ) at hgap
    have hlast' : (stripTime 0 n ω x (vtx n y)).toReal ≤
        (stripTime x.1 n ω x (vtx n y)).toReal :=
      ENNReal.toReal_mono (stripTime_lt_top hgap ω
        (show InStrip x.1 n x from ⟨le_rfl, hx.2⟩)
        (show InStrip x.1 n (vtx n y) from ⟨hx.2, le_rfl⟩)).ne
        (stripTime_anti hx.1 le_rfl ω x (vtx n y))
    have htri := powTree_strip_real_triangle hn₂ ω hk hx hy'
    have hchain := powTree_reduced_cost_le_sum μ n hn₂ k l u t ω J
      (fun j => W j ω + s j * R + 14 * M) (by
        intro j hj j' hj'
        simpa only [W, dite_eq_left hj] using hVstep j hj j' hj' ω) i hi
    have hlen : ∑ j ∈ Finset.range J, s j ≤ n := by
      simp_rw [s, ← powTree_column_succ]
      rw [Finset.sum_range_sub, powTreeColumn, powTreeColumn, corDyadicScale, corDyadicScale,
        pow_zero, div_one, sub_self, sub_zero]
      exact sub_le_self _ (by positivity)
    have hchain' : (stripTime 0 n ω (vtx 0 k) x).toReal -
        powTangent μ t (point x - point (vtx 0 k)) ≤ (∑ j ∈ Finset.range J, W j ω) + D₀ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hchain
      have h := mul_le_mul_of_nonneg_right hlen hR
      change _ ≤ _ + ((n : ℝ) * R + 14 * M * J)
      linarith only [hchain, h]
    have htan : powTangent μ t (point (vtx n y) - point (vtx 0 k)) =
        powTangent μ t (point (vtx n y) - point x) +
          powTangent μ t (point x - point (vtx 0 k)) := by
      rw [← powTree_tangent_add, sub_add_sub_cancel]
    rw [htan]
    linarith only [htri, hlast, hlast', hchain']

end FPPLattice
