/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowConcentrationAuxParameters

/-!
# Concentration along a varying row

Source: Part V, Lemma 6.4 and Section 6.3. Generic probability. Columns `i`, rows `k` (integers),
observations `W i k`
(real random variables) with `|W i k| ≤ B`; on every fixed row the means in each `q_s` consecutive
columns sum to
`q_s mBar`; `W i k` is measurable with respect to the product inputs located within distance `l`
(maximum norm) of the
point `(i d, k σ)` of the `(u, y)` plane, where the inputs are an independent family `ξ j` with
locations `loc j`, and
`d ∈ [d₀, d₁]`, `0 < d₀`, `σ > 0` are fixed. For every `ε > 0` there are `δ₀, η₀ > 0` and `N₀`
(depending only on
`q_s, B, l, σ, d₀, d₁, ε`, not on the laws, the inputs, the locations, `d`, `mBar`) such that for
all
`N ≥ N₀`
`E sup_{(k_i), O} |∑_{i ∉ O} (W_{i,k_i} - mBar)| ≤ ε N`, the supremum over row lists `k : ℕ → ℤ`
(only
`k_0, …, k_{N-1}`
matter) with variation `|k_0| + ∑_{i=1}^{N-1} |k_i - k_{i-1}| ≤ δ₀ N` and omitted sets `O ⊆ {0, …,
N-1}` with
`|O| ≤ η₀ N`. A list given only at the retained columns is extended by holding its row across each
gap
(Part V, Lemma 6.4), which does not change the variation, so it is covered. An empty retained list
has zero discrepancy.
Combination of `row_block_mark_prob` (Chebyshev: a block average deviates by more than `t` with
probability
`≤ p_b = 2cB²/(b t²)`, `c = ⌊2l/d₀⌋ + 1`, pairwise independence of columns `≥ c` apart from
`indep_iSup_of_disjoint`; `|mBar| ≤ B` from the
mean condition), `row_marks_independent` (`2M` independence classes of the marks, `M > 2l/σ`, `b d₀
≥ 2l`),
`sparse_path` (`q = 2M`, list version, constant independent of `b`), `row_recorded_travel` (the
recorded sites are distinct and
visited in `≤ D + δ₀ N` steps), and `row_block_discrepancy` (the pathwise bound `t N + 2BbM +
2B(bδ₀N + b + η₀N)`). The constants are
chosen in the order `t`, then `b` (a multiple of `q` with `2B²C₁√(2c)/t · (N+bδ₀N+b)/(N√b)` small),
then `δ₀ ≤ 1/b`, `η₀`, finally `N₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Averaging full periods on a varying row (Lemma 6.4). -/
theorem row_concentration.{v} (q : ℕ+) (B l σ d₀ d₁ : ℝ) (hB : 0 ≤ B) (hl : 0 ≤ l) (hσ : 0 < σ)
    (hd₀ : 0 < d₀) (hd₁ : d₀ ≤ d₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ η₀ : ℝ, 0 < δ₀ ∧ 0 < η₀ ∧ ∃ N₀ : ℕ,
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ι : Type v) (β : ι → Type v) [∀ j, MeasurableSpace (β j)] (ξ : ∀ j, Ω → β j)
        (loc : ι → ℝ × ℝ), (∀ j, Measurable (ξ j)) → iIndepFun ξ P →
        ∀ d : ℝ, d₀ ≤ d → d ≤ d₁ →
        ∀ W : ℤ → ℤ → Ω → ℝ,
          (∀ i k : ℤ,
            @Measurable Ω ℝ
              (⨆ j ∈ {j : ι | max (|(loc j).1 - (i : ℝ) * d|) (|(loc j).2 - (k : ℝ) * σ|) ≤ l},
                MeasurableSpace.comap (ξ j) inferInstance) inferInstance (W i k)) →
          (∀ i k ω, |W i k ω| ≤ B) →
          ∀ mbar : ℝ,
            (∀ k i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℕ)), ∫ ω, W i k ω ∂P) = (q : ℝ) * mbar) →
            ∀ N : ℕ, N₀ ≤ N →
              ∫⁻ ω, ⨆ (k : ℕ → ℤ) (O : Finset ℕ)
                  (_ : O ⊆ Finset.range N ∧
                    ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ₀ * N ∧
                    (O.card : ℝ) ≤ η₀ * N),
                  ENNReal.ofReal |∑ i ∈ Finset.range N \ O, (W (i : ℤ) (k i) ω - mbar)| ∂P ≤
                ENNReal.ofReal (ε * N) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * l / σ)
  have hMpos : 0 < M := by
    have h0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast h0
  obtain ⟨c, hc⟩ := exists_nat_gt (2 * l / d₀)
  have hcsep : 2 * l < (c : ℝ) * d₀ := (div_lt_iff₀ hd₀).1 hc
  obtain ⟨C, hC, hSparse⟩ := sparse_path.{v} ⟨2 * M, by omega⟩
  obtain ⟨t, b, δ, η, N₀, ht, hb, hqb, hgeo, hδ, hη, hδb, hbound⟩ :=
    RowConcentrationAux.choose_parameters q B l d₀ C hB hd₀ hC c ε hε
  refine ⟨δ, η, hδ, hη, N₀, ?_⟩
  intro Ω _ P _ ι β _ ξ loc hξm hξ d hdd hdd₁ W hW hbd m hmean N hN
  have _ := hd₁
  have _ := hdd₁
  have hWm := RowConcentrationAux.measurable_column hξm hW
  have hm := RowConcentrationAux.mean_abs_le (P := P) hbd q hmean
  let p : ℝ := 2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2)
  let A : ℤ × ℤ → Set Ω := fun z => {ω | t < |(∑ i ∈ Finset.Ico (z.1 * (b : ℤ))
    (z.1 * (b : ℤ) + b), W i z.2 ω) / (b : ℝ) - m|}
  have hAm : ∀ z, MeasurableSet (A z) := by
    intro z
    exact RowMarksIndependentAux.measurableSet_mark (W · z.2) _ _ _ m t
      (fun i _ => hWm i z.2)
  have hAp : ∀ z, P (A z) ≤ ENNReal.ofReal p := by
    intro z
    exact row_block_mark_prob c B hB q b q.pos hb hqb Ω P (W · z.2)
      (fun i => hWm i z.2) (fun i ω => hbd i z.2 ω)
      (RowConcentrationAux.independent_columns hξm hξ hd₀ hdd hW hcsep z.2)
      m (hmean z.2) (z.1 * (b : ℤ)) t ht
  obtain ⟨col, hcol⟩ := row_marks_independent l σ d₀ d hl hσ hd₀ hdd M b hM hgeo hb
    Ω P ι β ξ loc hξm hξ W hW m t
  have hsp := (hSparse Ω P A hAm col hcol p hAp).2 (2 * (N / b) + 1)
  have hest := RowConcentrationAux.expectation_bound P W B t m δ η C p hB ht.le hm hbd
    b N (2 * (N / b) + 1) hb (RowConcentrationAux.budget_bound b N hb hδb) hsp
  apply hest.trans
  have hnum := (hbound N hN).2
  have ha : 0 ≤ t * N + 2 * B * ((b : ℝ) * δ * N + b + η * N) := by positivity
  have hc0 : 0 ≤ 2 * B * (b : ℝ) := by positivity
  have hs0 : 0 ≤ C * (((2 * (N / b) + 1 : ℕ) : ℝ) + 1) * Real.sqrt p := by positivity
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add ha (mul_nonneg hc0 hs0)]
  exact ENNReal.ofReal_le_ofReal hnum

end AhlbergHoffman.Strict.Improvement
