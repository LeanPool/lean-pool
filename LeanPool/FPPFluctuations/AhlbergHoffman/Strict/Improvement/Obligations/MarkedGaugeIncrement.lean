/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementAux

/-!
# The increment of the marked gauge for all pairs of copies (Part V, Lemma 4.2, (4.4))

Source: Part V, Lemma 4.2, (4.4) ("For a fixed bound on the separation the constant may depend on
this bound") and
Part V, Section 4.2 (last paragraph of the proof). For any two copies `c, c'` (parallel or
transverse, equal or distinct labels, any
shifts, possibly the same copy at two levels) and marked cuts `i, i'` whose nominal points are
within a fixed `ρ` in
`(A,B)` coordinates: `‖ψ_{c'}(i') - ψ_c(i) - P(c', i') + P(c, i)‖₁ ≤ C β`, `C` depending on `ρ`.
Proof: parallel (or
equal) labels: insert one independent transverse road marked at the first nominal cut; transverse
copies with shared
private inputs: insert an independent road of the second type at the first cut and one of the first
type at the
second cut; every adjacent comparison is then a transverse comparison with distinct labels
(`markedGauge_increment_transverse`)
and the differences add (triangle inequality for the `L¹` norm); a larger separation is subdivided
into
boundedly many steps of nominal length at most two with intermediate nominal points rounded to
scaled lattice sites
(within one unit for `n` large) and fresh translated roads there. Auxiliary roads live in an
enlarged label set; the
claim for `Λ` is the marginal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Prices at two marked cuts at bounded nominal separation `ρ` differ by the potential increment up
to `O(β)` in
`L¹` (Part V, Lemma 4.2, (4.4)). Uniform over the initial direction neighborhoods (Part V,
  Section 3.2 and Lemma 4.2) and in `s` (Part V, Section 4; needed by
`periodSlope_mean`, Part V, Section 8.1, and by `costBounds`, `gaugeTail` for every `s < 1/4`). -/
theorem markedGauge_increment
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (c c' : RoadCopy Λ) (i i' : ℤ),
      ‖abCoord g (copyNominal g n c' i' - copyNominal g n c i)‖ ≤ ρ →
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal
          |markedGauge π c' x i' - markedGauge π c x i -
            ((occurrencePotential f.h n x.1 (copyWalk π c' x) (copyCut π c' x i')).toReal -
              (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)|
          ∂(worldLaw P π.U Λ) ≤
        ENNReal.ofReal (C * π.value) := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hTr⟩ :=
    markedGauge_increment_transverse P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun ρ => ?_⟩
  let K : ℕ := ⌈max ρ 0⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hρ : ρ ≤ (K : ℝ) := by
    have hc := Nat.le_ceil (max ρ 0)
    dsimp only [K]
    push_cast
    linarith only [hc, le_max_left ρ 0]
  refine ⟨((K + 2 : ℕ) : ℝ) * (3 * C₀), by positivity, fun g hg => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hTr g hg
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * latticeConstant g)
  let N₁ : ℕ+ := ⟨M + 1, Nat.succ_pos _⟩
  refine ⟨max N₀ N₁, fun n hn π Λ c c' i i' hnear => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hscale : 8 * latticeConstant g ≤ (n : ℝ) := by
    have h₁ : 8 * latticeConstant g ≤ (N₁ : ℝ) := by
      change 8 * latticeConstant g ≤ ((M + 1 : ℕ) : ℝ)
      push_cast
      linarith only [hM]
    have h₂ : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
    exact h₁.trans h₂
  have hbase : ∀ {L : Type} (a b : RoadCopy L) (j k : ℤ),
      a.isB = false → b.isB = true → a.label ≠ b.label →
      ‖abCoord g (copyNominal g n b k - copyNominal g n a j)‖ ≤ 4 →
      MarkedGaugeIncrementAux.distance π a b j k ≤ ENNReal.ofReal (C₀ * π.value) := by
    intro L a b j k ha hb hl hab
    rw [MarkedGaugeIncrementAux.distance_eq]
    exact hN₀ n hn₀ π a b j k ha hb hl hab
  have hlocal :=
    MarkedGaugeIncrementAux.nearby (Λ := Λ) π hscale (ENNReal.ofReal (C₀ * π.value)) hbase
  have hchain := MarkedGaugeIncrementAux.chain π (3 * ENNReal.ofReal (C₀ * π.value))
    hlocal hscale K hK c c' i i' (hnear.trans hρ)
  rw [MarkedGaugeIncrementAux.distance_eq] at hchain
  refine hchain.trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (K + 2 : ℕ))]
  congr 1
  ring

end AhlbergHoffman.Strict.Improvement
