/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Normed.Field.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinSquareEmbedding
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IidExtension
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ThinSquareComparisonAux

/-!
# Comparison of rectangle maxima with square maxima

Source: Part V, Section 6.2 ("To estimate the maxima, put `b = ⌈√m⌉`. In another copy of `Λ`, for
each rectangle take
a `b`-by-`b` square of sites with lower corner at the lattice offset plus `4Sb(i+j, i+2j)`. … Fix,
for each input
rectangle, an injection of its sites into its assigned square … Put the original values at their
images … Fill
every unassigned target site with an independent draw from the common law. The resulting target
lattice is iid, and
every rectangle maximum is bounded by its square maximum simultaneously. For every increasing list
of rectangles, a
site attaining each square maximum gives a permitted chain. … Hence Part V, (6.4) bounds the
expected supremum …").
Setting: `Y k`, `k ∈ ℤ²`, nonnegative iid (sites `pos k = c + S k` of a translate of `S ℤ²`),
satisfying the collection
assumption (Part V, (6.4)) with constants `C₀, C₁` (for every deterministic coordinate square of
radius `L ≥ 1` about any
`x`, the expected largest sum over lists whose successive displacements have both coordinates `≥
2S`, i.e. index
increments `≥ 2`, is `≤ C₀ L + C₁`). Let `G idx` be pairwise disjoint finite groups of sites
("rectangles") of at
most `b²` sites, and `M_idx = max_{k ∈ G idx} Y k` (`0` for an empty group). Then the expected
supremum, over weakly
increasing chains of distinct indices in `[-I, I] × [-J, J]`, of the sum of the maxima is at most
the collection bound
for the square of radius `S b (4(I+2J)+1)` (the target squares lie in it).
Combination of `thin_square_embedding` (the injection `e` of the groups into their assigned squares,
with the chain
property and the box bound) and `iid_extension` (an extension of the probability space with an iid
field `Y'` equal to `Y` at the
images, of the same law as `Y`, so that the collection assumption, a statement about the law of an
iid field, transfers to `Y'`). The sum of
the group maxima along a weakly increasing chain of indices is at most the sum of the maxima of `Y'`
over the corresponding squares, and a site
attaining each square maximum gives a list with index increments `≥ 2` in both coordinates inside
the square of radius
`S b (4(I+2J)+1)`, hence a permitted chain for the collection assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Rectangle maxima along weakly increasing chains are dominated by the collection estimate (Part
V, Section 6.2).
-/
theorem thin_square_comparison.{v} (S C₀ C₁ : ℝ) (hS : 0 < S) (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (b : ℕ) (hb : 1 ≤ b) :
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : ℤ × ℤ → Ω → ℝ≥0), (∀ k, Measurable (Y k)) → iIndepFun Y P →
      (∀ k k', IdentDistrib (Y k) (Y k') P P) →
      ∀ c : Fin 2 → ℝ,
      (∀ (x : Fin 2 → ℝ) (L : ℝ), 1 ≤ L →
        ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
            (_ : l.Pairwise (fun u v => 2 ≤ v.1 - u.1 ∧ 2 ≤ v.2 - u.2) ∧
              ∀ k ∈ l, |c 0 + S * (k.1 : ℝ) - x 0| ≤ L ∧ |c 1 + S * (k.2 : ℝ) - x 1| ≤ L),
            (l.map fun k => (Y k ω : ℝ≥0∞)).sum ∂P ≤ ENNReal.ofReal (C₀ * L + C₁)) →
      ∀ G : ℤ × ℤ → Set (ℤ × ℤ), (Pairwise fun idx idx' => Disjoint (G idx) (G idx')) →
      (∀ idx, (G idx).Finite ∧ (G idx).ncard ≤ b ^ 2) →
      ∀ I J : ℕ,
        ∫⁻ ω, ⨆ (ch : List (ℤ × ℤ))
            (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
              ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
            (ch.map fun idx => ⨆ k ∈ G idx, (Y k ω : ℝ≥0∞)).sum ∂P ≤
          ENNReal.ofReal (C₀ * (1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) := by
  intro Ω _ P _ Y hYm hind hid c hcoll G hG hfin I J
  classical
  obtain ⟨e, he_inj, -, he_chain, he_bd⟩ := thin_square_embedding b hb G hG hfin
  obtain ⟨Ω', _, P', _, π, Y', hπ, hmapπ, hY'm, -, -, hY'e, hlaw⟩ :=
    iid_extension (⋃ idx, G idx) e he_inj Ω P Y hYm hind hid
  have hL : 1 ≤ 1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1) := by
    have : 0 ≤ S * b * (4 * ((I : ℝ) + 2 * J) + 1) := by positivity
    linarith
  calc ∫⁻ ω, ⨆ (ch : List (ℤ × ℤ))
            (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
              ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
            (ch.map fun idx => ⨆ k ∈ G idx, (Y k ω : ℝ≥0∞)).sum ∂P
        = ∫⁻ ω, ⨆ (ch : List (ℤ × ℤ))
            (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
              ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
            (ch.map fun idx => ⨆ k ∈ G idx, (Y k ω : ℝ≥0∞)).sum ∂(P'.map π) := by rw [hmapπ]
    _ ≤ ∫⁻ ω', ⨆ (ch : List (ℤ × ℤ))
            (_ : ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
              ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)),
            (ch.map fun idx => ⨆ k ∈ G idx, (Y k (π ω') : ℝ≥0∞)).sum ∂P' :=
        lintegral_map_le _ hπ.aemeasurable
    _ ≤ ∫⁻ ω', ThinSquareComparisonAux.collect S c c (1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1))
            (fun t => Y' t ω') ∂P' := by
        refine lintegral_mono fun ω' => iSup_le fun ch => iSup_le fun hch => ?_
        exact ThinSquareComparisonAux.sum_maxima_le_collect S hS c b G (fun idx => (hfin idx).1) e
          (fun idx idx' hne h1 h2 => he_chain idx idx' hne h1 h2) he_bd (fun k => Y k (π ω'))
          (fun t => Y' t ω') (fun idx k hk => by
            have := congrFun (hY'e k (Set.mem_iUnion.2 ⟨idx, hk⟩)) ω'
            simpa using this) I J ch hch.1 hch.2.1 hch.2.2
    _ = ∫⁻ ω, ThinSquareComparisonAux.collect S c c (1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1))
            (fun t => Y t ω) ∂P :=
        ThinSquareComparisonAux.lintegral_collect_eq S c c _ P P' Y Y' hYm hY'm hlaw
    _ ≤ ENNReal.ofReal (C₀ * (1 + S * b * (4 * ((I : ℝ) + 2 * J) + 1)) + C₁) := hcoll c _ hL

end AhlbergHoffman.Strict.Improvement
