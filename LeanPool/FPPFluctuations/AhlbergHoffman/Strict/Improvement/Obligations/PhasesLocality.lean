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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslate
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkIndependentColumns

/-!
# Locality and independence at a fixed phase

Source: Part V, Section 5 (phase cycle (5.1), Part V, (5.1); statement Part V, Lemma 5.1 and Section
5; proof Part V, Section 5). For
`s = 8000 / q_s` with `q_s ≡ 1 (mod 8000)` (so `σ = rowSpacing g = 1/q_s`), phases `φ = a σ` and
rows `kσ`:
(a) the law of the signed link `X_{j,k}` of walls `j, j+1` at phase `φ = aσ` equals the law of the
link at column zero,
phase zero and row `(k - 8000 j - a) mod q_s` (the index `k - 8000 j - q_s φ mod q_s` of the paper);
(b) the links of the columns in one residue class of spacing `S₀` (a fixed constant, independent of
`q_s`, of the
geometry and of `n`) are independent. More precisely: the observations are the functions of the link
(all
bounded Borel functions of `X_{j,k}`, hence their means are determined by the laws); the paper's
"defined by translation
of a rule" for observations other than functions of `link` has no counterpart in the Core.
Divisibility of `n` and `n ≥ N` are the paper's "n divisible enough" (Part V, Section 5).
The theorem combines three results (take `S₀` from (b), `N` as the maximum and `q` as the product of
the two
thresholds): part (0) `link_measurable`, part (a) `link_law_translate` (which uses
`worldTranslate_measurePreserving`, `markedGauge_translate`,
`worldLaw_map_restrict`, `anchorMeans`), part (b) `link_independent_columns` (which uses
`windowQuantities_local`, `copyWindow_local` and
`worldLaw_indep_disjoint`). Uses: `link_measurable`, `link_law_translate`,
`link_independent_columns`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The law of the link at phase `a/q_s`, column `j`, row `k` is the law at phase zero, column zero,
row
`(k - 8000 j - a) mod q_s`, and links of columns in a residue class of fixed spacing are
  independent (Part V, Lemma 5.1 and Section 5). -/
theorem phasesLocality
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ S₀ : ℕ+, ∀ (g : RoadGeometry f) (q_s : ℕ), q_s % 8000 = 1 → (g.s : ℝ) = 8000 / (q_s : ℝ) →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        letI := worldMeasurableSpace π.U (Bool × ℤ)
        (∀ (φ : ℝ) (j k : ℤ), Measurable (link π φ j k)) ∧
        (∀ a j k : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          (worldLaw P π.U (Bool × ℤ)).map (link π ((a : ℝ) * rowSpacing g) j k) =
            (worldLaw P π.U (Bool × ℤ)).map (link π 0 0 ((k - 8000 * j - a) % (q_s : ℤ)))) ∧
        (∀ a k r : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          iIndepFun (fun (t : ℤ) (x : World π.U (Bool × ℤ)) =>
            link π ((a : ℝ) * rowSpacing g) (r + (S₀ : ℤ) * t) k x) (worldLaw P π.U (Bool × ℤ))) :=
            by
  obtain ⟨S₀, hS₀⟩ := link_independent_columns P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨S₀, fun g q_s hq hs => ?_⟩
  obtain ⟨N₁, q₁, h₁⟩ := link_law_translate P F hPF p hp hMoment hAtom μ hμ f g q_s hq hs
  obtain ⟨N₂, q₂, h₂⟩ := hS₀ g q_s hq hs
  refine ⟨max N₁ N₂, q₁ * q₂, fun n hN hdvd π => ?_⟩
  have hdvd₁ : (q₁ : ℕ) ∣ (n : ℕ) := (Dvd.intro _ rfl).trans (by simpa using hdvd)
  have hdvd₂ : (q₂ : ℕ) ∣ (n : ℕ) := (Dvd.intro_left _ rfl).trans (by simpa using hdvd)
  exact ⟨fun φ j k => link_measurable P F hPF p hp hMoment hAtom μ hμ f g n π φ j k,
    h₁ n (le_trans (le_max_left _ _) hN) hdvd₁ π, h₂ n (le_trans (le_max_right _ _) hN) hdvd₂ π⟩

end AhlbergHoffman.Strict.Improvement
