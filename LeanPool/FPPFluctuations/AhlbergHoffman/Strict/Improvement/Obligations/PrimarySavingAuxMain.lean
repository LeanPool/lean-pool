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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimarySavingAuxScale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OneCap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMeanAuxMain
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RowPriceSubLink
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostAbsMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PriceDifferenceSmall
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PhasesLocality
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw

/-!
# Helpers for `primarySaving`: the assembly

Source: Part V, Section 9.1. `primarySaving_main` is the statement of `primarySaving`, proved by
choosing the
constants in the paper's order and applying `primarySaving_scale` at each scale.

Order of the constants. `δ₀` is the least of the neighborhoods of `oneCap`, `link_negPart_mean`,
`rowPrice_sub_link`, `crossingCost_abs_mean` and `priceDifference_small`; `C₁` (of
`rowPrice_sub_link`) and `s₀` (of `priceDifference_small`) are uniform
before the cycle. After `q_s` come `Q₀`, `C_X` (`oneCap`), `C` (`link_negPart_mean`) and
`T₀ = max 1 (8 (C_X + C + 2 C₁ + 1))`. Then, for `Q ≥ Q₀` and `ζ ∈ (0, 1]`, `T_min` of `oneCap` (for
`ζ`); for
`T ≥ max T_min T₀` and `J ≥ 1`, the tolerance `δ = min δ' δ₀` with `δ'` of `oneCap`. The scale `(N,
q)` collects those of the
dependencies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PrimarySavingAux

/-- Two scales `(N, q)` combine into one. -/
theorem exists_scale_and {Pr₁ Pr₂ : ℕ+ → Prop}
    (h₁ : ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → Pr₁ n)
    (h₂ : ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → Pr₂ n) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → Pr₁ n ∧ Pr₂ n := by
  obtain ⟨N₁, q₁, H₁⟩ := h₁
  obtain ⟨N₂, q₂, H₂⟩ := h₂
  refine ⟨max N₁ N₂, q₁ * q₂, fun n hn hd => ?_⟩
  rw [PNat.mul_coe] at hd
  exact ⟨H₁ n (le_trans (le_max_left _ _) hn) ((dvd_mul_right _ _).trans hd),
    H₂ n (le_trans (le_max_right _ _) hn) ((dvd_mul_left _ _).trans hd)⟩

/-- A threshold without divisibility is a scale. -/
theorem exists_scale_of_threshold {Pr : ℕ+ → Prop} (h : ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → Pr n) :
    ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → Pr n := by
  obtain ⟨N, H⟩ := h
  exact ⟨N, 1, fun n hn _ => H n hn⟩

/-- The statement of `primarySaving`. -/
theorem primarySaving_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C₁ s₀ : ℝ, 0 ≤ C₁ ∧ 0 < s₀ ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < s₀ → 8000 / (q_s : ℝ) < 1 / 10 →
      ∃ Q₀ T₀ : ℝ, 1 ≤ Q₀ ∧ 1 ≤ T₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, max T_min T₀ ≤ T → ∀ J : ℕ, 1 ≤ J →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
            NearFaceEndpoints δ g →
            ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
              ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤
                B n →
                ∀ (L : ℕ) (j : ℤ),
                  letI := worldMeasurableSpace π.U BlockLabel
                  (∀ a : ℕ, a < q_s →
                    Integrable (fun x => capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g)
                      j x))
                      (worldLaw P π.U BlockLabel)) ∧
                  (1 / (q_s : ℝ)) * ∑ a ∈ Finset.range q_s,
                      ∫ x, capWeight Q T J (crossingCost π L ((a : ℝ) * rowSpacing g) j x)
                        ∂(worldLaw P π.U BlockLabel) ≤ C₁ * (g.s : ℝ) + ζ - 4 / π.value := by
  obtain ⟨δo, hδo, hone⟩ := oneCap P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δl, hδl, hnegS⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δr, hδr, C₁, hC₁, hrowS⟩ := rowPrice_sub_link P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δc, hδc, hccS⟩ := crossingCost_abs_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δp, hδp, s₀, hs₀, hpdS⟩ := priceDifference_small P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨S₀, hlocS⟩ := phasesLocality P F hPF p hp hMoment hAtom μ hμ f
  have hδ₀ : 0 < min δo (min δl (min δr (min δc δp))) :=
    lt_min hδo (lt_min hδl (lt_min hδr (lt_min hδc hδp)))
  refine ⟨min δo (min δl (min δr (min δc δp))), hδ₀, C₁, s₀, hC₁, hs₀, ?_⟩
  intro q_s hq hs₀' hs10
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨Q₀, C_X, hQ₀, hCX, hone2⟩ := hone q_s hq
  obtain ⟨C, hC, hnegC⟩ := hnegS q_s hq
  obtain ⟨C₀, hC₀, hccC⟩ := hccS q_s hq hs10
  refine ⟨Q₀, max 1 (8 * (C_X + C + 2 * C₁ + 1)), hQ₀, le_max_left _ _, ?_⟩
  intro Q hQ ζ hζ hζ1
  obtain ⟨T_min, hTmin, hone3⟩ := hone2 Q hQ ζ hζ
  refine ⟨T_min, hTmin, ?_⟩
  intro T hT J hJ
  have hT1 : T_min ≤ T := (le_max_left _ _).trans hT
  have hT2 : 8 * (C_X + C + 2 * C₁ + 1) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans
    hT
  obtain ⟨δ', hδ', hδ'le, hone4⟩ := hone3 T hT1 J hJ
  refine ⟨min δ' (min δo (min δl (min δr (min δc δp)))), lt_min hδ' hδ₀, min_le_right _ _, ?_⟩
  intro g hg hnear B hB
  have hn_o : NearFaceEndpoints δ' g := hnear.mono (min_le_left _ _)
  have hn_l : NearFaceEndpoints δl g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hn_r : NearFaceEndpoints δr g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hn_c : NearFaceEndpoints δc g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hn_p : NearFaceEndpoints δp g :=
    hnear.mono ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hs : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hs10
  have hsS : (g.s : ℝ) < s₀ := by rw [hg]; exact hs₀'
  have hs0 : 0 < (g.s : ℝ) := by exact_mod_cast g.s_pos
  have hq0' : 0 < q_s := Nat.pos_of_ne_zero hq0
  -- the scales of the dependencies
  have S1 := hone4 g hg hn_o B hB
  have S2 := hnegC g hg hn_l
  have S3 := hrowS q_s hq g hg hs hn_r
  have S4 := hccC g hg hn_c
  have S5 := hpdS q_s hq g hg hsS hs hn_p
  have S6 := hlocS g q_s hq hg
  have S7 := primaryNode_spec P F hPF p hp hMoment hAtom μ hμ f g q_s hq hg
  have S8 := exists_scale_of_threshold (link_lt_top P F hPF p hp hMoment hAtom μ hμ f g)
  obtain ⟨N, q, hNq⟩ := exists_scale_and S1 (exists_scale_and S2 (exists_scale_and S3
    (exists_scale_and S4 (exists_scale_and S5 (exists_scale_and S6 (exists_scale_and S7 S8))))))
  refine ⟨N, q, fun n hn hqn π hπ L j => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hNq n hn hqn
  obtain ⟨-, -, hone1, hone2'⟩ := h₁ π hπ
  obtain ⟨hlinkmeas, hlaw, -⟩ := h₆ π
  have hβ : 0 < π.value := LinkNegPartMeanAux.value_pos P F hPF p hp hMoment hAtom μ hμ f π
  exact primarySaving_scale π L j hq0' (hQ₀.trans hQ) hJ hζ1 hC₁ hCX hC.le hT2 hs hs0 hβ
    (completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary)
    (fun a ha => (h₄ π L a ha j).1)
    (fun a ha u => h₃ π L a ha j u)
    (fun a ha k => h₂ π a ha j k)
    (fun a ha => h₅ π L a ha j)
    (fun a ha k => h₈ π _ j k)
    (fun a ha => (h₇ π L a ha).mono fun x hx => by
      obtain ⟨gj, wj, gj', wj', h1, h2, -⟩ := hx.1 j
      exact ⟨gj, wj, gj', wj', h1, h2⟩)
    hlinkmeas hlaw hone1 hone2'

end AhlbergHoffman.Strict.Improvement.PrimarySavingAux
