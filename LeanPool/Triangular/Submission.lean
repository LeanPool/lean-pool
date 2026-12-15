/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Triangular.Auto.TriangularHT
public import LeanPool.Triangular.Theorems
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open MeasureTheory Triangular.Auto
open scoped ENNReal

public theorem problem_triangular_ht_bound :
    ∃ (C : ℝ),
      ∀ (F₀ F₁ F₂ : SchwartzMap (ℝ × ℝ) ℂ),
        ‖Triangular.T (⇑F₀ : ℝ × ℝ → ℂ) (⇑F₁ : ℝ × ℝ → ℂ) (⇑F₂ : ℝ × ℝ → ℂ)‖ₑ ≤
          ENNReal.ofReal C *
                @MeasureTheory.eLpNorm (ℝ × ℝ) ℂ _ _ Prod.instMeasurableSpace
                  (⇑F₀ : ℝ × ℝ → ℂ) 3 MeasureTheory.MeasureSpace.volume *
              @MeasureTheory.eLpNorm (ℝ × ℝ) ℂ _ _ Prod.instMeasurableSpace
                (⇑F₁ : ℝ × ℝ → ℂ) 3 MeasureTheory.MeasureSpace.volume *
            @MeasureTheory.eLpNorm (ℝ × ℝ) ℂ _ _ Prod.instMeasurableSpace (⇑F₂ : ℝ × ℝ → ℂ)
              3 MeasureTheory.MeasureSpace.volume :=
  _root_.Triangular.triangular_ht_bound

public theorem problem_tendsto_truncatedForm :
    ∀ (F₀ F₁ F₂ : SchwartzMap (ℝ × ℝ) ℂ),
      Filter.Tendsto
        (Triangular.truncatedForm (⇑F₀ : ℝ × ℝ → ℂ) (⇑F₁ : ℝ × ℝ → ℂ) (⇑F₂ : ℝ × ℝ → ℂ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Triangular.T (⇑F₀ : ℝ × ℝ → ℂ) (⇑F₁ : ℝ × ℝ → ℂ) (⇑F₂ : ℝ × ℝ → ℂ))) :=
  _root_.Triangular.Auto.tendsto_truncatedForm

public theorem problem_triangularHilbert_unique_extension :
    letI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ T : TriangularL3 →L[ℂ] TriangularL3 →L[ℂ] TriangularL3 →L[ℂ] ℂ,
      (∀ F₀ F₁ F₂ : SchwartzMap (ℝ × ℝ) ℂ,
        T (F₀.toLp 3) (F₁.toLp 3) (F₂.toLp 3) = triangularHilbert F₀ F₁ F₂) ∧
      (∀ f₀ f₁ f₂, ‖T f₀ f₁ f₂‖ ≤ triangularBoundConstant * ‖f₀‖ * ‖f₁‖ * ‖f₂‖) ∧
      ∀ S : TriangularL3 →L[ℂ] TriangularL3 →L[ℂ] TriangularL3 →L[ℂ] ℂ,
        (∀ F₀ F₁ F₂ : SchwartzMap (ℝ × ℝ) ℂ,
          S (F₀.toLp 3) (F₁.toLp 3) (F₂.toLp 3) = triangularHilbert F₀ F₁ F₂) → S = T :=
  _root_.Triangular.Auto.triangularHilbert_unique_extension
