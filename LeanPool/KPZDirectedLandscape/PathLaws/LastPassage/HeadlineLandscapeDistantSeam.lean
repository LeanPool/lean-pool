/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeGlobalParabolicBound
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Headline landscape distant seam -/

@[expose] public section

open Filter MeasureTheory

namespace PathLaws.DL

local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)

/-- DOV `C:infty-blowup` and `L:metric-strong`: a uniform box tail gives the
simultaneous distant-seam upper bound almost surely. -/
theorem continuumLandscape_ae_distant_seam_of_box
    (ν : ProbabilityMeasure Field)
    (hbox : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ b : ℝ, 2 ≤ b → ∃ H : Field → ℝ, Measurable H ∧ (∀ g, 0 ≤ H g) ∧
        (∀ m : ℝ, 0 < m → ν.toMeasure.real {g | m < H g} ≤
          A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
        (∀ᵐ g ∂ν.toMeasure, ∀ p : X, ‖p.val‖ ≤ b →
          let d := p.val 3 - p.val 2
          |g p + (p.val 0 - p.val 1)^2 / d| ≤ H g * d ^ ((1 : ℝ) / 3) *
            (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3))) :
    ∀ᵐ g ∂ν.toMeasure, ∀ (R a b A : ℝ), ∃ Z : ℝ,
      ∀ (x z t u : ℝ), |x| ≤ R → Z ≤ |z| → a ≤ t → u ≤ b →
      ∀ htu : t < u, g ⟨![x,z,t,u],htu⟩ ≤ A ∧ g ⟨![z,x,t,u],htu⟩ ≤ A := by
  obtain ⟨A₀, a₀, hA₀, ha₀, hbox₀⟩ := hbox
  obtain ⟨c, δ, hc, hδ, hglobal⟩ :=
    continuum_landscape_global_parabolic_bound A₀ a₀ hA₀ ha₀
  have hidentity := hglobal ν.toMeasure (fun g : Field => g) hbox₀
  obtain ⟨C, hCmeas, hCnonneg, hCtail, hCglobal⟩ := hidentity
  filter_upwards [hCglobal] with g hg
  intro R a b A
  exact continuum_landscape_global_parabolic_bound_distant_seam g (C g)
    (hCnonneg g) (hg) R a b A

end PathLaws.DL
