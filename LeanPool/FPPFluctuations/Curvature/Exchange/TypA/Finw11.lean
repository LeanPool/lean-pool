/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Main
import LeanPool.FPPFluctuations.Curvature.Marks.Good.Finw11
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Finw11

/-! The mass of the complement of the typical set. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- **Proposition x:typical, the mass of `𝒰ᶜ`** (pl:5036–5045). With the choices of pl:5000–5004
(`δ_* = 1/200`; `Z` by x:freq; `D₁` by l:center; the polylog of m:close; `ξ, ξ'` by m:good at
`τ = 1/16, b/10`; `h` small by m:window; `η` small; `B` large by x:protect), for every family of
changes given by y:main, `𝔪(𝒰ᶜ) ≤ C n^{−c_U}`.
Schedule (AUD-P4c P8, P9, P13): the test constants `c₁, u_*` and the threshold `C_ε₀(ε)` are those
  of
G1a X7 (`intervalZ_tail_and_freq`); `ε₀, λ₀, h₁, B₀bar` cover the thresholds of `marks_good`,
`marks_window` (at the encounter exponent of `marks_good`, AUD-P4d P2), `center_holdsWOP_uniform`
(CG-CENTERU: `ζ = h₀/100` after the test thresholds, AUD-P4d P1) and `mass_bound_of_useful`; no
hypothesis is bundled. -/
theorem typical_mass_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 / 10000 ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ →
    ∃ B₀bar : ℝ, 0 < B₀bar ∧ ∀ B₀ : ℝ, B₀bar ≤ B₀ →
    ∃ Z : ℝ, 1 ≤ Z ∧ ∃ Cpl Bpl D₁ : ℝ, 0 < Cpl ∧ 0 < Bpl ∧ 1 ≤ D₁ ∧
    ∀ D₀ D : ℝ, D₁ ≤ D₀ → D₀ + 2 ≤ D → ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 / 4 →
    ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ 1 ∧ ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, 0 < h → h ≤ hbar → h < 1 / 16 →
    ∃ η : ℝ, 0 < η ∧ ∀ (pstar : ℝ) (CT : ℝ≥0∞), 0 < pstar → CT ≠ ⊤ → ∃ B₁ : ℕ, 1 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B →
    ∃ cU C : ℝ, 0 < cU ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀
    pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ (Test : Site → Site → ℕ → Set PairSample)
        (T : (o ō : Site) → (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
          (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
        (E : Site → Site → ℕ → Set (PairSample × Fresh)) (Sstar : ℕ → ℝ),
        (∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∀ ō ∈ siteSet h₀ (k ^ 20) (k ^
        19) (respShift μ k t) (respLayers (h₀ / 100) k),
          ∀ r ∈ markRadii h₀ k, IsMatchChange F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
            ξ ξ' b h η pstar CT (Sstar r) r o ō (Test o ō r) (T o ō r) (E o ō r)) →
        exchangeMass F μ t k h₀ B₀ pr (fun o ō => (TypicalSet F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z
        Cpl Bpl D₁ D₀ D ξ ξ' b h B pstar o ō (Test o ō) (T o ō))ᶜ.indicator 1) ≤
          ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-cU)) := by
  exact typical_mass_of_useful_of_inputs
    (h_marks_good := @marks_good)
    (h_marks_window := @marks_window)
    (h_mass_bound_of_useful := @mass_bound_of_useful)
    F hU P hP μ hμ

end FPPCurvature
