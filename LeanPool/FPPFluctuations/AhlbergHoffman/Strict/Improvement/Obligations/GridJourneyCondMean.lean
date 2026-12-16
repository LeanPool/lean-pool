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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyDecomposition
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyCondMeanAux

/-!
# The conditional mean of a grid journey (Proposition 7.1, `access:collection`)

Source: Part V, Section 7.1 ("The lines through the sides of these squares form a grid of roads.
Their portions and their
corner records read only inputs outside all central observations. Between two corners with
nondecreasing nominal
coordinates, follow the horizontal and then the vertical grid road, omitting a leg of zero nominal
length. Use the
canonical intersection at each turn. Every leg of positive nominal length has length at least `S`,
so its occurrences
are forward. For such a prescribed journey of total nominal length `d`, its conditional expected
`Q_n` is at most
`(d+6)β`. The journey is independent of the observations, its endpoint occurrences are translates in
law jointly with
the stationary height, and its nonnegative defect is bounded by the deterministic covering periods
of the two legs.
The period count is at most `d+6`. Apply `finite:walk` and `eq:fb-period-identity`. A zero journey
costs zero.").
Setting: the translate `Λ_c = {z : S ∣ z₁ - c₁, S ∣ z₂ - c₂}` of `S ℤ²` and its grid of roads, i.e.
the lines through
the sides `z + [-S/2, S/2]²` of its squares, which are the levels `ξ = c_k + S/2 (mod S)`. The
corners `(i, j)`,
`(i', j')` are grid crossings, `i ≤ i'`, `j ≤ j'` (`gridJourneyExcess`, Core/Access). Grid alignment
(`S ∣ i - c₁ - S/2`,
etc.) is the hypothesis that the roads avoid the central observations: it makes every positive leg a
positive multiple
of `S` (so of nominal length `≥ S`, the paper's condition for forward occurrences) and, by the size
constraint
`100 (r_obs + r₀) < S` (Part V, Section 7.1, with `r₀` as in `boxCharge_locality`), puts the roads
at distance `≥ S/2 - r_obs - 1`
from every observation region, far beyond the dependence radius of the roads. Without alignment the
statement is false (a road
through an observation region has conditional mean not bounded almost surely).
Asserted: `E_y[ (gridJourneyExcess … (mergeWorld I x y)).getD 0 ]`, `I` the union of all central
observation regions of
the translate, is at most `(d + 6) β` for almost every `x`, `d = (i' - i) + (j' - j)`, together with
the integrability of the
journey excess (unconditional and conditional). The value `getD 0` on `none` (a null event for `n`
large, `crossingVertex_spec`)
and the zero journey (`i = i'`, `j = j'`: both legs empty, value `0 ≤ 6β`, by `β ≥ 1`,
`periodMean_nonneg`) are covered.
Assembly of `gridJourney_local` (the journey excess does not read `I`, so `condMean = ∫` and the
conditional
integrability follows from the unconditional one), `gridJourney_measurable`,
`gridJourney_decomposition` (`Q = D₁ + D₂ +
(P(end) - P(start))` with nonnegative leg defects in the covering windows of `(i'-i)+2` and
`(j'-j)+2` periods), `gridCorner_potential_mean`
(the corner potentials are integrable with equal means, so the potential difference has mean `0`)
and `coveringDefect_mean`
(each leg has mean defect `≤ (periods)(β - 1)`); `(d+4)(β-1) ≤ (d+6)β` since `β ≥ 1`
(`periodMean_nonneg`).
Used by `chainBoxExcess_lower`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The conditional mean, given all central observations of the translate, of the raw excess of a
grid journey of
nominal length `d` is at most `(d + 6) β` (Part V, Section 7.1). Uniform over the initial direction
  neighborhoods (Part V, Section 7):
`δ₀` and `r₀₀` precede the geometry. -/
theorem gridJourney_condMean
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs : ℕ, Even S → 100 * (rObs +
    r₀) < S →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ c : ℤ × ℤ,
        ∀ i j i' j' : ℤ,
          (S : ℤ) ∣ i - c.1 - ((S / 2 : ℕ) : ℤ) → (S : ℤ) ∣ i' - c.1 - ((S / 2 : ℕ) : ℤ) →
          (S : ℤ) ∣ j - c.2 - ((S / 2 : ℕ) : ℤ) → (S : ℤ) ∣ j' - c.2 - ((S / 2 : ℕ) : ℤ) →
          i ≤ i' → j ≤ j' →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          Integrable (fun y => (gridJourneyExcess π i j i' j' y).getD 0) (worldLaw P π.U (Bool × ℤ))
          ∧
          ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
            Integrable (fun y => (gridJourneyExcess π i j i' j'
                (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
                  observationRegion g n rObs z') x y)).getD 0) (worldLaw P π.U (Bool × ℤ)) ∧
            condMean P (⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
                observationRegion g n rObs z')
              (fun y => (gridJourneyExcess π i j i' j' y).getD 0) x ≤
              (((i' - i : ℤ) : ℝ) + ((j' - j : ℤ) : ℝ) + 6) * π.value := by
  obtain ⟨δ₀, hδ₀, hloc⟩ := gridJourney_local P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ₀, hδ₀, fun s => ?_⟩
  obtain ⟨r₀₀, hr₀₀⟩ := hloc s
  refine ⟨r₀₀, fun r₀ hr₀ S rObs hS hSr g hgs hnear => ?_⟩
  obtain ⟨q₁, N₁, h₁⟩ := hr₀₀ r₀ hr₀ S rObs hS hSr g hgs hnear
  obtain ⟨q₂, N₂, h₂⟩ := gridJourney_decomposition P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q₃, N₃, h₃⟩ := gridCorner_potential_mean P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨q₁ * q₂ * q₃, N₁ ⊔ N₂ ⊔ N₃, fun n hq hN π c i j i' j' hc1 hc2 hc3 hc4 hii hjj => ?_⟩
  have hq' : ((q₁ * q₂ * q₃ : ℕ+) : ℕ) = (q₁ : ℕ) * q₂ * q₃ := by simp
  rw [hq'] at hq
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) := (Dvd.intro _ rfl |>.mul_right _ |>.trans hq)
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) := (Dvd.intro_left _ rfl |>.mul_right _ |>.trans hq)
  have hq₃ : (q₃ : ℕ) ∣ (n : ℕ) := (Dvd.intro_left _ rfl).trans hq
  have hN₁ : N₁ ≤ n := le_trans (le_trans le_sup_left le_sup_left) hN
  have hN₂ : N₂ ≤ n := le_trans (le_trans le_sup_right le_sup_left) hN
  have hN₃ : N₃ ≤ n := le_trans le_sup_right hN
  have hlocal := h₁ n hq₁ hN₁ π c i j i' j' hc1 hc2 hc3 hc4 hii hjj
  have hdec := h₂ n hq₂ hN₂ π i j i' j' hii hjj
  obtain ⟨hcorner, hmean⟩ := h₃ n hq₃ hN₃ π
  have hmeas := gridJourney_measurable P F hPF p hp hMoment hAtom μ hμ f g n π i j i' j'
  obtain ⟨hint, hle⟩ :=
    GridJourneyCondMeanAux.journey_integral_bound hPF p hp hMoment hAtom hμ π i j i' j' hii hjj
      hmeas hdec (hcorner i' j') (hcorner i j) (hmean i j i' j')
  refine ⟨hint, ?_⟩
  filter_upwards [hlocal] with x hx
  refine ⟨hint.congr ?_, ?_⟩
  · filter_upwards [hx] with y hy
    simp only [hy]
  · unfold condMean
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hle
    filter_upwards [hx] with y hy
    simp only [hy]

end AhlbergHoffman.Strict.Improvement
