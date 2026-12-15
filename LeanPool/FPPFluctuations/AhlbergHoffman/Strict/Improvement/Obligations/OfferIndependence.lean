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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferCostLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAuxMain

/-!
# Independence of the alternative cost and interior crossings

Source: Part V, Section 9.3 and (9.8). For the deterministic cut pair `(t, u') = pairEnds L m c` let
`I°(t, u')` be the indices
`i ∈ [t, u')` at distance greater than `R = 4 L` from both ends, i.e. `t + R < i < u' - R`
(`Finset.Ioo`). At each fixed phase
`φ = a σ` the alternative cost `U(t, u') = offerCost` is independent of the family `(Z_i)_{i ∈ I°(t,
u')}` (`crossingCost`).
Proof (Part V, Section 9.3 and (9.8)): `Z_i` reads only inputs with `|ξ₁ - i| ≤ L` and the primary
band `|ξ₂| ≤ 3 s/5`; for `i ∈ I°` neither end window
of the alternative is present (`ξ₁ - l ≥ R - L - 1`) and `s ξ₁ - f_t(ξ₁) = s (3(ξ₁ - l)/4 - 1/4) > s
+ 3 s/5`, so the retained strip
`|y - f_t(ξ₁)| ≤ s` of the alternative misses the primary band: the physical inputs read by `U` are
disjoint from those of the `Z_i`;
the alternative's fresh weights, its wall arrays and completion weights are independent of the
primary ones, and it reads the
shared private array of `G` and the primary records at `c_t, c_{u'}` only near the two ends
(`longRoad_offer_agree`, `completionWorld_law`, `crossingCost_abs_mean`, `crossingCost_local`,
`offerCost_local`, `worldLaw_indep_disjoint`, `worldLaw_coordinates`, `link_measurable`,
`copyQuantities_measurable`, and
the rebased indices of the corrected `offerPrice`); product structure of `worldLaw`.
Measurability of `U` and `Z_i` is included (independence of non-measurable functions is not
meaningful).
The primary `G`-indices `g_t, g_{u'}` depend on the whole primary walk of `G` between level `0` and
the ends, hence on
inputs read by the `Z_i`, `i ∈ I°`; with the rebased indices (`longShift`) `U` is a function of
inputs near the two ends and of the alternative's own inputs.
Locality follows from the following facts: `Z_i` depends only on the inputs located in `{|ξ₁ - i| ≤
L}` (`crossingCost_local`) and on no input of a completion `offer m c`; `U` is label-aware local
(`offerCost_local`: the primary inputs in the two end windows, the physical weights on the retained
edges,
the alternative's own labels). Independence: the physical weights read by `Z_i` (`E_prim` within
`W_i`) and by `U` (`E_off`) are disjoint edge sets (the end windows miss `W_i` for `i ∈ I°`; the
strip lies below the band), the primary-labeled inputs read are in `W_i` resp. the end windows
(disjoint) and `U`'s
alternative-labeled inputs are not read by `Z_i`; the coordinates of the world are mutually
independent under `worldLaw`. NOTE: `worldLaw_indep_disjoint` is stated for functions local in
pairwise disjoint LOCATION regions, which
does not apply directly here (the strip crosses the windows `W_i` at other labels), so the
independence is taken from the coordinate-set version `worldLaw_coordinates`: apply its part (b) to
the two functions `U` and `x ↦ (Z_i x)_i`, with the disjoint coordinate sets read by `U` (the
retained edges `E_off`, the primary-label inputs in the end windows, the labels `offer m' c'`) and
by `(Z_i)` (the primary band edges and the primary-label inputs in `⋃_i W_i`); the latter function
is invariant under the mixing on `⋃_i A_i` by part (d) (enlargement); `IndepFun` follows from
`iIndepFun` over two indices. Measurability of `U` and `Z_i`: `link_measurable`,
`copyQuantities_measurable`, `crossingCost_abs_mean` (measurability conjunct).
Uses: `longRoad_offer_agree`, `completionWorld_law`, `crossingCost_abs_mean`, `crossingCost_local`,
`offerCost_local`, `worldLaw_indep_disjoint`, `worldLaw_coordinates`, `link_measurable`,
`copyQuantities_measurable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- At a fixed phase `U(t, u')` is independent of `(Z_i)` for `i` at distance more than `R` from
both ends (Part V, Section 9.3 and (9.8)). Uniform over the initial direction neighborhoods (Part V,
Sections 9.2 and 9.3).
-/
theorem offerIndependence
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) → (g.s : ℝ) < 1 / 10 →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
        ∀ (m : ℤ) (c : Fin 4),
          letI := worldMeasurableSpace π.U BlockLabel
          Measurable (offerCost π L ((a : ℝ) * rowSpacing g) m c) ∧
          (∀ i : ℤ, Measurable (crossingCost π L ((a : ℝ) * rowSpacing g) i)) ∧
          IndepFun (offerCost π L ((a : ℝ) * rowSpacing g) m c)
            (fun (x : World π.U BlockLabel)
              (i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L))) =>
                crossingCost π L ((a : ℝ) * rowSpacing g) (i : ℤ) x)
            (worldLaw P π.U BlockLabel) := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hZloc⟩ := crossingCost_local P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, hL₂, hUloc⟩ := offerCost_local P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL q_s hq1 g hg hs hnear
  have hLa : L₁ ≤ L := (le_max_left _ _).trans hL
  have hLb : L₂ ≤ L := (le_max_right _ _).trans hL
  have hq8 : 8000 / (q_s : ℝ) < 1 / 10 := by rw [← hg]; exact hs
  obtain ⟨N₁, q₁, h₁⟩ := hZloc L hLa q_s hq1 hq8 g hg (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, q₂, h₂⟩ := hUloc L hLb q_s hq1 hq8 g hg (hnear.mono (min_le_right _ _))
  refine ⟨max N₁ N₂, q₁ * q₂, ?_⟩
  intro n hn hqn π a ha m c
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hqn' : (q₁ : ℕ) * (q₂ : ℕ) ∣ (n : ℕ) := by simpa [PNat.mul_coe] using hqn
  have hqn1 : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hqn'
  have hqn2 : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hqn'
  have hL10 : 10 ≤ L := hL₁.trans hLa
  refine ⟨OfferIndependenceAux.measurable_offerCost hPF π L _ m c,
    fun i => OfferIndependenceAux.measurable_crossingCost hPF π L _ i, ?_⟩
  refine OfferIndependenceAux.independence_main P F hPF π hL10 _ m c
    (fun i => h₁ n hn1 hqn1 π a ha i _ rfl) ?_
  exact h₂ n hn2 hqn2 π a ha m c _ rfl

end AhlbergHoffman.Strict.Improvement
