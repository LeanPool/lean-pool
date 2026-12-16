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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAuxMain

/-!
# Locality of a link (hypothesis of Lemma 6.4)

Source: Part V, Section 8.1 ("In the `(v,B)` coordinates `(u, y)`, the physical band of link `(j,k)`
runs from `u = jd + O(1)` to
`u = (j+1)d + O(1)` at height `kσ + O(1)`. Each wall window and its price read inputs at bounded
distance from its corresponding end
of this band, by preparation, `(found:eq-gauge-formula)` and interpolation. Thus one fixed square
about `(jd, kσ)` contains all the
spatial inputs, including private coordinates, of every bounded function of this link. The common
deterministic mean in a price
adds no random input. These are the locality and period-mean hypotheses of Lemma
`probability:rows`."). This is the locality
hypothesis of `row_concentration` for the observations `W_{j,k} = w(X_{j,k}/β)`; the period-mean
hypothesis is
`phasesLocality` (part (a), with `gcd(8000, q_s) = 1`).
Form: there is a fixed `R₀` (scaled `(u,y)` units, the same for every scale `n`, pair, phase `aσ`,
column `j` and row `k`) such that
the link does not change when the inputs located outside the square `{|u - jd| ≤ R₀, |y - kσ| ≤ R₀}`
are replaced by independent
copies: `link (mergeWorld I x y) = link x` for almost every `x` and almost every `y` (the
exceptional sets are the worlds in
which the walls do not track their nominal lines; the merged world has the world law again). Inputs
are located as in
`Core/Conditioning.lean` (edge weights at the midpoint, private coordinates at their field location,
scaled by `1/n`).
`δ₀` and then `R₀` are chosen before `q_s` and the geometry: the radius is uniform in `s` and over
the initial direction
neighborhoods (the link inputs lie within `O(1)` of the band in `(A,B)` units: crossing band
`s/50`, abscissa window `[j - s/(20d), j + 1 + s/(20d)]`, gauge windows of radius `40`), since its
consumers `endTail` and the
block-walk locality rows fix their radii before `s` (Part V, Sections 9.2 and 9.5).
Uses `prepare_law`, the locality clause of `AdmissibleRoad`, `markedGauge_independent_of_length`
(the gauge
window), `gauge_interpolation`, `link_lt_top` (for the structure of the minimization),
`copyWindow_local`
(copy records) and the gauge locality of `costBounds` (`windowQuantities_local`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The signed link depends only on the inputs in a fixed square about `(jd, kσ)` (Part V, Section
8.1).
-/
theorem link_locality
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ g : RoadGeometry f,
      (g.s : ℝ) = 8000 / (q_s : ℝ) →
      NearFaceEndpoints δ₀ g →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        ∀ a : ℕ, a < q_s → ∀ j k : ℤ,
          letI := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
            link π ((a : ℝ) * rowSpacing g) j k
                (mergeWorld
                  {pt : Plane | |uyCoord g ((1 / (n : ℝ)) • pt) 0 - (j : ℝ) * (1 - (g.s : ℝ) ^ 2)|
                    ≤ R₀ ∧
                    |uyCoord g ((1 / (n : ℝ)) • pt) 1 - rowHeight g k| ≤ R₀} x y) =
              link π ((a : ℝ) * rowSpacing g) j k x := by
  refine ⟨1, one_pos, 100, by norm_num, ?_⟩
  intro q_s _ g _ _
  obtain ⟨m, hm⟩ := exists_nat_ge
    (max (latticeConstant g) (4 * ‖(LinkLtTopAux.coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖))
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, 1, ?_⟩
  intro n hn _ π a _ j k
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by
    have h : m + 1 ≤ (n : ℕ) := hn
    exact_mod_cast h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hK : latticeConstant g ≤ (n : ℝ) := (le_max_left _ _).trans (hm.trans (by linarith))
  have hr : LinkLocalityAux.roundErr g n ≤ 1 / 2 := by
    unfold LinkLocalityAux.roundErr
    rw [div_le_iff₀ hnpos]
    have h4 := (le_max_right _ _).trans (hm.trans (by linarith : (m : ℝ) ≤ n))
    linarith
  exact LinkLocalityAux.link_locality_core P F hPF p hp hMoment hAtom μ hμ f g n hK hr π
    ((a : ℝ) * rowSpacing g) j k

end AhlbergHoffman.Strict.Improvement
