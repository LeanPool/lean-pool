/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Estimate
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Heights
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The typical-piece estimate follows from the variation bound by pigeonhole. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- k:typ (pl:2737–2742), conditional on the inputs to the crossing variation theorem. -/
theorem crossing_typical_pieces_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_lintegral_iSup_disjoint_prod_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (q : ℕ)
    (A : Fin q → Set (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y))
    (φ : Fin q → (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y) → ℝ → ℝ≥0∞)
    (_hφ : ∀ i π, Antitone (φ i π)),
    Measurable (fun ω => ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ)) ∧
    ∫⁻ ω, ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ) ∂P ≤
      ∏ i, ∫⁻ ω, ⨆ (π : Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : π ∈ A i), φ i π (walkCost ω π.2.2 : ℝ) ∂P)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ s m : ℕ, m₀ ≤ m → 2 ≤ s / m → ∀ (a : ℤ) (cut : ℕ → ℤ), cut 0 = a → cut m = a + s →
      (∀ j < m, (s : ℝ) / (2 * m) ≤ ((cut (j + 1) - cut j : ℤ) : ℝ) ∧
        ((cut (j + 1) - cut j : ℤ) : ℝ) ≤ 2 * s / m) →
      ∀ (h : ℝ) (G : Set (Edge 1)),
      let E := {ω : Config 1 | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), π.IsPath ∧
          IsStripWalk a (a + s) π ∧ (∀ d ∈ π.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ G) ∧
          x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleW μ s t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * scaleR μ s t ∧
          2 * ((Finset.range m).filter fun j =>
            |lineOffset t 0 (π.getVert (firstHitIndex π (cut (j + 1))) -
                π.getVert (firstHitIndex π (cut j)))| ≤ B * scaleW μ (s / m : ℕ) t ∧
            -(B * scaleR μ (s / m : ℕ) t) ≤
              segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
                tangentLine μ t (deriv (slopeCost μ) t)
                  (π.getVert (firstHitIndex π (cut (j + 1))) -
                    π.getVert (firstHitIndex π (cut j)))).card < m}
      (∀ ω ω' : Config 1, (∀ e ∈ G, ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) ∧
      P E ≤ ENNReal.ofReal (C * Real.exp (-(c * m))) := by
  classical
  obtain ⟨B₀, c, C, hB₀, hc, hC, m₀, hvar⟩ :=
    crossing_variation_of_useful_of_inputs h_allwalk_reducedCost_lower_of_useful
      h_lintegral_iSup_disjoint_prod_le h_scaleR_growth F hU P hP μ hμ
  refine ⟨2 * B₀ + 1, c, C, by positivity, hc, hC, m₀, ?_⟩
  intro t ht s m hm hl a cut hcut₀ hcutm hcut h G E
  constructor
  · intro ω ω' he
    have hlocal (ω₁ ω₂ : Config 1) (he' : ∀ e ∈ G, ω₁ e = ω₂ e) (hw : ω₁ ∈ E) :
        ω₂ ∈ E := by
      obtain ⟨x, y, π, hp, hs, hG, hx, hy, hx₀, hπ, hb⟩ := hw
      refine ⟨x, y, π, hp, hs, hG, hx, hy, hx₀, ?_, ?_⟩
      · rwa [← variation_reducedCost_congr μ t _ π hG he']
      · simpa only [variation_segmentCost_congr π hG he'] using hb
    exact ⟨hlocal ω ω' he, hlocal ω' ω (fun e he' => (he e he').symm)⟩
  · refine (measure_mono ?_).trans (hvar t ht s m hm hl a cut hcut₀ hcutm hcut h G).2
    intro ω hω
    obtain ⟨x, y, π, hp, hs, hG, hx, hy, hstart, hred, hbad⟩ := hω
    refine ⟨x, y, π, hp, hs, hG, hx, hy, hstart, hred, ?_⟩
    have hl₀ : (0 : ℝ) < (s / m : ℕ) := by exact_mod_cast (show 0 < s / m by omega)
    have hq := (FPPLattice.Provider.scaleR_spec μ hl₀ t).1
    have hw := scaleW_pos μ hl₀ t
    let z (j : ℕ) := π.getVert (firstHitIndex π (cut j))
    let u (j : ℕ) := lineOffset t h (z j)
    let A (j : ℕ) := segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
      tangentLine μ t (deriv (slopeCost μ) t) (z (j + 1) - z j)
    apply variation_typical_budget u A hq hw hB₀
    simpa only [u, A, z, lineOffset_sub] using hbad

end FPPCurvature
