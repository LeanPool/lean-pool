/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadWalkAgree
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadExcessAgree
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadGaugeAgree

/-!
# `G` near the two ends in the alternative completion (Part V, Section 9.3)

Source: Part V, Section 9.3 ("Use `G`'s original private array for its prepared longitudinal rule in
this completion.
Within two nominal units of `t` or `u'`, all physical inputs to `G` and its gauges are in the
retained end window and its
own strip. They agree there with the primary completion, which retains that strip. The other inputs
to `G` are its same
private coordinates. Thus its paths, occurrence parameters and own gauges agree in these end
neighborhoods. For the
gauges this follows by using the same product integral in (found:eq-gauge-formula) and then
(found:eq-interpolation).").

Note on `longShift` (in `Core/Block.lean`, used by `offerPrice`). The walk of `G` in the alternative
completion `xO` is NOT the primary walk: away from the end windows `G` reads the fresh weights of
the alternative
completion, so the two walks agree only locally, and the integer occurrence labels (normalized at
nominal level `0`,
Part V, Definition 3.2) of the same local occurrence differ by an index shift that depends on the
whole walk between level `0` and the end.
Hence the primary index `gt` of `c_t` cannot be used as such on the walk of `G` in `xO`;
`offerPrice` adds `longShift`.
What is true, and is stated here, is the agreement up to the index shift
`δ_e = copyCut G xO (e - 1) - copyCut G xP (e - 1)` (the difference of the occurrence coordinates of
the first hit of
nominal level `e - 1`, `e ∈ {t, u'}`, an integer by the agreement): for every occurrence coordinate
`u` of the primary walk
with nominal level within two units of `e`, the clock, the position `walkPoint`, the own gauge
`gaugeAt` and the forward
excesses between such occurrences coincide at `u` (primary) and `u + δ_e` (alternative). This is
exactly what the corrected
`offerPrice` uses (the primary occurrence `g_t` is read as the coordinate `g_t + δ_t` on `G` in
`xO`).

Assembly. The conjunction of the three parts: the clock and the position `walkPoint`:
`longRoad_walk_agree`; the forward excess:
`longRoad_excess_agree`; the gauge: `longRoad_gauge_agree`. Take `δ₀` the minimum and `L₀` the
maximum of the three, `N` the maximum (all are monotone in
`δ₀` and `L`: a smaller direction neighborhood and a larger window only help). `L` large: the gauge
windows have radius `40` in `(A,B)` coordinates, the road locality radius is `10`, the end windows
have half-width `L`;
`L₀` (before the geometry, uniform on the direction neighborhood `δ₀`) is "`L` large enough for the
longitudinal input bounds" of Part V, Section 9.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Near the two ends, the walk, clock, position, gauge and forward excess of `G` in the alternative
completion agree
with the primary ones after the index shift `δ_e` (Part V, Section 9.3). Uniform over the initial
  direction neighborhoods (Part V, Sections 9.2 and 9.3). -/
theorem longRoad_offer_agree
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ g : RoadGeometry f,
      NearFaceEndpoints δ₀ g →
      ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ (m : ℤ) (c : Fin 4),
        letI := worldMeasurableSpace π.U BlockLabel
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
          ∀ e ∈ ({(pairEnds L m c).1, (pairEnds L m c).2} : Set ℤ),
            ∀ u : ℝ,
              (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u →
              (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2 →
              (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
                  (u + longShift π L (.offer m c) e x) =
                (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ∧
              walkPoint (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
                  (u + longShift π L (.offer m c) e x) =
                walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u ∧
              gaugeAt π (longRoad g n) (completionWorld π L (.offer m c) x)
                  (u + longShift π L (.offer m c) e x) =
                gaugeAt π (longRoad g n) (completionWorld π L .primary x) u ∧
              ∀ u' : ℝ, u ≤ u' →
                (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u' ≤ (e : ℝ) +
                    2 →
                forwardExcess f.h n (completionWorld π L (.offer m c) x).1
                    (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
                    (u + longShift π L (.offer m c) e x)
                    (u' + longShift π L (.offer m c) e x) =
                  forwardExcess f.h n (completionWorld π L .primary x).1
                    (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u u' := by
  obtain ⟨δ₁, hδ₁, L₁, h₁⟩ := longRoad_walk_agree P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₂, hδ₂, L₂, h₂⟩ := longRoad_excess_agree P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δ₃, hδ₃, L₃, h₃⟩ := longRoad_gauge_agree P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), max L₁ (max L₂ L₃),
    fun L hL g hg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := h₁ L (le_trans (le_max_left _ _) hL) g (hg.mono (min_le_left _ _))
  obtain ⟨N₂, hN₂⟩ := h₂ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) g
    (hg.mono (le_trans (min_le_right _ _) (min_le_left _ _)))
  obtain ⟨N₃, hN₃⟩ := h₃ L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) g
    (hg.mono (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨max N₁ (max N₂ N₃), fun n hn π m c => ?_⟩
  have hw := hN₁ n (le_trans (le_max_left _ _) hn) π m c
  have hx := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) π m c
  have hg' := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) π m c
  filter_upwards [hw, hx, hg'] with x hwx hxx hgx e he u hu1 hu2
  exact ⟨(hwx e he u hu1 hu2).1, (hwx e he u hu1 hu2).2, hgx e he u hu1 hu2,
    fun u' huu' hu' => hxx e he u hu1 hu2 u' huu' hu'⟩

end AhlbergHoffman.Strict.Improvement
