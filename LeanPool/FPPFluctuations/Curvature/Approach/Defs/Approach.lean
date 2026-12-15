/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Value

/-! The approach and forced-intersection events, and the band tests. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The box `B_z = {v : u ≤ v₁ ≤ u + r, |P_z(v)| ≤ 4 W_r}` at `z = (κL, y)`, `r = ρL` (e:box,
pl:3818–3821), `P_z(v) = P(v − z)`. -/
def approachBox (μ : PtNorm 1) (t : ℝ) (L ρ : ℕ) (κ y : ℤ) : Set (Vertex 1) :=
  {v | κ * L ≤ v.1 ∧ v.1 ≤ (κ + ρ) * L ∧
    |lineOffset t 0 (v - cutSite L κ y)| ≤ 4 * scaleW μ (ρ * L) t}

/-- The edges of the box `B_z` (layers `[κ, κ + ρ)`, both endpoints in `B_z`). -/
def approachBoxEdges (μ : PtNorm 1) (t : ℝ) (L ρ : ℕ) (κ y : ℤ) : Set (Edge 1) :=
  regionEdges L κ (κ + ρ) (approachBox μ t L ρ κ y)

/-- The event `E_z(C₀)` (pl:3824–3829) for the two problems `J = 0, 1` with prices `f J, g J`
on the faces `i₀, i₁`, at `z = (κL, y)` and `r = ρL`. Item 3: the sites of `B_z` are taken in their
layer copies (`v` in the closed layer `l`); the connections from `a_J` end in a layer `≤ l` and the
connections to `b_J` start in a layer `≥ l`. -/
def approachEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (ρ : ℕ) (C₀ : ℝ) (κ y : ℤ) : Set (Config 1) :=
  {ω | ∃ (a b : Fin 2 → ℤ)
      (π : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i₁ (b J))),
    (∀ J, IsLayeredWalk L i₀ i₁ (π J) ∧
      pricedCost μ t L i₀ i₁ (f J) (g J) ω (π J) ≤
        layeredValue μ t L i₀ i₁ (f J) (g J) ω + ((C₀ * scaleR μ (ρ * L) t : ℝ) : EReal)) ∧
    (∀ e ∈ walkEdgeSet (π 0), e ∈ walkEdgeSet (π 1) → (κ - 4 * ρ) * L ≤ edgeColumn e) ∧
    (∀ J, ∀ v ∈ (π J).support, (κ - 20 * ρ) * L ≤ v.1 → v.1 ≤ (κ + 20 * ρ) * L →
      |lineOffset t 0 (v - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t) ∧
    (∀ J, ∃ (ya yb : ℤ)
        (p₁ : (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L (κ - 2 * ρ) ya))
        (p₂ : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) (cutSite L (κ + 2 * ρ) yb))
        (p₃ : (latticeGraph 1).Walk (cutSite L (κ + 2 * ρ) yb) (cutSite L i₁ (b J))),
      π J = p₁.append (p₂.append p₃) ∧
      IsLayeredWalk L i₀ (κ - 2 * ρ) p₁ ∧ IsLayeredWalk L (κ - 2 * ρ) (κ + 2 * ρ) p₂ ∧
      IsLayeredWalk L (κ + 2 * ρ) i₁ p₃ ∧
      -(C₀ * scaleR μ (ρ * L) t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p₂ ∧
      ∀ (v : Vertex 1) (l : ℤ), v ∈ approachBox μ t L ρ κ y → κ ≤ l → l < κ + ρ →
        l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
        ∃ (p : (latticeGraph 1).Walk (cutSite L (κ - 2 * ρ) ya) v)
          (q : (latticeGraph 1).Walk v (cutSite L (κ + 2 * ρ) yb)),
          IsLayeredWalk L (κ - 2 * ρ) (l + 1) p ∧ IsLayeredWalk L l (κ + 2 * ρ) q ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ C₀ * scaleR μ (ρ * L) t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C₀ * scaleR μ (ρ * L) t ∧
          (∀ w ∈ p.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t) ∧
          (∀ w ∈ q.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t))}

/-- The event `F_z(C₀)` (pl:3905–3908). -/
def forcedEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (ρ : ℕ) (C₀ : ℝ) (κ y : ℤ) : Set (Config 1) :=
  {ω | (∃ (a b : Fin 2 → ℤ)
      (π : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i₁ (b J))),
      (∀ J, IsLayeredWalk L i₀ i₁ (π J) ∧
        pricedCost μ t L i₀ i₁ (f J) (g J) ω (π J) ≤
          layeredValue μ t L i₀ i₁ (f J) (g J) ω + ((8 * C₀ * scaleR μ (ρ * L) t : ℝ) : EReal)) ∧
      (∀ e ∈ walkEdgeSet (π 0), e ∈ walkEdgeSet (π 1) → (κ - 4 * ρ) * L ≤ edgeColumn e) ∧
      (∀ J, ∀ v ∈ (π J).support, (κ - 20 * ρ) * L ≤ v.1 → v.1 ≤ (κ + 20 * ρ) * L →
        |lineOffset t 0 (v - cutSite L κ y)| ≤ C₀ * scaleW μ (ρ * L) t)) ∧
    ∀ (a b : Fin 2 → ℤ)
      (π : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i₁ (b J))),
      (∀ J, IsLayeredWalk L i₀ i₁ (π J) ∧
        pricedCost μ t L i₀ i₁ (f J) (g J) ω (π J) ≤
          layeredValue μ t L i₀ i₁ (f J) (g J) ω + ((8 * C₀ * scaleR μ (ρ * L) t : ℝ) : EReal)) →
      ∃ e ∈ walkEdgeSet (π 0), e ∈ walkEdgeSet (π 1) ∧ e ∈ approachBoxEdges μ t L ρ κ y}

/-- A segment in the region `R` on the layers `[κ₀, κ₁)`: a layered walk with all its sites in `R`
(pl:3822–3823; endpoints are arbitrary sites in the appropriate layer copies). -/
def IsSegmentIn (L : ℕ) (κ₀ κ₁ : ℤ) (R : Set (Vertex 1)) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) : Prop :=
  IsLayeredWalk L κ₀ κ₁ π ∧ ∀ w ∈ π.support, w ∈ R

/-- The band regions `P₀ = {|P_z| ≤ W_r}` (`c = 1`) and `P₁ = {|P_z| ≤ 3 W_r}` (`c = 3`) on the band
of
`b` whole layers starting at the cut of `z` (e:bands, pl:3851–3853). -/
def bandRegion (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ) (c : ℝ) : Set (Vertex 1) :=
  {v | κ * L ≤ v.1 ∧ v.1 ≤ (κ + b) * L ∧ |lineOffset t 0 (v - cutSite L κ y)| ≤ c * scaleW μ (ρ * L)
  t}

/-- The edges of `P₀` (`c = 1`) or `P₁` (`c = 3`). -/
def bandEdges (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ) (c : ℝ) : Set (Edge 1) :=
  regionEdges L κ (κ + b) (bandRegion μ t L ρ b κ y c)

/-- The three conclusions of Lemma e:make (pl:3858–3862) for a field `ω`. -/
def MakeGood (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ) (h Hmax M₀ : ℝ) (ω : Config 1) : Prop :=
  ((∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 1) π ∧
      h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π) ∧
    ∀ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) π →
      -reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ Hmax * scaleR μ (ρ * L) t) ∧
  (¬ ∃ (u v u' v' : Vertex 1) (π : (latticeGraph 1).Walk u v) (π' : (latticeGraph 1).Walk u' v'),
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) π ∧
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) π' ∧
      Disjoint (walkEdgeSet π) (walkEdgeSet π') ∧
      h - M₀ * scaleR μ (ρ * L) t ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
      h - M₀ * scaleR μ (ρ * L) t ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π') ∧
  ∀ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
    IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) π →
    ((u ∈ bandRegion μ t L ρ b κ y 1 ∧
        3 * scaleW μ (ρ * L) t - 2 ≤ |lineOffset t 0 (v - cutSite L κ y)|) ∨
      (v ∈ bandRegion μ t L ρ b κ y 1 ∧
        3 * scaleW μ (ρ * L) t - 2 ≤ |lineOffset t 0 (u - cutSite L κ y)|)) →
    4 * Hmax * scaleR μ (ρ * L) t ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π

end FPPCurvature
