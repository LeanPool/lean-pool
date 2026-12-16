/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import Mathlib.Algebra.Order.Round

/-! The sheared grid, resampling cylinder, crossing tests, and regular radii. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- (o:grid) (pl:4139–4142): the cut index `κ` of `z_r(o)`, `u = κL` a nearest multiple of `r = ρL`
to `o₁ = iL` (so `|u − o₁| ≤ r/2`). -/
noncomputable def gridCut (ρ : ℕ) (i : ℤ) : ℤ := ρ * round ((i : ℝ) / ρ)

/-- (o:grid): the height of `z_r(o)`, a nearest multiple of `w = max 1 ⌊W_r⌋` to `o₂ + t (u − o₁)`
(so `|P_z(o)| ≤ W_r` when `W_r ≥ 1`). -/
noncomputable def gridHeight (μ : PtNorm 1) (t : ℝ) (L ρ : ℕ) (i h : ℤ) : ℤ :=
  ((max 1 ⌊scaleW μ (ρ * L) t⌋₊ : ℕ) : ℤ) *
    round (((h : ℝ) + t * (((gridCut ρ i - i) * L : ℤ) : ℝ)) / (max 1 ⌊scaleW μ (ρ * L) t⌋₊ : ℕ))

/-- (o:box) (pl:4143–4146): the cylinder `𝒞_z = {v : |v₁ − u| ≤ T r, |P_z(v)| ≤ D W_r}`. -/
def resampleCylinder (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) (D : ℝ) (κ y : ℤ) : Set (Vertex 1) :=
  {v | (κ - T * ρ) * L ≤ v.1 ∧ v.1 ≤ (κ + T * ρ) * L ∧
    |lineOffset t 0 (v - cutSite L κ y)| ≤ D * scaleW μ (ρ * L) t}

/-- The edges of `𝒞_z` (its hole; `ℋ_z` is the outside of this set). -/
def resampleCylinderEdges (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) (D : ℝ) (κ y : ℤ) : Set (Edge 1) :=
  regionEdges L (κ - T * ρ) (κ + T * ρ) (resampleCylinder μ t L ρ T D κ y)

/-- The arrival infimum at the site `(κL, y₀)` from the initial face (pl:4193). -/
noncomputable def arrivalValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ : ℤ) (f : ℤ → EReal) (κ : ℤ)
    (ω : Config 1) (y₀ : ℤ) : EReal :=
  ⨅ (a : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L κ y₀))
    (_ : IsLayeredWalk L i₀ κ π), f a + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal)

/-- The continuation infimum from the site `(κL, y₁)` to the final face (pl:4193). -/
noncomputable def continuationValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₁ : ℤ) (g : ℤ → EReal)
    (κ : ℤ) (ω : Config 1) (y₁ : ℤ) : EReal :=
  ⨅ (b : ℤ) (π : (latticeGraph 1).Walk (cutSite L κ y₁) (cutSite L i₁ b))
    (_ : IsLayeredWalk L κ i₁ π), ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) + g b

/-- The constrained infimum over crossings of `𝒞_z` priced by arrival and continuation
(pl:4193–4195). -/
noncomputable def crossingValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal)
    (ρ T : ℕ) (D : ℝ) (κ y : ℤ) (ω : Config 1) : EReal :=
  ⨅ (y₀ : ℤ) (y₁ : ℤ)
    (π : (latticeGraph 1).Walk (cutSite L (κ - T * ρ) y₀) (cutSite L (κ + T * ρ) y₁))
    (_ : IsLayeredWalk L (κ - T * ρ) (κ + T * ρ) π ∧
      ∀ v ∈ π.support, v ∈ resampleCylinder μ t L ρ T D κ y),
    arrivalValue μ t L i₀ f (κ - T * ρ) ω y₀ +
      ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) +
      continuationValue μ t L i₁ g (κ + T * ρ) ω y₁

/-- The crossings tested in (o:middle) (pl:4196–4198): within `2σ Q_r` of the constrained
infimum, reduced cost at most `M₀ Q_r`, and `|P_z| ≤ (D − 1) W_r` throughout. -/
def IsMiddleTestWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal) (ρ T : ℕ)
    (D σ M₀ : ℝ) (κ y : ℤ) (ω : Config 1) {y₀ y₁ : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L (κ - T * ρ) y₀) (cutSite L (κ + T * ρ) y₁)) : Prop :=
  IsLayeredWalk L (κ - T * ρ) (κ + T * ρ) π ∧
  (∀ v ∈ π.support, v ∈ resampleCylinder μ t L ρ T (D - 1) κ y) ∧
  arrivalValue μ t L i₀ f (κ - T * ρ) ω y₀ +
      ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) +
      continuationValue μ t L i₁ g (κ + T * ρ) ω y₁ ≤
    crossingValue μ t L i₀ i₁ f g ρ T D κ y ω + ((2 * σ * scaleR μ (ρ * L) t : ℝ) : EReal) ∧
  reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ M₀ * scaleR μ (ρ * L) t

/-- The failure event `B_z` of (o:middle) (pl:4196–4199) for either problem, on
`[u − (T₀+1) r, u + (T₀+1) r]`: a cut diameter above `τ W_r / 2`, or a pair without a common edge on
an interval of whole layers of length at least `τ r / 5`. -/
def crossingFailSet (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (ρ T T₀ : ℕ) (D σ M₀ τ : ℝ) (κ y : ℤ) : Set (Config 1) :=
  {ω | ∃ (J : Fin 2) (y₀ y₁ y₀' y₁' : ℤ)
      (π : (latticeGraph 1).Walk (cutSite L (κ - T * ρ) y₀) (cutSite L (κ + T * ρ) y₁))
      (π' : (latticeGraph 1).Walk (cutSite L (κ - T * ρ) y₀') (cutSite L (κ + T * ρ) y₁')),
    IsMiddleTestWalk μ t L i₀ i₁ (f J) (g J) ρ T D σ M₀ κ y ω π ∧
    IsMiddleTestWalk μ t L i₀ i₁ (f J) (g J) ρ T D σ M₀ κ y ω π' ∧
    ((∃ k : ℤ, κ - (T₀ + 1) * ρ ≤ k ∧ k ≤ κ + (T₀ + 1) * ρ ∧
        τ * scaleW μ (ρ * L) t / 2 < |((walkCutHeight L k π - walkCutHeight L k π' : ℤ) : ℝ)|) ∨
      (∃ κ₀ κ₁ : ℤ, κ - (T₀ + 1) * ρ ≤ κ₀ ∧ κ₁ ≤ κ + (T₀ + 1) * ρ ∧
        τ * ρ ≤ 5 * ((κ₁ - κ₀ : ℤ) : ℝ) ∧
        ∀ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' → ¬ (κ₀ ≤ layerOf L e ∧ layerOf L e < κ₁)))}

/-- One walk of an encounter at `o = (iL, h)` (conditions 1–3 of pl:4010–4013 without the
disjointness of the two prefixes), with finite priced cost as in `IsEncounter`. -/
def IsEncounterWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal)
    (Pstar Rstar : ℝ) (i h : ℤ) (ω : Config 1) {a b : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) : Prop :=
  IsLayeredWalk L i₀ i₁ π ∧
  pricedCost μ t L i₀ i₁ f g ω π ≠ ⊤ ∧ pricedCost μ t L i₀ i₁ f g ω π ≠ ⊥ ∧
  pricedCost μ t L i₀ i₁ f g ω π ≤
    layeredValue μ t L i₀ i₁ f g ω + ((Pstar * scaleR μ L t : ℝ) : EReal) ∧
  |lineOffset t 0 (cutSite L i (walkCutHeight L i π) - cutSite L i h)| ≤ Pstar * scaleW μ L t ∧
  ∀ k : ℤ, i₀ ≤ k → k ≤ i₁ →
    (L : ℝ) ≤ |(((k - i) * L : ℤ) : ℝ)| → |(((k - i) * L : ℤ) : ℝ)| ≤ Rstar →
    |lineOffset t 0 (cutSite L k (walkCutHeight L k π) - cutSite L i h)| ≤
      Pstar * scaleW μ |(((k - i) * L : ℤ) : ℝ)| t

/-- Location and absolute subwalk-cost bounds of a walk on the columns `[c₀, c₁]` relative to `z`
(pl:4150–4152). -/
def WalkControlled (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (c₀ c₁ : ℤ) (z : Vertex 1)
    (Wb Qb : ℝ) {a b : Vertex 1} (π : (latticeGraph 1).Walk a b) : Prop :=
  (∀ v ∈ π.support, c₀ ≤ v.1 → v.1 ≤ c₁ → |lineOffset t 0 (v - z)| ≤ Wb) ∧
  ∀ (u' v' : Vertex 1) (p₁ : (latticeGraph 1).Walk a u') (p₂ : (latticeGraph 1).Walk u' v')
    (p₃ : (latticeGraph 1).Walk v' b), π = p₁.append (p₂.append p₃) →
    (∀ w ∈ p₂.support, c₀ ≤ w.1 ∧ w.1 ≤ c₁) →
    |reducedCost μ t (deriv (slopeCost μ) t) ω p₂| ≤ Qb

/-- The connections of pl:4155–4156 and replacement item (i) (pl:4160): from every site at cut
`κ − 2Tρ` with `|P_z| ≤ C_reg W_r` to every site of `𝒞_z` (in its layer copy `l`), and from it to
every such site at cut `κ + 2Tρ`, of reduced cost at most `C_D Q_r` and range `|P_z| ≤ C_D W_r`. -/
def CylinderConnections (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) (D Creg CD : ℝ) (κ y : ℤ)
    (ω : Config 1) : Prop :=
  ∀ (x x' : ℤ) (v : Vertex 1) (l : ℤ),
    |lineOffset t 0 (cutSite L (κ - 2 * T * ρ) x - cutSite L κ y)| ≤ Creg * scaleW μ (ρ * L) t →
    |lineOffset t 0 (cutSite L (κ + 2 * T * ρ) x' - cutSite L κ y)| ≤ Creg * scaleW μ (ρ * L) t →
    v ∈ resampleCylinder μ t L ρ T D κ y → κ - T * ρ ≤ l → l < κ + T * ρ →
    l * L ≤ v.1 → v.1 ≤ (l + 1) * L →
    (∃ p : (latticeGraph 1).Walk (cutSite L (κ - 2 * T * ρ) x) v,
      IsLayeredWalk L (κ - 2 * T * ρ) (l + 1) p ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ CD * scaleR μ (ρ * L) t ∧
      ∀ w ∈ p.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * scaleW μ (ρ * L) t) ∧
    ∃ q : (latticeGraph 1).Walk v (cutSite L (κ + 2 * T * ρ) x'),
      IsLayeredWalk L l (κ + 2 * T * ρ) q ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ CD * scaleR μ (ρ * L) t ∧
      ∀ w ∈ q.support, |lineOffset t 0 (w - cutSite L κ y)| ≤ CD * scaleW μ (ρ * L) t

/-- Replacement item (ii) (pl:4161): lower bounds `−C_D Q_r` for segments in the layers of
`[u − Tr, u + Tr]` between sites of `𝒞_z`, and for segments between the cuts `κ ∓ 2Tρ` with end
offsets at most `C_reg W_r`. -/
def CylinderLowerBounds (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ) (D Creg CD : ℝ) (κ y : ℤ)
    (ω : Config 1) : Prop :=
  (∀ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
    IsLayeredWalk L (κ - T * ρ) (κ + T * ρ) π → u ∈ resampleCylinder μ t L ρ T D κ y →
    v ∈ resampleCylinder μ t L ρ T D κ y →
    -(CD * scaleR μ (ρ * L) t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π) ∧
  ∀ (x x' : ℤ) (π : (latticeGraph 1).Walk (cutSite L (κ - 2 * T * ρ) x) (cutSite L (κ + 2 * T * ρ)
  x')),
    IsLayeredWalk L (κ - 2 * T * ρ) (κ + 2 * T * ρ) π →
    |lineOffset t 0 (cutSite L (κ - 2 * T * ρ) x - cutSite L κ y)| ≤ Creg * scaleW μ (ρ * L) t →
    |lineOffset t 0 (cutSite L (κ + 2 * T * ρ) x' - cutSite L κ y)| ≤ Creg * scaleW μ (ρ * L) t →
    -(CD * scaleR μ (ρ * L) t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π

/-- A regular radius `r = ρL` at the fine location `o = (iL, h)` (pl:4147–4170), with
`z = z_r(o)`, `T = T₀ + 2`: the old-weight items 1–2 and connections, and the conditional bound
(i)–(ii) with probability at least `9/10` over resampling `𝒞_z`. -/
def IsRegularRadius (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (T₀ : ℕ) (D₀ α Creg D CD : ℝ)
    (ρ : ℕ) (i h : ℤ) (ω : Config 1) : Prop :=
  (∀ (J : Fin 2) (a b : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)),
    IsEncounterWalk μ t L i₀ i₁ (f J) (g J) Pstar Rstar i h ω π →
    WalkControlled μ t ω ((gridCut ρ i - 30 * (T₀ + 2) * ρ) * L)
      ((gridCut ρ i + 30 * (T₀ + 2) * ρ) * L) (cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))
      (Creg * scaleW μ (ρ * L) t) (Creg * scaleR μ (ρ * L) t) π) ∧
  (∀ (J : Fin 2) (a b : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)),
    IsPassTestWalk μ t L i₀ i₁ (f J) (g J) 1 D₀ T₀ ρ (cutSite L i h) ω π →
    WalkControlled μ t ω ((gridCut ρ i - (T₀ + 2) * ρ) * L) ((gridCut ρ i + (T₀ + 2) * ρ) * L)
      (cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))
      ((D₀ + 2) * scaleW μ (ρ * L) t) (Creg * scaleR μ (ρ * L) t) π ∧
    ∀ k k' : ℤ, gridCut ρ i - (T₀ + 2) * ρ ≤ k → k ≤ gridCut ρ i + (T₀ + 2) * ρ →
      gridCut ρ i - (T₀ + 2) * ρ ≤ k' → k' ≤ gridCut ρ i + (T₀ + 2) * ρ → |k - k'| ≤ ρ →
      |lineOffset t 0 (cutSite L k (walkCutHeight L k π) - cutSite L k' (walkCutHeight L k' π))| ≤
        Creg * ((|((k - k' : ℤ) : ℝ)| + 1) / ρ) ^ α * scaleW μ (ρ * L) t) ∧
  CylinderConnections μ t L ρ (T₀ + 2) D Creg CD (gridCut ρ i) (gridHeight μ t L ρ i h) ω ∧
  ENNReal.ofReal (9 / 10) ≤ condOutside (fun _ : Edge 1 => F)
    (resampleCylinderEdges μ t L ρ (T₀ + 2) D (gridCut ρ i) (gridHeight μ t L ρ i h))
    {ω' | CylinderConnections μ t L ρ (T₀ + 2) D Creg CD (gridCut ρ i) (gridHeight μ t L ρ i h) ω' ∧
      CylinderLowerBounds μ t L ρ (T₀ + 2) D Creg CD (gridCut ρ i) (gridHeight μ t L ρ i h) ω'} ω

end FPPCurvature
