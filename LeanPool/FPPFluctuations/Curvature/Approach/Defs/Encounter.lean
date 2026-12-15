/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Value
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites

/-! Encounters, radius tests, and their application to G1a problems. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- An encounter at the fine location `o = (iL, h)` (pl:4007–4014), with `P* = P_n^*` and
`R* = R_*` of (o:scale): two walks, one per problem, of slack at most `P* Q_L`, with prefixes
through cut `i` sharing no edge, sites at cut `i` with `|P_o| ≤ P* W_L`, and `|P_o| ≤ P* W_s` at the
cuts at time distance `s ∈ [L, R*]` from `o₁`. Each walk has a finite priced cost (a candidate
with available finite prices, pl:3814; AUD-P3 P17). -/
def IsEncounter (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (Pstar Rstar : ℝ) (i h : ℤ) (ω : Config 1) : Prop :=
  ∃ (a b y : Fin 2 → ℤ)
    (p : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i₀ (a J)) (cutSite L i (y J)))
    (q : ∀ J : Fin 2, (latticeGraph 1).Walk (cutSite L i (y J)) (cutSite L i₁ (b J))),
    (∀ J, IsLayeredWalk L i₀ i (p J) ∧ IsLayeredWalk L i i₁ (q J) ∧
      pricedCost μ t L i₀ i₁ (f J) (g J) ω ((p J).append (q J)) ≠ ⊤ ∧
      pricedCost μ t L i₀ i₁ (f J) (g J) ω ((p J).append (q J)) ≠ ⊥ ∧
      pricedCost μ t L i₀ i₁ (f J) (g J) ω ((p J).append (q J)) ≤
        layeredValue μ t L i₀ i₁ (f J) (g J) ω + ((Pstar * scaleR μ L t : ℝ) : EReal) ∧
      |lineOffset t 0 (cutSite L i (y J) - cutSite L i h)| ≤ Pstar * scaleW μ L t ∧
      ∀ k : ℤ, i₀ ≤ k → k ≤ i₁ →
        (L : ℝ) ≤ |(((k - i) * L : ℤ) : ℝ)| → |(((k - i) * L : ℤ) : ℝ)| ≤ Rstar →
        |lineOffset t 0 (cutSite L k (walkCutHeight L k ((p J).append (q J))) - cutSite L i h)| ≤
          Pstar * scaleW μ |(((k - i) * L : ℤ) : ℝ)| t) ∧
    Disjoint (walkEdgeSet (p 0)) (walkEdgeSet (p 1))

open Classical in
/-- The set `ℰ` of encounters (pl:4007–4015) among the fine locations `o = (iL, j d)`,
`d = ⌊W_L⌋`, `|j d| ≤ n³`, at time distance at least `R*` from both ends; indexed by `(i, j)`. -/
noncomputable def encounterSet (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (ω : Config 1) : Finset (ℤ × ℤ) :=
  ((Finset.Icc i₀ i₁) ×ˢ (Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3))).filter fun ij =>
    Rstar ≤ (((ij.1 - i₀) * L : ℤ) : ℝ) ∧ Rstar ≤ (((i₁ - ij.1) * L : ℤ) : ℝ) ∧
    |ij.2 * (⌊scaleW μ L t⌋₊ : ℤ)| ≤ (n : ℤ) ^ 3 ∧
    IsEncounter μ t L i₀ i₁ f g Pstar Rstar ij.1 (ij.2 * ⌊scaleW μ L t⌋₊) ω

/-- The walks of (o:walks) (pl:4017–4020) for one problem at the location `o`, radius `r = ρL`:
slack at most `σ Q_r` and `|P_o| ≤ D₀ W_r` in the layers with `|v₁ − o₁| ≤ (T₀ + 4) r`. The priced
  cost
is finite (prices are real or `+∞`, pl:3814; a walk with no available finite price is never tested,
AUD-P3 P17). -/
def IsPassTestWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : ℤ → EReal)
    (σ D₀ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) (ω : Config 1) {a b : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) : Prop :=
  IsLayeredWalk L i₀ i₁ π ∧
  pricedCost μ t L i₀ i₁ f g ω π ≠ ⊤ ∧ pricedCost μ t L i₀ i₁ f g ω π ≠ ⊥ ∧
  pricedCost μ t L i₀ i₁ f g ω π ≤
    layeredValue μ t L i₀ i₁ f g ω + ((σ * scaleR μ (ρ * L) t : ℝ) : EReal) ∧
  ∀ v ∈ π.support, |((v.1 - o.1 : ℤ) : ℝ)| ≤ ((T₀ : ℝ) + 4) * (ρ * L) →
    |lineOffset t 0 (v - o)| ≤ D₀ * scaleW μ (ρ * L) t

/-- The diameter test of the radius `r = ρL` at `o` (pl:4021–4023; y:sec test (b), pl:4690): for
each
problem separately, any two walks of (o:walks) with slack at most `σ Q_r` have heights differing by
  at
most `τ W_r` at every cut of `[o₁ − T₀ r, o₁ + T₀ r]`. -/
def RadiusDiameter (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) (ω : Config 1) : Prop :=
  ∀ (J : Fin 2) (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (π' : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b')),
    IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ o ω π →
    IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ o ω π' →
    ∀ k : ℤ, i₀ ≤ k → k ≤ i₁ → |(((k * L - o.1 : ℤ)) : ℝ)| ≤ (T₀ : ℝ) * (ρ * L) →
      |((walkCutHeight L k π - walkCutHeight L k π' : ℤ) : ℝ)| ≤ τ * scaleW μ (ρ * L) t

/-- The shared-edge test of the radius `r = ρL` at `o` (pl:4024–4025; y:sec test (a), pl:4688–4689):
for each problem separately, any two walks of (o:walks) with slack at most `σ Q_r` share an edge in
every interval of whole layers of length at least `τ r` inside `[o₁ − T₀ r, o₁ + T₀ r]`. -/
def RadiusSharesEdges (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) (ω : Config 1) : Prop :=
  ∀ (J : Fin 2) (a b a' b' : ℤ) (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
    (π' : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b')),
    IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ o ω π →
    IsPassTestWalk μ t L i₀ i₁ (f J) (g J) σ D₀ T₀ ρ o ω π' →
    ∀ κ₀ κ₁ : ℤ, (o.1 : ℝ) - T₀ * (ρ * L) ≤ ((κ₀ * L : ℤ) : ℝ) →
      ((κ₁ * L : ℤ) : ℝ) ≤ (o.1 : ℝ) + T₀ * (ρ * L) →
      τ * (ρ * L) ≤ (((κ₁ - κ₀) * L : ℤ) : ℝ) →
      ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧ κ₀ ≤ layerOf L e ∧ layerOf L e < κ₁

/-- The radius `r = ρL` passes at `o` (pl:4021–4025): both tests of (o:walks) at the same slack `σ
Q_r`
and tolerance `τ`. -/
def RadiusPasses (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal)
    (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) (ω : Config 1) : Prop :=
  RadiusDiameter μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω ∧ RadiusSharesEdges μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω

/-- Adapter (AUD-P3 P32): the problem index of a G1a class, `A ↦ 0`, `B ↦ 1`, as `Fin 2 → Cls`. -/
def problemCls : Fin 2 → Cls := ![Cls.A, Cls.B]

open Classical in
/-- Adapter (AUD-P3 P32): the initial-face prices of the G1a problem `pr` on cut `0`, problem `J`
being class `problemCls J`: `D_0^J(y) = f_J(y) + δ y` on `I_J`, `+∞` elsewhere (i:D, pl:3352),
`δ = q − g'(t)`. Never `⊥`. -/
noncomputable def problemInitPrice (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Fin 2) (y : ℤ) :
    EReal :=
  if y ∈ pr.grp (problemCls J) then
    ((pr.price (problemCls J) y + (pr.q - deriv (slopeCost μ) t) * y : ℝ) : EReal) else ⊤

/-- Adapter (AUD-P3 P32): the final-face prices of the G1a problem `pr` on cut `pr.m`, the same for
both classes: `H_m(y) = −δ y` (i:H, pl:3354). -/
noncomputable def problemFinalPrice (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (_J : Fin 2)
    (y : ℤ) : EReal :=
  ((-((pr.q - deriv (slopeCost μ) t) * y) : ℝ) : EReal)

/-- Adapter (AUD-P3 P32): the location `o = (iL, jd)` of a G1a site `(i, j)` as a vertex. -/
def siteVertex (L d : ℕ) (o : Site) : Vertex 1 := cutSite L o.1 (o.2 * d)

end FPPCurvature
