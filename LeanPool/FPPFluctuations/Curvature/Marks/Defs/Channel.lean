/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Round

/-! Dyadic mark radii, scaled channel coordinates and the prescribed crossing conditions. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped NNReal

/-- The dyadic radii `𝒟 = {r = 2^j L : n^{1-h₀/4} ≤ r ≤ n^{1-h₀/8}}` of (m:radii) (pl:4362–4365),
in the sizes `n = k^20`, `L = k^19` of (h:sizes) (pl:2983). -/
noncomputable def markRadii (h₀ : ℝ) (k : ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)).image fun j => 2 ^ j * k ^ 19).filter fun r =>
    ((k : ℝ) ^ 20) ^ (1 - h₀ / 4) ≤ (r : ℝ) ∧ (r : ℝ) ≤ ((k : ℝ) ^ 20) ^ (1 - h₀ / 8)

/-- The edges of the layers `i ≤ ι < j` (the layered field of an interval of whole layers). -/
def layerBand (L : ℕ) (i j : ℤ) : Set (Edge 1) :=
  {e | ¬ IsJoiningVertical L e ∧ i ≤ layerOf L e ∧ layerOf L e < j}

/-- The scaled time `a = (v₁ − i₀L)/r` of (v:coord) (pl:4420), relative to the initial cut `i₀`. -/
noncomputable def channelTime (L : ℕ) (r : ℝ) (i₀ : ℤ) (v : Vertex 1) : ℝ :=
  ((v.1 - i₀ * L : ℤ) : ℝ) / r

/-- The scaled height `y = P(v − x₀)/W_r` of (v:coord) (pl:4420), `x₀ = (i₀L, y₀)`. -/
noncomputable def channelHeight (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (v : Vertex 1) : ℝ :=
  lineOffset t 0 (v - cutSite L i₀ y₀) / scaleW μ r t

/-- The scaled height of the midpoint of an edge ("by edge midpoints", pl:4431). -/
noncomputable def channelMidHeight (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (e : Edge 1) : ℝ :=
  ((edgeMidpoint e).2 - y₀ - t * ((edgeMidpoint e).1 - i₀ * L)) / scaleW μ r t

/-- The common region `|y| ≤ D + 1` (by edge midpoints) of the interval of layers
`i₀ ≤ ι < i₀ + ℓ` (pl:4431). -/
noncomputable def channelRegion (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    (D : ℝ) : Set (Edge 1) :=
  layerBand L i₀ (i₀ + ℓ) ∩ {e | |channelMidHeight μ t r L i₀ y₀ e| ≤ D + 1}

/-- The changeable edges of a set of box sites: layer edges with both endpoints in the set
(pl:4466: "Change only edges with both endpoints there in those layers"). -/
def edgesWithin (L : ℕ) (V : Set (Vertex 1)) : Set (Edge 1) :=
  {e | ¬ IsJoiningVertical L e ∧ ∀ v ∈ (e : Sym2 (Vertex 1)), v ∈ V}

/-- A walk visits the vertex set `box` (pl:4441: "A visit is to a vertex in its layer copy"): one of
its layer edges, in a layer `λ`, is incident to a vertex `z ∈ box` that is an endpoint of a
  changeable
edge of `box` (`edgesWithin`) in the same layer `λ`, i.e. the walk meets `z` in a layer copy of the
box. Walks may start or stop in a box. -/
def VisitsBox (L : ℕ) (box : Set (Vertex 1)) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) :
    Prop :=
  ∃ d ∈ p.darts, ∃ e ∈ edgesWithin L box,
    ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ = layerOf L e ∧
    ∃ z ∈ d.edge, z ∈ (e : Sym2 (Vertex 1)) ∧ z ∈ box

/-- The anchor at scaled time `a` and scaled height `f`: the site of column `i₀L + [ar]` nearest
to height `f` (pl:4429, "round each end height to the nearest site"). -/
noncomputable def channelAnchor (μ : PtNorm 1) (t r : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (a f : ℝ) :
    Vertex 1 :=
  vtx (i₀ * L + round (a * r)) (y₀ + round (t * (round (a * r) : ℝ) + f * scaleW μ r t))

/-- Admissible data (v:curves, pl:4425–4430): one or two curves on `[0, α]` with
`|f_l| ≤ D`, `Lip(f_l) ≤ D`, `f₂ − f₁ ≥ δ₀`, and offsets `b_l ∈ [−D, D]`. -/
def IsChannelData (D δ₀ α : ℝ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ) : Prop :=
  1 ≤ c ∧ c ≤ 2 ∧
    (∀ l, ∀ a ∈ Set.Icc (0 : ℝ) α, |f l a| ≤ D) ∧
    (∀ l, LipschitzOnWith (Real.toNNReal D) (f l) (Set.Icc (0 : ℝ) α)) ∧
    (∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) α, δ₀ ≤ f l' a - f l a) ∧
    (∀ l, |b l| ≤ D)

/-- Conclusions (a)–(b) of v:sec (pl:4436–4442) for the field `ω` (after the change), the box
sites `box`, the data `(f, b)`, the level `S`, tolerance `ε` and cap `H`. Costs are scaled reduced
costs `𝒜(π) = A(π)/Q_r` (v:coord), walks are layered walks of the interval `i₀ ≤ ι < i₀ + ℓ`.
(b): every such walk that VISITS a box (`VisitsBox`, layer-copy incidence) with scaled cost at most
`−S + H` starts by time `ε`, ends after `α − ε`, and for one curve `l` stays within `ε` of `f_l` at
EVERY vertex and costs at least `−S + b_l − ε` (AUD-P3 P15). -/
def ChannelPrescribes (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ) (box : Set (Vertex 1)) (ω : Config 1) :
    Prop :=
  (∀ l, ∃ p : (latticeGraph 1).Walk (channelAnchor μ t r L i₀ y₀ 0 (f l 0))
        (channelAnchor μ t r L i₀ y₀ α (f l α)),
      IsLayeredWalk L i₀ (i₀ + ℓ) p ∧
      (∀ v ∈ p.support, |channelHeight μ t r L i₀ y₀ v - f l (channelTime L r i₀ v)| ≤ ε) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p / scaleR μ r t ≤ -S + b l + ε) ∧
  (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v), IsLayeredWalk L i₀ (i₀ + ℓ) p →
      VisitsBox L box p →
      reducedCost μ t (deriv (slopeCost μ) t) ω p / scaleR μ r t ≤ -S + H →
      channelTime L r i₀ u ≤ ε ∧ α - ε ≤ channelTime L r i₀ v ∧
      ∃ l, (∀ z ∈ p.support, |channelHeight μ t r L i₀ y₀ z - f l (channelTime L r i₀ z)| ≤ ε) ∧
        -S + b l - ε ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p / scaleR μ r t)

end FPPCurvature
