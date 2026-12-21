/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Prod.Lex.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample

/-! Layered walks, lexicographic costs and modified layers. -/

@[expose] public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The midpoint of an edge (pl:3376, pl:4643: membership by midpoints). -/
noncomputable def edgeMidpoint (e : Edge 1) : ℝ × ℝ :=
  Sym2.lift ⟨fun x y : Vertex 1 => (((x.1 + y.1 : ℤ) : ℝ) / 2, ((x.2 0 + y.2 0 : ℤ) : ℝ) / 2),
    fun _ _ => by simp only [add_comm]⟩ e.val

/-- The column of an edge: the smaller first coordinate of its endpoints. -/
def edgeColumn (e : Edge 1) : ℤ :=
  Sym2.lift ⟨fun x y : Vertex 1 => min x.1 y.1, fun _ _ => min_comm _ _⟩ e.val

/-- A vertical edge: both endpoints in one column. -/
def IsVerticalEdge (e : Edge 1) : Prop :=
  Sym2.lift ⟨fun x y : Vertex 1 => x.1 = y.1, fun _ _ => propext eq_comm⟩ e.val

/-- A vertical edge on a joining column `x₁ ∈ Lℤ` (omitted in the layered field, pl:3006). -/
def IsJoiningVertical (L : ℕ) (e : Edge 1) : Prop :=
  IsVerticalEdge e ∧ (L : ℤ) ∣ edgeColumn e

/-- The layer `⌊x₁/L⌋` of an edge (layer `i` is the strip `[iL, (i+1)L]`). -/
def layerOf (L : ℕ) (e : Edge 1) : ℤ := edgeColumn e / (L : ℤ)

/-- An edge of layer `i`. -/
def InLayer (L : ℕ) (i : ℤ) (e : Edge 1) : Prop := ¬ IsJoiningVertical L e ∧ layerOf L e = i

/-- A layered walk using the layers `i ≤ ι < j` (pl:3006–3008, b:strips): an ordinary lattice walk
with no vertical edge on a joining column whose layer index never decreases (transitions are
directed and cost zero). -/
def IsLayeredWalk (L : ℕ) (i j : ℤ) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : Prop :=
  (∀ d ∈ p.darts, ¬ IsJoiningVertical L ⟨d.edge, d.edge_mem⟩ ∧
      i ≤ layerOf L ⟨d.edge, d.edge_mem⟩ ∧ layerOf L ⟨d.edge, d.edge_mem⟩ < j) ∧
    (p.darts.map fun d => layerOf L ⟨d.edge, d.edge_mem⟩).Pairwise (· ≤ ·)

/-- The site at height `y` on cut `i`. -/
def cutSite (L : ℕ) (i y : ℤ) : Vertex 1 := vtx (i * L) y

/-- The layered distance between cuts `i < j`: the infimum of the costs of layered walks. -/
noncomputable def layeredTime (L : ℕ) (i j : ℤ) (ω : Config 1) (y w : ℤ) : ℝ≥0∞ :=
  ⨅ (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (_ : IsLayeredWalk L i j p),
    (walkCost ω p : ℝ≥0∞)

/-- The lexicographic cost (primary, secondary) of a walk (pl:314, pl:3462). -/
def lexCost (ω σ : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : ℝ ×ₗ ℝ :=
  toLex ((walkCost ω p : ℝ), (walkCost σ p : ℝ))

/-- The edges of layer `i` whose midpoint `(iL + u, v)` satisfies `v − t u ≤ z + 1/2` (pl:3376);
`z = ⊤` selects the whole layer and `z = ⊥` nothing. -/
def BelowCutoff (L : ℕ) (t : ℝ) (i : ℤ) (z : EReal) (e : Edge 1) : Prop :=
  (((edgeMidpoint e).2 - t * ((edgeMidpoint e).1 - i * L) : ℝ) : EReal) ≤ z + ((1 / 2 : ℝ) : EReal)

/-- The modified layer `KTilde_i^z` (pl:3376–3379) translates edges below the cutoff line
of layer `i` down by `d` and fills the vacated positions with auxiliary weights. -/
noncomputable def modLayer (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (z : EReal) (ω aux : Config 1) :
    Config 1 := by
  classical
  exact fun e =>
    if InLayer L i e then
      if BelowCutoff L t i z (edgeShift (vtx 0 d) e) then ω (edgeShift (vtx 0 d) e)
      else if BelowCutoff L t i z e then aux e else ω e
    else ω e

theorem modLayer_apply_of_not_inLayer {L : ℕ} {t : ℝ} {d : ℕ} {i : ℤ} {z : EReal}
    (ω aux : Config 1) {e : Edge 1} (he : ¬ InLayer L i e) :
    modLayer L t d i z ω aux e = ω e := by
  classical
  simp only [modLayer, ite_eq_right he]

end FPPCurvature
