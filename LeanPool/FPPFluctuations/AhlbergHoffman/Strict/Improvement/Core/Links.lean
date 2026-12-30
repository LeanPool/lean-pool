/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network

/-!
# Rows, admissible crossings between walls and the signed link `X_{j,k}`

Source: Part V, Section 5 (phases and walls), Part V, Section 8.1 (the signed link and its
translation conventions,
`links:definition`).

For a pair `π`, a phase `φ` and the grid world, the `B`-wall `W_j` is the grid road `gridRoad g n φ
(true, j)`
(nominal line through `jA + φB`). Positions are written in the basis `(v, B)` as `(u, y)` (Part V,
Section 8): for
`(ξ₁, ξ₂) = abCoord g x` (coordinates in the basis `(A, B)`), `u = d ξ₁` and `y = ξ₂ + s ξ₁`, where
`d = 1 - s²`,
so that `A = (d, s)` and `B = (0, 1)`. The scaled position of a microscopic vertex `z` is `(1/n) •
toPlane z`.

* `bandWidth g = b_band = s/50`, `backAllowance g = b_back = s/20` and `rowHeight g k = y_k = kσ`
are the constants
  of Part V, Section 8.1, with `σ = rowSpacing g = s/8000`.
* `IsAdmissibleCrossing g n φ j k γ`: a finite lattice walk `γ` is an admissible crossing from `W_j`
to `W_{j+1}`
  at row `k` (Part V, Section 8.1): every point is in the band around height `y_k` and in the
  abscissa range between the two
  walls enlarged by `b_back`, and no horizontal drawdown along the traversal exceeds `b_back`. The
  conditions are
  imposed at every vertex of `γ` (every entry of its support list, so repeated visits are counted in
  order). This
  is equivalent to imposing them at all points of the edges: the band and the abscissa range are
  convex, `u` is
  monotone along each edge, so a point of an edge lies between the values at its endpoints, and the
  drawdown
  between two points of the walk is bounded below by the one between suitable vertices. No rounding
  of the band
  boundaries is needed. The phase `φ` does not enter the conditions (only the walls do); it is
  carried for uniformity
  with `link`.
* `wallCenter π φ j k x = c_{j,k}`: the occurrence coordinate of the first cut of `W_j` at wall
parameter
  `t = y_k - js - φ` (the nominal point `jA + (φ + t)B` has height `js + φ + t = y_k`).
* `linkCost π φ j k x a a' γ = L_{j,k}(γ)` (Part V, (8.2)) for a walk `γ` from the vertex occurrence
`a` of `W_j` to the
  vertex occurrence `a'` of `W_{j+1}`.
* `link π φ j k x = X_{j,k}` (Part V, (8.2)): the infimum of `L_{j,k}` over all endpoint occurrences
and admissible crossings,
  `⊤` if there is none (an empty minimization has value `+∞`, Part V, Section 4.3).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The coordinates `(u, y)` of `x` in the basis `(v, B)` (Part V, Section 8): `u = d ξ₁`, `y = ξ₂ +
s ξ₁` with
`(ξ₁, ξ₂) = abCoord g x` and `d = 1 - s²`. -/
noncomputable def uyCoord (g : RoadGeometry f) (x : Plane) : Fin 2 → ℝ :=
  ![(1 - (g.s : ℝ) ^ 2) * abCoord g x 0, abCoord g x 1 + (g.s : ℝ) * abCoord g x 0]

/-- The half-width `b_band = s/50` of the band around the row of an admissible crossing (Part V,
Section 8.1).
-/
noncomputable def bandWidth (g : RoadGeometry f) : ℝ := (g.s : ℝ) / 50

/-- The allowance `b_back = s/20` for the horizontal range and for backward drawdown of an
admissible crossing
(Part V, Section 8.1). -/
noncomputable def backAllowance (g : RoadGeometry f) : ℝ := (g.s : ℝ) / 20

/-- The nominal height `y_k = kσ` of row `k` (Part V, Section 8.1). -/
noncomputable def rowHeight (g : RoadGeometry f) (k : ℤ) : ℝ := (k : ℝ) * rowSpacing g

/-- An admissible crossing from `W_j` to `W_{j+1}` at row `k` (Part V, Section 8.1): a finite
lattice walk `γ` such that
(1) every vertex, at scaled position `(1/n) • toPlane v` with `(u, y) = uyCoord`, has `|y - y_k| ≤
  b_band` and
`jd - b_back ≤ u ≤ (j+1)d + b_back`, and (2) for any two vertices `v_{i₁}, v_{i₂}` of the support
  list in traversal
order `i₁ ≤ i₂`, `u(v_{i₂}) ≥ u(v_{i₁}) - b_back`.

Checking at vertices is equivalent to checking at all points of the edges: the band and the range
  are convex and `u`
is monotone along each edge. The phase `_φ` does not enter: it is kept so that the signature
  matches the links
`X_{j,k}` at phase `φ`. -/
def IsAdmissibleCrossing (g : RoadGeometry f) (n : ℕ+) (_φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) : Prop :=
  (∀ v ∈ γ.support,
    |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - rowHeight g k| ≤ bandWidth g ∧
    (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ∧
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g)
    ∧
  ∀ i₁ i₂ : Fin γ.support.length, i₁ ≤ i₂ →
    uyCoord g ((1 / (n : ℝ)) • toPlane γ.support[i₁]) 0 - backAllowance g ≤
      uyCoord g ((1 / (n : ℝ)) • toPlane γ.support[i₂]) 0

/-- The occurrence coordinate `c_{j,k}` of the center of row `k` on the wall `W_j` (Part V, Section
8.1): the first cut of `W_j` at
wall parameter `t = y_k - js - φ`, so that the nominal point `jA + (φ + t)B` has height `y_k`. -/
noncomputable def wallCenter {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) : ℝ :=
  copyCut π (gridRoad g n φ (true, j)) x (rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ)

/-- The cost `L_{j,k}(γ)` of a crossing `γ` from the vertex occurrence `a` of `W_j` to the vertex
occurrence `a'`
of `W_{j+1}` (Part V, (8.2)): `C_j(c_{j,k}, a) + Q_n(γ) - ψ_{j+1}(a') + ψ_j(a) + C_{j+1}(a',
  c_{j+1,k})`, with the
physical weights `x.1` paying for `γ`. -/
noncomputable def linkCost {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')) : ℝ :=
  correctedCost π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x) (a : ℝ) +
    walkExcess f.h n x.1 γ -
    gaugeAt π (gridRoad g n φ (true, j + 1)) x (a' : ℝ) +
    gaugeAt π (gridRoad g n φ (true, j)) x (a : ℝ) +
    correctedCost π (gridRoad g n φ (true, j + 1)) x (a' : ℝ) (wallCenter π φ (j + 1) k x)

/-- The signed link `X_{j,k}` (Part V, (8.2)): the infimum of `L_{j,k}(γ)` over all vertex
occurrences `a` on `W_j`,
`a'` on `W_{j+1}` and admissible crossings `γ` between them; `⊤` if there is no admissible crossing
  (an empty
minimization has value `+∞`, Part V, Section 4.3). -/
noncomputable def link {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) : EReal :=
  ⨅ (a : ℤ) (a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a'))
    (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x a a' γ : EReal)

/-- The link is at most the cost of any admissible crossing. -/
theorem link_le_linkCost {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) (a a' : ℤ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a'))
    (hγ : IsAdmissibleCrossing g n φ j k γ) :
    link π φ j k x ≤ (linkCost π φ j k x a a' γ : EReal) :=
  (iInf_le _ a).trans <| (iInf_le _ a').trans <| (iInf_le _ γ).trans <| iInf_le _ hγ

/-- With no admissible crossing the link is `⊤`. -/
theorem link_eq_top_of_forall_not_admissible {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n)
    (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    (h : ∀ (a a' : ℤ)
      (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
        ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')),
      ¬ IsAdmissibleCrossing g n φ j k γ) :
    link π φ j k x = ⊤ := by
  simp [link, h]

end AhlbergHoffman.Strict.Improvement
