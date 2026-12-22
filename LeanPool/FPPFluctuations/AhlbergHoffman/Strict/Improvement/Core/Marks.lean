/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access

/-!
# Exit marks, cuts at selected walls, pieces and their costs; marked cells

Source: Part V, Lemma 7.3 and Section 7.3 (Lemma 7.3, `access:selected-cuts`: marks at first exits,
terminal arcs, cuts on selected walls),
Part V, Section 8.2, (8.6) and (8.7) (`links:effective-gauge`, `links:piece-cost`), Part V, Section
8.3 (marked cells), Part V, Section 8.3 (cuts in the extraction), Part V, Section 8.3 (nearest
vertex). These are the objects of the extraction (Proposition 8.3, `links:extraction`); Section 8
statements about the comparison path,
its fine increments, its cuts and pieces are written with them.

Conventions. A lattice walk `γ : grid.Walk s₀ s₁` is read through its list of vertices `γ.support`
(length `γ.length + 1`);
"index" always means an index into `γ.support` (`getD` with the start `s₀` as default, never used
for an index `≤ γ.length`). The
paper's marks lie on the *continuous* walk (a mark at first exit may lie inside an edge); here marks
are the *vertices* reached first
at distance `≥ K` (resp. `≥ H`), i.e. the endpoint of the edge containing the continuous exit; the
two differ by at most one lattice step
(`≤ M/n` in scaled `(A,B)` coordinates), which the paper absorbs by taking `n` large (Part V,
Section 8, "lattice-edge rounding errors ... are absorbed
by taking `n` large"). Every partial definition returns an `Option` (`none` when the requested
object does not exist); no junk value
is used. Positions are scaled: the vertex `v` is at `(1/n) • toPlane v` in the plane, at `abPos g n
v` in `(A,B)` coordinates
(`ξ = abCoord g`, Part V, Section 3.2), `‖·‖` is the maximum norm of `Fin 2 → ℝ` ("the `(A,B)`
maximum norm", Part V, Proposition 8.3).

* `abPos`, `abDist`, `cellOf`: scaled `(A,B)` position, distance, and the unit cell `z + [0,1)²` of
a vertex (Part V, Section 7.1).
* `nearestVertex`: the lattice point nearest to a point of the plane (Part V, Section 8.3 and
Proposition 8.3: "a deterministic nearest vertex").
* `exitMark`: the `i`-th mark at first exit to distance `K` from the preceding mark (Part V, Lemma
7.3), mark `0` the start of `γ` (the
  "first mark"; "end fragments" are not marks).
* `terminalArcStart`: the last vertex before a mark at distance `≥ H` from it ("the last preceding
visit to the boundary of its
  `H`-square", Part V, Section 7.3); the terminal arc is the part of `γ` from there to the mark.
* `faceCoord`, `markFace`: the signed coordinates `v = ±ξ₁, ±ξ₂` and the entry face of a mark ("take
the first signed coordinate `v`
  with `v(x) - v(x_-) = H_m`", Part V, Section 7.3), in the order `+ξ₁, -ξ₁, +ξ₂, -ξ₂` of
  `Core/Access.lean` (`Face`).
* `markWall`, `wallOccurrences`, `markCut`, `markCutOccurrence`: the selected wall of the entry face
at the corner `b` of the mark cell
  (the "preselected wall", Part V, Section 8.3), the first vertex of the terminal arc on it ("the
  first meeting is a vertex", Part V, Section 7.3), and the first
  matching occurrence of that vertex in the local window of the wall ("use the first matching wall
  occurrence in its local window", Part V, Section 7.3).
* `segmentCost`, `segmentExcess`: the cost `τ(γ[i,j])` and the tilted excess `Q_n(γ[i,j])` of the
part of a walk between two indices (Part V, (3.2)).
* `effectiveGauge`, `pieceCost`: `ψTilde_W(x; xBar) = ψ_W(xBar) + R_W(xBar, x)` (Part V, Section
8.2) and the
normalized piece cost
  `c^cost = β⁻¹ {Q_n(γ) - ψTilde' + ψTilde}` (`(links:piece-cost)`, Part V, (8.6) and (8.7); the
  first form
  of the paper, with the signed wall costs
  `C(xBar, x)`, equals the second by additivity, which is the content of `pieceCost_telescope`).
* `inWindow`, `windowEdges`, `IsMarkedCell`, `maxMarkedCells`: marked cells of the unit-cell lattice
and `J_n/(C_K n³)` (Part V, Section 8.3).
* `maxCutExcessTail`: `max_π ∑_{z ∈ π} E_z 1{E_z > u}` over lattice walks of at most `L` steps in
the cell lattice (Part V, Section 8.3).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Positions, cells and nearest vertices -/

/-- The scaled `(A,B)` coordinates `ξ(v) = abCoord g ((1/n) • toPlane v)` of the lattice vertex `v`
(Part V, Section 3.2).
-/
noncomputable def abPos (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) : Fin 2 → ℝ :=
  abCoord g ((1 / (n : ℝ)) • toPlane v)

/-- The `(A,B)` maximum-norm distance `|ξ(v) - ξ(u)|_∞` of two lattice vertices in scaled space
(Part V, Proposition 8.3 and Section 8.3).
-/
noncomputable def abDist (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) : ℝ :=
  ‖abPos g n v - abPos g n u‖

/-- The integer lower corner `z` of the unit cell `z + [0,1)²` of `(A,B)` coordinates containing the
vertex `v` (Part V, Section 7.1: "a location
`y` lies in the cell of `z` iff `abCoord g ((1/n) • y) ∈ z + [0,1)²`"; Part V, Section 8.3: "let
  `b` be the lower corner of the mark cell"). -/
noncomputable def cellOf (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) : ℤ × ℤ :=
  (⌊abPos g n v 0⌋, ⌊abPos g n v 1⌋)

/-- A lattice vertex nearest (in the Euclidean norm of the plane, microscopic coordinates) to the
point `y`: coordinatewise
rounding (Part V, Proposition 8.3: "let `x_n^⋆` be a deterministic nearest vertex"; Part V,
  Section 8.3: "the nearest microscopic vertex to `n N a`"). Ties are broken
by `round` (half up), a fixed deterministic rule. -/
noncomputable def nearestVertex (y : Plane) : ℤ × ℤ := (round (y 0), round (y 1))

theorem abDist_self (g : RoadGeometry f) (n : ℕ+) (u : ℤ × ℤ) : abDist g n u u = 0 := by
  simp [abDist]

theorem abDist_comm (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) : abDist g n u v = abDist g n v u :=
by
  simp only [abDist]
  exact norm_sub_rev _ _

theorem abDist_nonneg (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) : 0 ≤ abDist g n u v :=
  norm_nonneg _

/-- The vertex lies in its own cell: `ξ(v) ∈ z + [0,1)²` for `z = cellOf g n v`. -/
theorem cellOf_spec (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) (i : Fin 2) :
    cellCoord (cellOf g n v) i ≤ abPos g n v i ∧ abPos g n v i < cellCoord (cellOf g n v) i + 1 :=
    by
  fin_cases i
  · exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  · exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- The nearest vertex is within `1/2` of the point in each coordinate. -/
theorem nearestVertex_coord (y : Plane) (i : Fin 2) :
    |toPlane (nearestVertex y) i - y i| ≤ 1 / 2 := by
  fin_cases i
  · have h := abs_sub_round (y 0)
    rw [abs_sub_comm] at h
    simpa [toPlane, nearestVertex] using h.trans (by norm_num)
  · have h := abs_sub_round (y 1)
    rw [abs_sub_comm] at h
    simpa [toPlane, nearestVertex] using h.trans (by norm_num)

/-! ### Exit marks, terminal arcs, entry faces -/

open Classical in
/-- The vertex index of the `i`-th mark of the walk `γ` at first exit to `(A,B)` distance `K` from
the preceding mark (Part V, Lemma 7.3:
"place successive marks on a continuous lattice walk at its first exits to max-distance `K` from the
preceding mark"; Part V, Section 8.3:
"the actual preliminary `K`-exit marks"). Mark `0` is the start of `γ`; mark `i + 1` is the least
  later vertex index at distance
`≥ K` from mark `i`; it is `none` if there is none (the walk ends first), and then every later mark
  is `none` too. The same
definition with `K = ϱ` is the fine exit partition of radius `ϱ` (Part V, Section 8.3). -/
noncomputable def exitMark (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
s₁) :
    ℕ → Option ℕ
  | 0 => some 0
  | i + 1 =>
      (exitMark g n K γ i).bind fun t =>
        if h : ∃ s, t < s ∧ s < γ.support.length ∧
            K ≤ abDist g n (γ.support.getD t s₀) (γ.support.getD s s₀)
        then some (Nat.find h) else none

open Classical in
/-- The index `e` of the last vertex before the vertex index `t` (a mark) at `(A,B)` distance `≥ H`
from it, the start of the
terminal arc (Part V, Section 7.3: "the last preceding visit to the boundary of its `H_m`-square");
  `none` if there is no such vertex. -/
noncomputable def terminalArcStart (g : RoadGeometry f) (n : ℕ+) (H : ℝ) {s₀ s₁ : ℤ × ℤ} (γ :
grid.Walk s₀ s₁)
    (t : ℕ) : Option ℕ :=
  if ∃ s, s < t ∧ H ≤ abDist g n (γ.support.getD s s₀) (γ.support.getD t s₀)
  then some (Nat.findGreatest
    (fun s => s < t ∧ H ≤ abDist g n (γ.support.getD s s₀) (γ.support.getD t s₀)) t)
  else none

/-- The signed coordinate `v` of a face, applied to a position `ξ`: `v = +ξ₁, -ξ₁, +ξ₂, -ξ₂` (Part
V, Section 7.3).
-/
def faceCoord : Face → (Fin 2 → ℝ) → ℝ
  | .plusXi₁, ξ => ξ 0
  | .minusXi₁, ξ => -ξ 0
  | .plusXi₂, ξ => ξ 1
  | .minusXi₂, ξ => -ξ 1

open Classical in
/-- The entry face of the mark at the vertex index `t` (Part V, Section 7.3: "take the first signed
coordinate `v` with `v(x) - v(x_-) = H_m`",
`x` the mark, `x_-` the start of its terminal arc): the first of `+ξ₁, -ξ₁, +ξ₂,
  -ξ₂` whose increase from `x_-` to `x` is `≥ H`
(at the vertex level the increase may exceed `H` by at most one lattice step). `none` if the
  terminal arc does not exist. If it
exists, `|ξ(x) - ξ(x_-)|_∞ ≥ H` so some signed coordinate increases by `≥ H`, and the value is
  `some`. -/
noncomputable def markFace (g : RoadGeometry f) (n : ℕ+) (H : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
s₁) (t : ℕ) :
    Option Face :=
  (terminalArcStart g n H γ t).bind fun e =>
    [Face.plusXi₁, Face.minusXi₁, Face.plusXi₂, Face.minusXi₂].find? fun v =>
      decide (H ≤ faceCoord v (abPos g n (γ.support.getD t s₀) - abPos g n (γ.support.getD e s₀)))

/-! ### Cuts on the selected wall -/

/-- The label of the selected wall of the entry face of the mark at the vertex index `t`, at the
lower corner `b` of the mark cell
(Part V, Section 8.3: "use the preselected wall for the entry face at every mark"; `selectedWall`
  of `Core/Access.lean`, the smallest index at a
tie, Part V, Section 7.3). `none` if the entry face does not exist. For the face `+ξ₁` it is a
  `B`-road to the left of the mark (Part V, Section 7.3). -/
noncomputable def markWall (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk
s₀ s₁) (t : ℕ)
    (x : World π.U (Bool × ℤ)) : Option (Bool × ℤ) :=
  (markFace g n (ap.H : ℝ) γ t).map fun face =>
    selectedWall π ap (cellOf g n (γ.support.getD t s₀)) face x

/-- The occurrence indices `u` of the grid road `ℓ` (phase `0`, world `x`) that are an occurrence of
the vertex `v` and lie in the
local window of the road at the corner `b` (`occurrenceWindow`: nominal levels within `H + 6` of
  `b_∥`, Part V, Section 7.3). -/
def wallOccurrences (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ) (ℓ : Bool × ℤ) (x : World
π.U (Bool × ℤ))
    (v : ℤ × ℤ) : Set ℤ :=
  {u | (copyWalk π (gridRoad g n 0 ℓ) x).val.1 u = v ∧ (u : ℝ) ∈ occurrenceWindow π ap.H b ℓ x}

open Classical in
/-- The vertex index of the cut of the mark at the vertex index `t` (Part V, Section 7.3: "one may
cut at a vertex on a selected wall within `H_m`
of each mark"; "the first meeting is a vertex"): the least index `c` of the terminal arc, `e ≤ c ≤
  t`, whose vertex is an occurrence
of the selected wall in its local window. `none` if there is no terminal arc, no entry face,
  or no such vertex (the last case is null
for large `n` by `markCut_exists`). -/
noncomputable def markCut (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
s₁) (t : ℕ)
    (x : World π.U (Bool × ℤ)) : Option ℕ :=
  (terminalArcStart g n (ap.H : ℝ) γ t).bind fun e =>
    (markWall π ap γ t x).bind fun ℓ =>
      if h : ∃ c, e ≤ c ∧ c ≤ t ∧
          (wallOccurrences π ap (cellOf g n (γ.support.getD t s₀)) ℓ x (γ.support.getD c
          s₀)).Nonempty
      then some (Nat.find h) else none

open Classical in
/-- The occurrence index, on the selected wall `ℓ` of the mark at `t`, of the vertex at the index
`c` of `γ` (Part V, Section 7.3: "use the first
matching wall occurrence in its local window"): the least element of `wallOccurrences`,
  `none` if that set has no least element
(in particular if it is empty; at the cut index returned by `markCut` it is nonempty and has a
  least element, since the nominal clock
is proper, so only finitely many occurrences lie in the window). -/
noncomputable def markCutOccurrence (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ :
grid.Walk s₀ s₁)
    (t c : ℕ) (ℓ : Bool × ℤ) (x : World π.U (Bool × ℤ)) : Option ℤ :=
  if h : ∃ u, IsLeast (wallOccurrences π ap (cellOf g n (γ.support.getD t s₀)) ℓ x (γ.support.getD c
  s₀)) u
  then some h.choose else none

/-! ### Piece costs -/

/-- The cost `τ(γ[i,j])` of the part of `γ` between the vertex indices `i ≤ j`: the sum of the
weights of the darts `i, …, j - 1`
with multiplicity (`walkCost` of the part; for `j ≤ i` the empty sum `0`). -/
noncomputable def segmentCost (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) : ℝ :=
  (((γ.darts.drop i).take (j - i)).map fun d => (ω ⟨d.edge, d.edge_mem⟩ : ℝ)).sum

/-- `Q_n(γ[i,j])`: the tilted excess `τ(γ[i,j]) - λ_n h(y - x)` of the part of `γ` between the
vertex indices `i ≤ j` (Part V, (3.2); as
`walkExcess`, in microscopic units, `x, y` the vertices at the indices `i, j`). -/
noncomputable def segmentExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ :
grid.Walk s₀ s₁)
    (i j : ℕ) : ℝ :=
  segmentCost ω γ i j - tilt n * h (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀))

/-- The effective gauge `ψTilde_W(u; xBar) = ψ_W(xBar) + R_W(xBar, u)` of the cut at occurrence `u`
of the grid road `ℓ` with datum `xBar`
on the same road (`(links:effective-gauge)`, Part V, Section 8.2): the gauge at the datum plus the
  signed raw excess from the datum to the cut. -/
noncomputable def effectiveGauge (π : RoadPair P g n) (ℓ : Bool × ℤ) (x : World π.U (Bool × ℤ))
(xbar u : ℝ) : ℝ :=
  gaugeAt π (gridRoad g n 0 ℓ) x xbar +
    signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 ℓ) x) xbar u

/-- The normalized cost `c^cost = β⁻¹ {Q_n(γ[i,j]) - ψTilde' + ψTilde}` of the piece of `γ`
between vertex indices `i ≤ j`
(`(links:piece-cost)`, Part V, (8.6) and (8.7)): `Q_n` of the piece, minus the effective gauge
  `ψTilde'
  = ψTilde_{ℓ'}(u'; xBar')` of the terminal cut (occurrence `u'`
on the road `ℓ'`, datum `xBar'`), plus that `ψTilde = ψTilde_ℓ(u; xBar)` of the initial cut. `β =
  π.value`. -/
noncomputable def pieceCost (π : RoadPair P g n) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) (ℓ
ℓ' : Bool × ℤ)
    (x : World π.U (Bool × ℤ)) (u u' xbar xbar' : ℝ) : ℝ :=
  (π.value)⁻¹ * (segmentExcess f.h n x.1 γ i j - effectiveGauge π ℓ' x xbar' u' + effectiveGauge π ℓ
  x xbar u)

/-! ### Marked cells -/

/-- The vertex `v` lies in the enlargement of the cell `z₀` by `CK`: its scaled `(A,B)` coordinates
lie in
`z₀ + [-CK, CK + 1)²` (Part V, Section 8.3). -/
def inWindow (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z₀ : ℤ × ℤ) (v : ℤ × ℤ) : Prop :=
  ∀ i : Fin 2, cellCoord z₀ i - (CK : ℝ) ≤ abPos g n v i ∧ abPos g n v i < cellCoord z₀ i + (CK : ℝ)
  + 1

/-- The bonds confined to the enlargement: both endpoints are in it (as `boxEdges` in
`Core/Access.lean`).
-/
def windowEdges (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z₀ : ℤ × ℤ) : Set Edge :=
  {e | ∀ v ∈ (e : Sym2 (ℤ × ℤ)), inWindow g n CK z₀ v}

/-- A marked cell (Part V, Section 8.3): in the enlargement of the cell `z₀` by the fixed radius
`C_K`, a vertex pair `x, y` has a walk confined to
the enlargement (`restrictedPassage` over `windowEdges`) of cost less than `n μ(y - x) - n^ξ` in
  scaled positions, that is
`μ(toPlane y - toPlane x) - n^ξ` in lattice units, `ξ = 9/10` (Part V, (8.14)). A finite-range
  event: it depends only on the weights of the
bonds of the enlargement. -/
def IsMarkedCell (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (z₀ : ℤ × ℤ) (ω : Config) : Prop :=
  ∃ x y : ℤ × ℤ, inWindow g n CK z₀ x ∧ inWindow g n CK z₀ y ∧
    restrictedPassage ω (windowEdges g n CK z₀) x y <
      ENNReal.ofReal (μ.val (toPlane y - toPlane x) - (n : ℝ) ^ (9 / 10 : ℝ))

open Classical in
/-- `max_{π ∈ 𝒫_L} ∑_{z₀ ∈ π} 1{z₀ marked}` (Part V, Section 8.3: `J_n = C_K n³ max_{π ∈ 𝒫_{⌈AN⌉}}
∑_{z₀ ∈ π} 1_{z₀ marked}`, "sites in this
sum are counted once"): the supremum over the lattice walks `β` of at most `L` steps from the
  origin of the cell lattice `ℤ²` of the
number of distinct marked cells on `β` (in `ℝ≥0∞`). -/
noncomputable def maxMarkedCells (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (ω : Config) (L : ℕ) : ℝ≥0∞
:=
  ⨆ (y : ℤ × ℤ) (β : grid.Walk 0 y) (_ : β.length ≤ L),
    ∑ z₀ ∈ β.support.toFinset, if IsMarkedCell g n CK z₀ ω then (1 : ℝ≥0∞) else 0

open Classical in
/-- `max_{π ∈ 𝒫_L} ∑_{z ∈ π} E_z 1{E_z > u}` with `E_z = cutExcess π ap z x` (Part V, Section 8.3:
`D_n^*`, sites counted once): the
supremum over the lattice walks `β` of at most `L` steps from the origin of the cell lattice of the
  sum over the distinct cells of
`β` of the cut excess exceeding `u` (in `ℝ≥0∞`). -/
noncomputable def maxCutExcessTail (π : RoadPair P g n) (ap : AccessParams) (x : World π.U (Bool ×
ℤ)) (u : ℝ) (L : ℕ) :
    ℝ≥0∞ :=
  ⨆ (y : ℤ × ℤ) (β : grid.Walk 0 y) (_ : β.length ≤ L),
    ∑ z ∈ β.support.toFinset, if ENNReal.ofReal u < cutExcess π ap z x then cutExcess π ap z x else
    0

/-! ### Basic lemmas -/

theorem exitMark_zero (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) :
    exitMark g n K γ 0 = some 0 := rfl

/-- Once a mark does not exist, no later mark exists. -/
theorem exitMark_succ_eq_none_of_none (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ :
grid.Walk s₀ s₁)
    {i : ℕ} (h : exitMark g n K γ i = none) : exitMark g n K γ (i + 1) = none := by
  simp [exitMark, h]

/-- The `(i+1)`-st mark is the first later vertex at distance `≥ K` from the `i`-th mark (it lies on
the walk, is later, is at
distance `≥ K`, and every vertex strictly between the two marks is at distance `< K` from the
  `i`-th mark). -/
theorem exitMark_succ_spec (g : RoadGeometry f) (n : ℕ+) (K : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀
s₁) {i s : ℕ}
    (h : exitMark g n K γ (i + 1) = some s) :
    ∃ t, exitMark g n K γ i = some t ∧ t < s ∧ s < γ.support.length ∧
      K ≤ abDist g n (γ.support.getD t s₀) (γ.support.getD s s₀) ∧
      ∀ s', t < s' → s' < s → abDist g n (γ.support.getD t s₀) (γ.support.getD s' s₀) < K := by
  classical
  simp only [exitMark] at h
  cases hi : exitMark g n K γ i with
  | none => simp [hi] at h
  | some t =>
    rw [hi] at h
    simp only [Option.bind_some] at h
    split_ifs at h with hex
    · obtain rfl := Option.some.inj h
      obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
      refine ⟨t, rfl, h1, h2, h3, fun s' hs' hlt => ?_⟩
      by_contra hcon
      have := Nat.find_min hex hlt
      exact this ⟨hs', lt_trans hlt h2, not_lt.1 hcon⟩

/-- The terminal arc: the start `e` of the terminal arc of the mark `t` is before `t`, at distance
`≥ H` from it, and every
later vertex before `t` is at distance `< H` from it. -/
theorem terminalArcStart_spec (g : RoadGeometry f) (n : ℕ+) (H : ℝ) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk
s₀ s₁) {t e : ℕ}
    (h : terminalArcStart g n H γ t = some e) :
    e < t ∧ H ≤ abDist g n (γ.support.getD e s₀) (γ.support.getD t s₀) ∧
      ∀ s, e < s → s < t → abDist g n (γ.support.getD s s₀) (γ.support.getD t s₀) < H := by
  classical
  simp only [terminalArcStart] at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    obtain ⟨s, hs⟩ := hex
    have hP := Nat.findGreatest_spec (P := fun s => s < t ∧ H ≤ abDist g n (γ.support.getD s s₀)
    (γ.support.getD t s₀))
      (le_of_lt hs.1) hs
    refine ⟨hP.1, hP.2, fun s' hs' hlt => ?_⟩
    by_contra hcon
    have := Nat.le_findGreatest (P := fun s => s < t ∧ H ≤ abDist g n (γ.support.getD s s₀)
    (γ.support.getD t s₀))
      (le_of_lt hlt) ⟨hlt, not_lt.1 hcon⟩
    omega

/-- The cut of a mark lies in its terminal arc: `e ≤ c ≤ t` for the start `e` of the terminal arc,
and its vertex is an occurrence of the
selected wall in the window. -/
theorem markCut_spec (π : RoadPair P g n) (ap : AccessParams) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁)
{t c : ℕ}
    (x : World π.U (Bool × ℤ)) (h : markCut π ap γ t x = some c) :
    ∃ e ℓ, terminalArcStart g n (ap.H : ℝ) γ t = some e ∧ markWall π ap γ t x = some ℓ ∧ e ≤ c ∧ c ≤
    t ∧
      (wallOccurrences π ap (cellOf g n (γ.support.getD t s₀)) ℓ x (γ.support.getD c s₀)).Nonempty
      := by
  classical
  simp only [markCut] at h
  cases he : terminalArcStart g n (ap.H : ℝ) γ t with
  | none => simp [he] at h
  | some e =>
    rw [he] at h
    simp only [Option.bind_some] at h
    cases hl : markWall π ap γ t x with
    | none => simp [hl] at h
    | some ℓ =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      split_ifs at h with hex
      · obtain rfl := Option.some.inj h
        obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
        exact ⟨e, ℓ, rfl, rfl, h1, h2, h3⟩

theorem segmentCost_self (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i : ℕ) :
    segmentCost ω γ i i = 0 := by
  simp [segmentCost]

theorem segmentCost_nonneg (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) :
    0 ≤ segmentCost ω γ i j :=
  List.sum_nonneg fun x hx => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
    exact NNReal.coe_nonneg _

theorem segmentExcess_self (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk
s₀ s₁) (i : ℕ) :
    segmentExcess h n ω γ i i = 0 := by
  simp [segmentExcess, segmentCost]

end AhlbergHoffman.Strict.Improvement
