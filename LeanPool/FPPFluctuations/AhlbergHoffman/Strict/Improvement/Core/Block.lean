/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links

/-!
# The path used for comparison, the choice of intersections and the block price

Source: Part V, Section 9.5 (Section 9: `block:crossing-path`, `block:ends`, `block:paste`,
`block:estimate`).

We improve an `A`-road; the `B`-road is the same construction for the swapped pair
(`Core/Swap.lean`). Throughout,
`π` is a pair, `β = π.value`, `φ` is a deterministic phase (nothing here requires `φ ∈ Φ`: the phase
set is chosen by
the user of these definitions) and `ξ = abCoord g` are the coordinates of scaled space `n⁻¹ ℤ²`, so
that
`y = (uyCoord g · ) 1 = s ξ₁ + ξ₂` (Part V, Section 9). An edge is located at its midpoint `n⁻¹ •
edgeMidpoint e`. All indices
are those of the original scale.

## Completions and labels (Part V, Section 9.3)

There is one master world over the label type `BlockLabel = Completion × Option (Bool × ℤ)`. For a
completion `κ`
the label `(κ, some ℓ)` carries the inputs (a private array and a private copy of the edge weights)
of the grid road
with label `ℓ` in that completion, and `(κ, none)` carries the fresh iid weights of the completion
(its `Config`
component; its private-sample component is unused). `completionWorld` turns the master world into
the product
environment of one completion: the retained physical weights, fresh iid weights elsewhere, and the
roads' own
labels. In an alternative (`offer`) completion the longitudinal road `G` keeps its primary label
(Part V, Section 9.3).

## The primary path (Part V, Section 9.1)

For `j : ℤ` let `c_j = (gj, wj)` be the canonical intersection of `G` (nominal line `ξ₂ = 0`) and
the wall `W_j`
(origin `jA + φB`) in the primary completion, as the pair of occurrence indices (on `G`, on `W_j`);
it is `none` if
the canonical pair does not exist. With the rows `y = (j + 7/16)s`, `(j + 9/16)s`, both on the mesh
`σ = s/8000`
(row indices `8000 j + 3500`, `8000 j + 4500`):

* `rowPrice` is the unnormalized corrected cost `L_∓` of the physical path "walk on `W_j` from `c_j`
to the
  minimizing crossing, take the crossing, walk on `W_{j+1}` to `c_{j+1}`", with the label of `W_j`
  at `c_j` and
  that of `W_{j+1}` at `c_{j+1}` (a path `x → x'` has corrected cost `Q_n(π) + ψ(x) - ψ(x')`, Part
  V, Section 9.1). Writing
  `C(u, u') = Q(u, u') - ψ(u') + ψ(u)` for `correctedCost`, the definition of `linkCost` (Part V,
  (8.2)) gives
  `linkCost = Q_j(center_j → a) + Q(γ) + Q_{j+1}(a' → center_{j+1}) + ψ_j(center_j) -
  ψ_{j+1}(center_{j+1})`.
  Since `Q_j(c_j → a) = Q_j(c_j → center_j) + Q_j(center_j → a)` and likewise on `W_{j+1}`, the
  corrected cost of the
  physical path is `C_j(c_j, center_j) + linkCost + C_{j+1}(center_{j+1}, c_{j+1})`, which is the
  formula used
  ("`(links:definition)` telescopes against the two physical wall trips"; the remaining corrected
  signed intervals are
  those from the initial node to its row center and from the other row center to the terminal node).
  Minimizing over
  the crossing replaces `linkCost` by `link`.
* `longPrice` is `B_j`, the corrected cost of the forward portion of `G` between the same
occurrences, again with the
  wall labels at `c_j, c_{j+1}`: `Q_G(g_j, g_{j+1}) + ψ_{W_j}(c_j) - ψ_{W_{j+1}}(c_{j+1})`.
* `crossingPrice = min(B_j, L_-, L_+)` and `crossingCost = Z_j = β⁻¹ crossingPrice`. The tie rule of
the paper (`G`
  first, then the lower row) chooses the path and does not change the value.

Prices are `EReal`: a missing node makes the minimization empty and the price `⊤` (the empty-minimum
convention of
Part V, Section 4.3; the event is null for large `n`, shown separately). `crossingCost` takes
`toReal`; `toReal ⊤ = 0`, so this branch
and the equally null branch `⊥` produce a junk value `0` only on the null event where a canonical
intersection is
missing or a link is infinite. Off it the three prices are finite.

## The selected ends (Part V, (9.3) and Section 9.2)

With `R = 4L`, `a₁ = 12L`, `b = 24L`: `endSum h₀ = K_{h₀} = ∑_{|i - h₀| ≤ R} Z_i⁺`, and `t_m` is the
one of
`m b`, `m b + a₁` with the smaller `K` (the earlier index on equality).

## The alternative path (Part V, Section 9.3)

For `(t, u') = pairEnds L m p` (one of the four deterministic cut pairs), `l = t + 1`, `k = u' - 1`,
the columns
`l ≤ j < k` use the rows `y_j = f_t(j)`. The alternative completion retains the physical weights in
the union of the
two end windows and the strip `|y - f_t(ξ₁)| ≤ s`. `offerPrice` is the corrected cost of the
physical path
"`G` from `c_t` to `b_l`, wall `l` to the minimizing crossing at `y_l`, the successive minimizing
crossings joined
along the common walls, wall `k` to `b_k`, `G` to `c_{u'}`" with the primary endpoint labels at
`c_t` and `c_{u'}`
(that is, `Q_n` of the path plus `ψ_{W_t}(c_t) - ψ_{W_{u'}}(c_{u'})`). With `a_j, γ_j, a'_j` the
minimizing crossing
of column `j` and `center_j(r) = wallCenter j r`, the raw cost of the path is
```
Q_G(g_t, g_{b_l}) + Q_l(b_l → a_l) + ∑_{j=l}^{k-1} Q(γ_j) + ∑_{j=l+1}^{k-1} Q_j(a'_{j-1} → a_j)
  + Q_k(a'_{k-1} → b_k) + Q_G(g_{b_k}, g_{u'}).
```
Split each wall trip at the row centers and use the formula for `linkCost`; the terms `ψ_j(a_j)`,
`ψ_{j+1}(a'_j)` do
not occur, and the gauges at the row centers collect to
`-ψ_l(center_l(r_l)) + ∑_{j=l+1}^{k-1}(ψ_j(center_j(r_{j-1})) - ψ_j(center_j(r_j))) +
ψ_k(center_k(r_{k-1}))`, which is
exactly what the `correctedCost` terms of the intermediate and end walls contribute, while the two
gauges at `b_l`,
`b_k` cancel. This gives the formula of `offerPrice` (a sum of real terms and the `EReal` sum of the
links), equal to
the raw cost of the physical alternative plus `ψ_{W_t}(c_t) - ψ_{W_{u'}}(c_{u'})`. The
`G`-occurrence coordinates of
the primary nodes `c_t, c_{u'}` are carried to the walk of `G` in the alternative environment by
`longShift`: within two
nominal units of the ends, `G`'s walk, occurrence parameters and own gauges coincide with the
primary ones up to
re-indexing (Part V, Section 9.3; shown separately), and occurrence labels are normalized at nominal
level `0`, so the same local
occurrence has different indices in the two environments.

## The block price (Part V, Sections 9.3 and 9.4)

`blockPrice = V_m = min(∑_{i ∈ [t_m, t_{m+1})} Z_i, U(t_m, t_{m+1}))`, where `U(t, u') = offerCost`
is the normalized
alternative cost for the selected pair.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Block parameters -/

/-- The radius `R = 4L` of the sums `K_{h₀}` (Part V, (9.3)). -/
def blockR (L : ℕ) : ℤ := 4 * L

/-- The shift `a₁ = 12L` between the two possible cut indices near `m b` (Part V, (9.3)). -/
def blockShift (L : ℕ) : ℤ := 12 * L

/-- The block length `b = 24L` (Part V, (9.3)). -/
def blockLength (L : ℕ) : ℤ := 24 * L

/-! ### Completions and labels -/

/-- The completions of the master world (Part V, Section 9.3): the primary product environment, and
the
alternative environment `offer m p` of the block `m` with the cut pair `p ∈ Fin 4` (see
  `pairEnds`). -/
inductive Completion : Type
  /-- The primary completion: physical weights in `|ξ₂| ≤ 3s/5`, fresh iid weights elsewhere (Part
  V, Section 9).
  -/
  | primary : Completion
  /-- The alternative completion for the block `m` and the cut pair number `p` (Part V, Section
  9.3).
  -/
  | offer (m : ℤ) (p : Fin 4) : Completion
  deriving DecidableEq

/-- The labels of the master world: `(κ, some ℓ)` carries the inputs of the road with grid label `ℓ`
in the
completion `κ`, and `(κ, none)` the fresh iid weights of `κ` (its `Config` component; the
  private-sample component
is unused). -/
abbrev BlockLabel : Type := Completion × Option (Bool × ℤ)

/-- The master label read by the grid road with label `ℓ` in the completion `κ`: its own label in
the primary
completion; in an alternative completion its own label too, except for the longitudinal road `G`
  (label
`(false, 0)`), which keeps its primary label ("Use `G`'s original private array", Part V,
  Section 9.3). -/
def completionLabel : Completion → Bool × ℤ → BlockLabel
  | .primary, ℓ => (.primary, some ℓ)
  | .offer m p, ℓ => if ℓ = (false, 0) then (.primary, some (false, 0)) else (.offer m p, some ℓ)

/-- The two cut indices of the pair number `p ∈ Fin 4` of the block `m` (Part V, Section 9.3):
`t = m b + a₁ (p / 2) ∈ {m b, m b + a₁}` and `u' = (m + 1) b + a₁ (p % 2) ∈ {(m+1) b,
  (m+1) b + a₁}`. So
`p = 2 e + e'` enumerates `(t, u')` by `(e, e') ∈ {0,1}²`. -/
def pairEnds (L : ℕ) (m : ℤ) (p : Fin 4) : ℤ × ℤ :=
  (m * blockLength L + blockShift L * ((p.val / 2 : ℕ) : ℤ),
    (m + 1) * blockLength L + blockShift L * ((p.val % 2 : ℕ) : ℤ))

/-- The row function `f_t(x) = s (l + (x - l + 1) / 4)` with `l = t + 1` (Part V, (9.5),
`block:rows`).
-/
noncomputable def offerRow (g : RoadGeometry f) (t : ℤ) (x : ℝ) : ℝ :=
  (g.s : ℝ) * (((t : ℝ) + 1) + (x - ((t : ℝ) + 1) + 1) / 4)

/-- The physical edges retained in a completion (Part V, Section 9, (9.5) and (9.6)), by the
position
`ξ = abCoord g (n⁻¹ • midpoint)` of the edge midpoint in scaled space and `y = s ξ₁ + ξ₂`: in the
  primary completion
those with `|ξ₂| ≤ 3s/5`; in the alternative completion for `(t, u') = pairEnds L m p` those with
`|ξ₁ - t| ≤ L`, or `|ξ₁ - u'| ≤ L`, or `|y - f_t(ξ₁)| ≤ s`. -/
noncomputable def retainedEdges (g : RoadGeometry f) (n : ℕ+) (L : ℕ) : Completion → Set Edge
  | .primary =>
      {e | |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1| ≤ 3 * (g.s : ℝ) / 5}
  | .offer m p =>
      {e | |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 0 - ((pairEnds L m p).1 : ℝ)| ≤ (L : ℝ) ∨
        |abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 0 - ((pairEnds L m p).2 : ℝ)| ≤ (L : ℝ) ∨
        |uyCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 1 -
            offerRow g (pairEnds L m p).1 (abCoord g ((1 / (n : ℝ)) • edgeMidpoint e) 0)| ≤ (g.s :
            ℝ)}

/-- The product environment of the completion `κ` in the master world `x` (Part V, Section 9.3): the
physical weights retained by `retainedEdges` and the completion's fresh iid weights `(x.2 (κ,
  none)).2` elsewhere;
the grid road with label `ℓ` reads the master label `completionLabel κ ℓ`. -/
noncomputable def completionWorld (π : RoadPair P g n) (L : ℕ) (κ : Completion)
    (x : World π.U BlockLabel) : World π.U (Bool × ℤ) :=
  (mixConfig (retainedEdges g n L κ) x.1 (x.2 (κ, none)).2, fun ℓ => x.2 (completionLabel κ ℓ))

/-! ### The primary path -/

/-- The prepared longitudinal road `G` on `ξ₂ = 0` (Part V, Section 9); `gridRoad` does not use the
phase for an
`A`-road. -/
noncomputable def longRoad (g : RoadGeometry f) (n : ℕ+) : RoadCopy (Bool × ℤ) :=
  gridRoad g n 0 (false, 0)

/-- The prepared transverse wall `W_j` with origin `jA + φB` (Part V, Section 9). -/
noncomputable def wall (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j : ℤ) : RoadCopy (Bool × ℤ) :=
  gridRoad g n φ (true, j)

/-- The primary node `c_j` (Part V, Section 9.1): the canonical intersection (Part V, Section 4.1)
of `G` and `W_j`, nominally
at `jA`, in the primary completion, as the pair (occurrence index on `G`, occurrence index on
  `W_j`); `none` if the
canonical pair does not exist. -/
noncomputable def primaryNode (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
BlockLabel) :
    Option (ℤ × ℤ) :=
  crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) (completionWorld π L
  .primary x)

/-- The row index (on the mesh `σ = s/8000`, i.e. `rowHeight g k = k σ`) of the row `y = (j + 7/16)
s`
(`upper = false`) or `y = (j + 9/16) s` (`upper = true`) of the column `j` (Part V, Section 9.1). -/
def primaryRow (j : ℤ) (upper : Bool) : ℤ := 8000 * j + if upper then 4500 else 3500

/-- The unnormalized corrected cost `L_∓` of the physical path `W_j : c_j → x`, the minimizing
crossing at the row
`primaryRow j upper`, `W_{j+1} : x' → c_{j+1}`, with the wall labels at `c_j, c_{j+1}`
(Part V, Section 9.1). In telescoped form (see the module docstring) it is
`C_j(c_j, center_j) + X_{j,k} + C_{j+1}(center_{j+1}, c_{j+1})` with `X =
  link`: "`(links:definition)` telescopes
against the two physical wall trips" (Part V, Section 9.1). `⊤` if a node is missing (empty
  minimization, Part V, Section 4.3; a null event). -/
noncomputable def rowPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (x : World π.U BlockLabel) : EReal :=
  match primaryNode π L φ j x, primaryNode π L φ (j + 1) x with
  | some (_, wj), some (_, wj') =>
      (correctedCost π (wall g n φ j) (completionWorld π L .primary x) (wj : ℝ)
          (wallCenter π φ j (primaryRow j upper) (completionWorld π L .primary x)) : EReal) +
        link π φ j (primaryRow j upper) (completionWorld π L .primary x) +
        (correctedCost π (wall g n φ (j + 1)) (completionWorld π L .primary x)
          (wallCenter π φ (j + 1) (primaryRow j upper) (completionWorld π L .primary x)) (wj' : ℝ) :
          EReal)
  | _, _ => ⊤

/-- The unnormalized corrected cost `B_j` of the forward portion of `G` between the occurrences of
`c_j` and
`c_{j+1}`, with the wall labels at the two nodes (Part V, Section 9.1): the forward excess of `G`
  plus
`ψ_{W_j}(c_j) - ψ_{W_{j+1}}(c_{j+1})`. The paper asserts that consecutive `c_j` are ordered on `G`
  (Part V, Section 9.1), so the
portion is forward. `⊤` if a node is missing. -/
noncomputable def longPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
: EReal :=
  match primaryNode π L φ j x, primaryNode π L φ (j + 1) x with
  | some (gj, wj), some (gj', wj') =>
      ((forwardExcess f.h n (completionWorld π L .primary x).1
          (copyWalk π (longRoad g n) (completionWorld π L .primary x)) gj gj' +
        gaugeAt π (wall g n φ j) (completionWorld π L .primary x) wj -
        gaugeAt π (wall g n φ (j + 1)) (completionWorld π L .primary x) wj' : ℝ) : EReal)
  | _, _ => ⊤

/-- The unnormalized price `β Z_j = min(B_j, L_-, L_+)` of the column `j` (Part V, Section 9.1). The
paper's tie rule
(`G` first, then the lower row) chooses the path and does not affect this value. -/
noncomputable def crossingPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
BlockLabel) :
    EReal :=
  min (longPrice π L φ j x) (min (rowPrice π L φ j false x) (rowPrice π L φ j true x))

/-- The normalized cost `Z_j = β⁻¹ min(B_j, L_-, L_+)` of the column `j` (Part V, Section 9.1).

Note: `toReal` sends `⊤` and `⊥` to `0`. A price is `⊤` only if a canonical intersection or an
  admissible
crossing is missing, and `⊥` only if an infimum of links is unbounded below; both are null events,
  outside of which
the minimum of the three prices is finite and `crossingCost` is the paper's `Z_j`. -/
noncomputable def crossingCost (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
BlockLabel) : ℝ :=
  (crossingPrice π L φ j x).toReal / π.value

/-- `K_{h₀} = ∑_{|i - h₀| ≤ R} Z_i⁺`, `R = 4L` (Part V, (9.3)). -/
noncomputable def endSum (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) (x : World π.U BlockLabel) :
ℝ :=
  ∑ i ∈ Finset.Icc (h₀ - blockR L) (h₀ + blockR L), max (crossingCost π L φ i x) 0

/-- Whether the second of the two possible indices near `m b` is selected: `1` if `K_{m b + a₁} <
K_{m b}`, else
`0` (the earlier index on equality; Part V, (9.3)). -/
noncomputable def selectedBit (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) : ℕ :=
  if endSum π L φ (m * blockLength L) x ≤ endSum π L φ (m * blockLength L + blockShift L) x then 0
  else 1

/-- The selected cut index `t_m = argmin_{h₀ ∈ {m b, m b + a₁}} K_{h₀}`, the earlier index on
equality
(Part V, (9.3)). -/
noncomputable def selectedEnd (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) : ℤ :=
  if endSum π L φ (m * blockLength L) x ≤ endSum π L φ (m * blockLength L + blockShift L) x then
    m * blockLength L
  else m * blockLength L + blockShift L

/-- The number `p ∈ Fin 4` of the cut pair `(t_m, t_{m+1})` (`pairEnds L m p = (t_m, t_{m+1})`,
`p = 2 e_m + e_{m+1}` with the selection bits `e`; Part V, Section 9.3). -/
noncomputable def selectedPair (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) :
    Fin 4 :=
  ⟨2 * selectedBit π L φ m x + selectedBit π L φ (m + 1) x, by
    have h₁ : selectedBit π L φ m x ≤ 1 := by unfold selectedBit; split_ifs <;> omega
    have h₂ : selectedBit π L φ (m + 1) x ≤ 1 := by unfold selectedBit; split_ifs <;> omega
    omega⟩

/-! ### The alternative path -/

/-- The local intersection `b_j` of `G` and the wall `W_j` in the alternative completion `offer m p`
(Part V, Section 9.3, `b_l, b_k` for `j = l, k`), as the pair (occurrence index on `G`,
  on `W_j`); `none` if there is
none. The walls use the completion's fresh private arrays and `G` its primary one. -/
noncomputable def offerNode (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4) (j : ℤ)
    (x : World π.U BlockLabel) : Option (ℤ × ℤ) :=
  crossingVertex π (longRoad g n) (wall g n φ j) ((j : ℝ) • directionA g) (completionWorld π L
  (.offer m p) x)

/-- The row index (mesh `σ = s/8000`) of the row `y_j = f_t(j)` of the column `j`, `l = t + 1`:
`8000 l +
2000 (j - l + 1)` (Part V, (9.5); see `rowHeight_offerRowIndex`). -/
def offerRowIndex (t j : ℤ) : ℤ := 8000 * (t + 1) + 2000 * (j - (t + 1) + 1)

/-- The occurrence-coordinate offset of the long road `G` between the completion `κ` and the primary
completion near
the nominal level `e` (Part V, Section 9.3): the difference of the occurrence coordinates of the
  first cut at level
`e - 1` in the two walks of `G`. Within two nominal units of an end `e ∈ {t, u'}` of an offer the
  two walks of `G` agree
up to re-indexing (shown separately), and this offset is the re-indexing: occurrence labels of a
  parametrized walk are
normalized at nominal level `0`, so the same local occurrence has different indices in the two
  completions. -/
noncomputable def longShift (π : RoadPair P g n) (L : ℕ) (κ : Completion) (e : ℤ) (x : World π.U
BlockLabel) : ℝ :=
  copyCut π (longRoad g n) (completionWorld π L κ x) ((e : ℝ) - 1) -
    copyCut π (longRoad g n) (completionWorld π L .primary x) ((e : ℝ) - 1)

/-- The unnormalized price `β U(t, u')` of the alternative path for `(t, u') = pairEnds L m p`, `l =
t + 1`,
`k = u' - 1` (Part V, Section 9.3): the corrected cost of the physical path "`G` from `c_t` to
  `b_l`; wall `l` to
the minimizing crossing at `y_l`; the successive minimizing crossings (column `j`, row `y_j`, `l ≤
  j < k`) joined
along the common walls; wall `k` to `b_k`; `G` to `c_{u'}`" with the primary endpoint labels at
  `c_t, c_{u'}`, in
telescoped form (derivation in the module docstring):
```
ψ_{W_t}(c_t)^P + Q_G^O(g_t, g_{b_l}) - ψ_l(b_l) + C_l(b_l, center_l(r_l))
  + ∑_{j=l}^{k-1} X_{j,r_j} + ∑_{j=l+1}^{k-1} C_j(center_j(r_{j-1}), center_j(r_j))
  + C_k(center_k(r_{k-1}), b_k) + ψ_k(b_k) + Q_G^O(g_{b_k}, g_{u'}) - ψ_{W_{u'}}(c_{u'})^P,
```
where `^P` is read in the primary completion and everything else in the alternative one `xO`,
  `X_{j,r} = link`,
`r_j = offerRowIndex t j`, `center_j(r) = wallCenter j r`. It equals the raw cost of the physical
  alternative plus
`ψ_{W_t}(c_t) - ψ_{W_{u'}}(c_{u'})`. The primary `G`-occurrence coordinates `g_t, g_{u'}` of `c_t,
  c_{u'}` are carried
to `G`'s walk in `xO` by adding `longShift` at the level `t` resp. `u'`: the two walks of `G` agree
  near the ends only up
to re-indexing (Part V, Section 9.3). `⊤` if one of the four nodes is missing (a null event).

The paper takes `L ≥ 10`, so that `k - l ≥ b - 2 > 0`; nothing here uses it. -/
noncomputable def offerPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (x : World π.U BlockLabel) : EReal :=
  match primaryNode π L φ (pairEnds L m p).1 x, primaryNode π L φ (pairEnds L m p).2 x,
      offerNode π L φ m p ((pairEnds L m p).1 + 1) x, offerNode π L φ m p ((pairEnds L m p).2 - 1) x
      with
  | some (gt, wt), some (gu, wu), some (gl, wl), some (gk, wk) =>
      (( gaugeAt π (wall g n φ (pairEnds L m p).1) (completionWorld π L .primary x) wt +
          forwardExcess f.h n (completionWorld π L (.offer m p) x).1
            (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x))
            ((gt : ℝ) + longShift π L (.offer m p) (pairEnds L m p).1 x) gl -
          gaugeAt π (wall g n φ ((pairEnds L m p).1 + 1)) (completionWorld π L (.offer m p) x) wl +
          correctedCost π (wall g n φ ((pairEnds L m p).1 + 1)) (completionWorld π L (.offer m p) x)
          (wl : ℝ)
            (wallCenter π φ ((pairEnds L m p).1 + 1) (offerRowIndex (pairEnds L m p).1 ((pairEnds L
            m p).1 + 1))
              (completionWorld π L (.offer m p) x)) : ℝ) : EReal) +
        (∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1) ((pairEnds L m p).2 - 1),
          link π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m p) x)) +
        (( (∑ j ∈ Finset.Ico ((pairEnds L m p).1 + 1 + 1) ((pairEnds L m p).2 - 1),
            correctedCost π (wall g n φ j) (completionWorld π L (.offer m p) x)
              (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 (j - 1)) (completionWorld π L
              (.offer m p) x))
              (wallCenter π φ j (offerRowIndex (pairEnds L m p).1 j) (completionWorld π L (.offer m
              p) x))) +
          correctedCost π (wall g n φ ((pairEnds L m p).2 - 1)) (completionWorld π L (.offer m p) x)
            (wallCenter π φ ((pairEnds L m p).2 - 1)
              (offerRowIndex (pairEnds L m p).1 ((pairEnds L m p).2 - 1 - 1))
              (completionWorld π L (.offer m p) x)) (wk : ℝ) +
          gaugeAt π (wall g n φ ((pairEnds L m p).2 - 1)) (completionWorld π L (.offer m p) x) wk +
          forwardExcess f.h n (completionWorld π L (.offer m p) x).1
            (copyWalk π (longRoad g n) (completionWorld π L (.offer m p) x)) gk
            ((gu : ℝ) + longShift π L (.offer m p) (pairEnds L m p).2 x) -
          gaugeAt π (wall g n φ (pairEnds L m p).2) (completionWorld π L .primary x) wu : ℝ) :
          EReal)
  | _, _, _, _ => ⊤

/-- The normalized cost `U(t, u') = β⁻¹ offerPrice` of the alternative path (Part V, Section 9.3);
`toReal` sends the
null-event values `⊤, ⊥` to `0` (see `crossingCost`). -/
noncomputable def offerCost (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (x : World π.U BlockLabel) : ℝ :=
  (offerPrice π L φ m p x).toReal / π.value

/-- The block price `V_m = min(∑_{i ∈ [t_m, t_{m+1})} Z_i, U(t_m, t_{m+1}))` (Part V, Section 9.4)
for the selected
ends `t_m, t_{m+1}` and the selected cut pair. -/
noncomputable def blockPrice (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel)
: ℝ :=
  min (∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x), crossingCost π L φ i
  x)
    (offerCost π L φ m (selectedPair π L φ m x) x)

/-! ### Basic lemmas -/

/-- In the primary completion every road reads its own label. -/
theorem completionLabel_primary (ℓ : Bool × ℤ) : completionLabel .primary ℓ = (.primary, some ℓ) :=
rfl

/-- In an alternative completion the longitudinal road keeps its primary label (Part V, Section
9.3).
-/
theorem completionLabel_offer_long (m : ℤ) (p : Fin 4) :
    completionLabel (.offer m p) (false, 0) = (.primary, some (false, 0)) := by
  simp [completionLabel]

/-- In an alternative completion every other road reads its label of that completion. -/
theorem completionLabel_offer_of_ne (m : ℤ) (p : Fin 4) {ℓ : Bool × ℤ} (h : ℓ ≠ (false, 0)) :
    completionLabel (.offer m p) ℓ = (.offer m p, some ℓ) := by
  simp [completionLabel, h]

/-- The four candidate cut pairs are ordered: `t < u'` for `L > 0`. -/
theorem pairEnds_lt {L : ℕ} (hL : 0 < L) (m : ℤ) (p : Fin 4) :
    (pairEnds L m p).1 < (pairEnds L m p).2 := by
  have h₁ : (p.val / 2 : ℕ) ≤ 1 := by have := p.isLt; omega
  have h₂ : (0 : ℤ) ≤ ((p.val % 2 : ℕ) : ℤ) := by positivity
  unfold pairEnds blockLength blockShift
  push_cast
  have h₃ : ((p.val / 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h₁
  have h₄ : (0 : ℤ) < L := by exact_mod_cast hL
  have h₅ : (L : ℤ) * ((p.val / 2 : ℕ) : ℤ) ≤ L * 1 := mul_le_mul_of_nonneg_left h₃ h₄.le
  have h₆ : 0 ≤ (L : ℤ) * ((p.val % 2 : ℕ) : ℤ) := mul_nonneg h₄.le h₂
  push_cast at h₅ h₆ ⊢
  nlinarith

/-- The selected cut index is `m b + a₁ e` for the selection bit `e`. -/
theorem selectedEnd_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) :
    selectedEnd π L φ m x = m * blockLength L + blockShift L * (selectedBit π L φ m x : ℤ) := by
  unfold selectedEnd selectedBit
  split_ifs <;> simp

/-- The selected cut index is one of the two possible indices (Part V, (9.3)). -/
theorem selectedEnd_mem (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) :
    selectedEnd π L φ m x = m * blockLength L ∨
      selectedEnd π L φ m x = m * blockLength L + blockShift L := by
  unfold selectedEnd
  split_ifs <;> simp

/-- The selection bit is `0` or `1`. -/
theorem selectedBit_le_one (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U BlockLabel) :
    selectedBit π L φ m x ≤ 1 := by
  unfold selectedBit; split_ifs <;> omega

/-- The selected pair number enumerates the selected ends: `pairEnds L m p = (t_m, t_{m+1})`. -/
theorem pairEnds_selectedPair (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (x : World π.U
BlockLabel) :
    pairEnds L m (selectedPair π L φ m x) = (selectedEnd π L φ m x, selectedEnd π L φ (m + 1) x) :=
    by
  have h₁ := selectedBit_le_one π L φ m x
  have h₂ := selectedBit_le_one π L φ (m + 1) x
  have e₁ : (2 * selectedBit π L φ m x + selectedBit π L φ (m + 1) x) / 2 = selectedBit π L φ m x :=
  by
    omega
  have e₂ : (2 * selectedBit π L φ m x + selectedBit π L φ (m + 1) x) % 2 =
      selectedBit π L φ (m + 1) x := by omega
  rw [selectedEnd_eq π L φ m x, selectedEnd_eq π L φ (m + 1) x]
  simp only [pairEnds, selectedPair, e₁, e₂]

/-- `rowHeight` of the row `y = (j + 7/16) s` (`upper = false`) or `(j + 9/16) s` (`upper = true`)
(Part V, Section 9.1);
both rows are on the mesh `s/8000`. -/
theorem rowHeight_primaryRow (g : RoadGeometry f) (j : ℤ) (upper : Bool) :
    rowHeight g (primaryRow j upper) = ((j : ℝ) + if upper then 9 / 16 else 7 / 16) * (g.s : ℝ) :=
    by
  unfold rowHeight rowSpacing primaryRow
  cases upper <;> simp <;> ring

/-- The row `offerRowIndex t j` is the height `y_j = f_t(j)` (Part V, (9.5)): `rowHeight` of the
mesh index
equals `offerRow`. -/
theorem rowHeight_offerRowIndex (g : RoadGeometry f) (t j : ℤ) :
    rowHeight g (offerRowIndex t j) = offerRow g t (j : ℝ) := by
  unfold rowHeight rowSpacing offerRowIndex offerRow
  push_cast
  ring

/-- With a missing node the row price is the empty minimum `⊤` (Part V, Section 4.3). -/
theorem rowPrice_eq_top (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (upper : Bool)
    (x : World π.U BlockLabel)
    (h : primaryNode π L φ j x = none ∨ primaryNode π L φ (j + 1) x = none) :
    rowPrice π L φ j upper x = ⊤ := by
  rcases h with h | h <;> simp [rowPrice, h]

/-- With a missing node the price of the forward portion of `G` is `⊤`. -/
theorem longPrice_eq_top (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
    (h : primaryNode π L φ j x = none ∨ primaryNode π L φ (j + 1) x = none) :
    longPrice π L φ j x = ⊤ := by
  rcases h with h | h <;> simp [longPrice, h]

/-- With a missing node the price of the column is `⊤`. -/
theorem crossingPrice_eq_top (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel)
    (h : primaryNode π L φ j x = none ∨ primaryNode π L φ (j + 1) x = none) :
    crossingPrice π L φ j x = ⊤ := by
  simp [crossingPrice, longPrice_eq_top π L φ j x h, rowPrice_eq_top π L φ j _ x h]

/-- With a missing node of the primary world at an end, or of the alternative world at `l, k`, the
alternative price
is `⊤`. -/
theorem offerPrice_eq_top (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (p : Fin 4)
    (x : World π.U BlockLabel)
    (h : primaryNode π L φ (pairEnds L m p).1 x = none ∨ primaryNode π L φ (pairEnds L m p).2 x =
    none ∨
      offerNode π L φ m p ((pairEnds L m p).1 + 1) x = none ∨
      offerNode π L φ m p ((pairEnds L m p).2 - 1) x = none) :
    offerPrice π L φ m p x = ⊤ := by
  rcases h with h | h | h | h <;> simp [offerPrice, h]

end AhlbergHoffman.Strict.Improvement
