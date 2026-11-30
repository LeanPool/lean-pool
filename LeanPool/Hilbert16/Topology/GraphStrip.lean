/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanPool.Hilbert16.Topology.StripModel
public import LeanPool.Hilbert16.Topology.MarkedGraphComponents
public import LeanPool.Hilbert16.Topology.GraphStripLoop

/-!
# Topology of a strip below a continuous graph

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom` (3),
lines 186–191, and the edge decomposition in §2.3, lines 217–222.
DAG node: `G01T_GraphStripTopology`.

The theorem expands the topology omitted in the source for an arbitrary continuous roof.
All sets and maps are explicit local bindings. Its only roof assumptions are continuity on
the closed horizontal interval, equality with the bottom at the tips, and strict separation
in the interior. The homeomorphism is asserted only between the open rectangle and open strip.

The Jordan conclusion is a continuous closed parametrization, injective on `[0,1)`, with
image the actual frontier. Marked edges are actual connected components after removing
the finitely many graph points. Their ambient closures and relative clopenness are distinct
assertions. The time intervals give the bottom-to-right, roof-to-left cyclic order.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set

/-- The graph-strip topology theorem, including finite marked-edge classification.

Source: §2.1, Lemma `lem:geom` (3), lines 186–191; §2.3, lines 217–222.
DAG node: `G01T_GraphStripTopology`.

The source roof on `[a,b]` is represented by a total function `r` with `ContinuousOn`;
its values outside the interval are unused. No global extension regularity is assumed.
In the finite marking, `x : Fin (m+1) → ℝ` lists both tips and all internal marked
abscissas in increasing order. `i.castSucc` and `i.succ` are the two endpoints of arc `i`.
The component range uses basepoints in `D`, excluding the empty component outside `D`.

Proof:

1. Apply the `G01T_StripModel` construction. Write `h(x)=r(x)-c`. At the horizontal
midpoint `h>0`, so the midpoint height gives a point of `U`. On the open slab
`a<x<b`, the roof is continuous; strict inequalities `c<y<r(x)` define a relatively
open set, hence an ambient open set. The map `(x,t) ↦ (x,c+t*h(x))` sends the open
rectangle `Q` into `U`, since `h(x)>0` and `0<t<1`. Conversely `c<y<r(x)` gives
`0<(y-c)/h(x)<1`. The two displayed formulas are mutual inverses by arithmetic,
and continuous because the denominator is nonzero everywhere it is used.

2. For completeness, the same forward map is continuous on the closed rectangle
`R=[a,b]×[0,1]` and its image is `K={a≤x≤b,c≤y≤r(x)}`. At a tip, `r(x)=c`,
so `y=c` and one can take `t=0`; elsewhere solve for `t` as above. Thus `K` is compact,
closed and bounded. The open rectangle is dense in `R`, by the closure formula for
open real intervals and products. `ContinuousOn.image_closure` gives
`K ⊆ closure U`, and closedness of `K` gives the reverse inclusion. Boundedness passes
to `U`. Since `U` is open, its frontier is `K \ U`; subtraction gives exactly the
roof graph and the closed bottom segment. This proof never uses the inverse at a tip.

3. The open rectangle is nonempty and convex: convex combinations preserve each pair
of strict coordinate inequalities. `Convex.contractibleSpace` makes its subtype
contractible. Apply `Homeomorph.contractibleSpace` to the inverse of the constructed
homeomorphism to obtain `ContractibleSpace U`. `SimplyConnectedSpace.ofContractible`
then gives simple connectedness; its path-connectedness also gives `IsConnected U`.

4. Put `d=b-a>0`. The displayed loop `γ` traverses the bottom on `[0,1/2]` and the
roof backwards on `[1/2,1]`. Both formulas give `(b,c)` at the join because `r(b)=c`;
the first and last values are `(a,c)` because `r(a)=c`. Each branch is continuous on
its own closed half-interval; the roof branch uses `r` only on `[a,b]`. Apply
`ContinuousOn.if`, with switching predicate `t≤1/2`, to conclude continuity on `[0,1]`.
Every bottom point at abscissa `z` has parameter `(z-a)/(2*d)`. Every roof point has
parameter `1/2+(b-z)/(2*d)`, including the join by agreement of the formulas.
These parameters lie in the claimed half-intervals, proving the full frontier image.

5. Each branch is injective because its first coordinate is strictly monotone.
A roof parameter in `(1/2,1)` has abscissa in `(a,b)` and height strictly above `c`,
so cannot coincide with a bottom value. Hence `γ` is injective on `[0,1)`; the final
value repeats exactly the initial one. This is the simple closed parametrization
formulation of a Jordan curve used by `G01_ChebyshevGeometry`.

6. Apply `G01T_MarkedGraphComponents` to the finite ordered list `x`. An unmarked
interior abscissa lies in exactly one successive interval: take the largest index
whose marked abscissa is smaller. The graph and bottom interiors are disjoint by
strict roof separation. This gives the exhaustive disjoint partition of `D` into
the open bottom `B` and graph arcs `A i`. Each piece is a nonempty connected image
of an open real interval under `z ↦ (z,c)` or `z ↦ (z,r(z))`.

7. The closure of each open piece is its corresponding closed graph or segment.
One inclusion follows from continuity on the closed interval and density of the
open interval, using `ContinuousOn.image_closure`; the reverse follows from
compactness and closedness of the closed-interval image. The first coordinate
then shows that closure minus the open piece consists exactly of its two distinct
marked endpoints. All these endpoints are removed in `D`. Thus each piece is
relatively closed in `D`; its complement is a finite union of the other relatively
closed pieces, so it is relatively open as well.

8. For a point `p` in a piece `E`, connectedness gives
`E ⊆ connectedComponentIn D p` by `IsPreconnected.subset_connectedComponentIn`.
Conversely, the connected component in the subtype `D` is preconnected and meets
the clopen subset corresponding to `E`. `IsPreconnected.subset_isClopen` confines it
to `E`; `connectedComponentIn_eq_image` translates this back to the ambient set.
This proves component equality for every basepoint. The pieces are nonempty and
pairwise disjoint, so they are distinct. Their finite list exhausts the component
range, giving finiteness and exactly `m+1` components. Bottom points under internal
marked graph points remain in `D`; unmarked roof extrema remain inside their arcs.

9. Set `τ j=1/2+(b-x j)/(2*d)`. Strict increase of `x` makes `τ` strictly decreasing,
from `1` at the left tip to `1/2` at the right tip. Direct substitution gives the
marked loop values and shows that `γ((τ (i.succ),τ (i.castSucc)))=A i`.
Also `γ((0,1/2))=B`. Thus the cyclic order is `B,A (m-1),...,A 0`, closing at the
left tip. When `m=1` the two arcs share both tips, as required. At `a=-b` the loop
formulas become `(-b+4*b*t,c)` and `(3*b-4*b*t,r(3*b-4*b*t))`, the source loop.

No roof derivative, monotonicity, or uniform positive gap near the tips is used.
-/
theorem graphStripTopology (a b c : ℝ) (r : ℝ → ℝ) (hab : a < b)
    (hr : ContinuousOn r (Icc a b)) (ha : r a = c) (hb : r b = c)
    (hpos : ∀ z ∈ Ioo a b, c < r z) :
    let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < r p.1}
    let Q : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (0 : ℝ) 1
    let Γ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ (p.2 = c ∨ p.2 = r p.1)}
    let B : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2 = c}
    let γ : ℝ → ℝ × ℝ := fun t ↦
      if t ≤ 1 / 2 then (a + 2 * (b - a) * t, c)
      else (b - 2 * (b - a) * (t - 1 / 2), r (b - 2 * (b - a) * (t - 1 / 2)))
    U.Nonempty ∧ IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧
      (∃ e : Q ≃ₜ U,
        (∀ p : Q, (e p : ℝ × ℝ) = (p.val.1, c + p.val.2 * (r p.val.1 - c))) ∧
        (∀ p : U, (e.symm p : ℝ × ℝ) = (p.val.1, (p.val.2 - c) / (r p.val.1 - c)))) ∧
      ContractibleSpace U ∧ SimplyConnectedSpace U ∧
      closure U = {p | p.1 ∈ Icc a b ∧ c ≤ p.2 ∧ p.2 ≤ r p.1} ∧
      frontier U = Γ ∧
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      γ 0 = (a, c) ∧ γ (1 / 2) = (b, c) ∧
      InjOn γ (Ico 0 1) ∧ γ '' Icc 0 1 = frontier U ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ x : Fin (m + 1) → ℝ,
        StrictMono x → x 0 = a → x (Fin.last m) = b →
        let V : Set (ℝ × ℝ) := range fun j ↦ (x j, r (x j))
        let D : Set (ℝ × ℝ) := frontier U \ V
        let A : Fin m → Set (ℝ × ℝ) := fun i ↦
          {p | p.1 ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.2 = r p.1}
        let components : Set (Set (ℝ × ℝ)) :=
          range fun p : D ↦ connectedComponentIn D p.val
        let τ : Fin (m + 1) → ℝ := fun j ↦ 1 / 2 + (b - x j) / (2 * (b - a))
        D = B ∪ ⋃ i, A i ∧
          IsConnected B ∧ (∀ i, IsConnected (A i)) ∧
          Disjoint B (⋃ i, A i) ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
          closure B = {p | p.1 ∈ Icc a b ∧ p.2 = c} ∧
          (∀ i, closure (A i) =
            {p | p.1 ∈ Icc (x i.castSucc) (x i.succ) ∧ p.2 = r p.1}) ∧
          closure B \ B = {(a, c), (b, c)} ∧
          (∀ i, closure (A i) \ A i =
            {(x i.castSucc, r (x i.castSucc)), (x i.succ, r (x i.succ))}) ∧
          IsClopen {p : D | p.val ∈ B} ∧ (∀ i, IsClopen {p : D | p.val ∈ A i}) ∧
          (∀ p ∈ B, connectedComponentIn D p = B) ∧
          (∀ i, ∀ p ∈ A i, connectedComponentIn D p = A i) ∧
          components = insert B (range A) ∧ components.Finite ∧ components.ncard = m + 1 ∧
          τ 0 = 1 ∧ τ (Fin.last m) = 1 / 2 ∧ StrictAnti τ ∧
          γ '' Ioo 0 (1 / 2) = B ∧
          (∀ i, γ '' Ioo (τ i.succ) (τ i.castSucc) = A i) ∧
          ∀ j, γ (τ j) = (x j, r (x j)) := by
  intro U Q Γ B γ
  rcases stripModel a b c r hab hr ha hb hpos with
    ⟨hne, hopen, hbounded, ⟨e, he, hei⟩, _, hclosure, hfrontier⟩
  have hconvex : Convex ℝ Q := (convex_Ioo a b).prod (convex_Ioo 0 1)
  have hQ : Q.Nonempty := by
    refine ⟨((a + b) / 2, 1 / 2), ?_⟩
    constructor <;> constructor <;> dsimp <;> linarith
  have : ContractibleSpace Q := hconvex.contractibleSpace hQ
  have : ContractibleSpace U := e.symm.contractibleSpace
  have : SimplyConnectedSpace U := inferInstance
  have hconnected : IsConnected U := isConnected_iff_connectedSpace.mpr inferInstance
  rcases graphStripLoop a b c r hab hr ha hb hpos with
    ⟨hcont, hend, hzero, hmid, hinj, himage⟩
  change frontier U = Γ at hfrontier
  refine ⟨hne, hopen, hbounded, hconnected, ⟨e, he, hei⟩, inferInstance,
    inferInstance, hclosure, hfrontier, hcont, hend, hzero, hmid, hinj, ?_, ?_⟩
  · exact himage.trans hfrontier.symm
  · intro m hm x hx hxa hxb
    dsimp only
    rw [hfrontier]
    exact markedGraphComponents a b c r hab hr ha hb hpos m hm x hx hxa hxb

end Hilbert16
