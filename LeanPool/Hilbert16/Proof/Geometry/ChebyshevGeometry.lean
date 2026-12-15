/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevStripRoof
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBoundaryCycle
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Fin.VecNotation

/-!
# Geometry of the exact Chebyshev host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom`
(3)–(4), lines 185–193; orientation convention §2.2, line 205.
DAG node: `G01_ChebyshevGeometry`.

The conclusion records the graph-strip description, a simple closed boundary loop, all
corners, smooth quadrant charts, and one cyclic family of oriented regular edges. All
functions defining the domain are those of `ChebyshevData`; no alternative host is chosen.
The auxiliary structures are specifications, not assumed geometric data. The sole existence
assertion is `exists_geometry`, with the source hypothesis `2 ≤ s`.

Coordinates remain ordinary real pairs, as in `ChebyshevData`. Coordinate gradients below
use the actual Fréchet derivative, rather than an inner product on the default product norm.
This module makes no assertion about a vector field or its saddle eigenvalues.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.ChebyshevGeometry

open Set ChebyshevData
open scoped ContDiff

/-- The number of corners and edges, source §2.1, line 191. -/
def size (s : ℕ) : ℕ := 4 * s ^ 2 + 2

/-- Cyclic successor for the source boundary enumeration, §2.1, Lemma `lem:geom` (3).
The final edge ends at vertex zero. The modulus is positive even outside `2 ≤ s`. -/
def next {s : ℕ} (i : Fin (size s)) : Fin (size s) :=
  ⟨(i.val + 1) % size s, Nat.mod_lt _ (by unfold size; omega)⟩

/-- Number the original factors by `0 = A`, `1 = B`, `2 = C`; source §2.1, line 179. -/
def factor (s : ℕ) (i : Fin 3) : (ℝ × ℝ) → ℝ :=
  ![A s, B s, C] i

/-- The coordinate gradient of the original factor, source §2.1, lines 187–189.
Both entries are evaluations of its actual Fréchet derivative on coordinate vectors. -/
def gradient (s : ℕ) (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ (factor s i) p (1, 0), fderiv ℝ (factor s i) p (0, 1))

/-- Traverse the bottom from left to right, then the roof from right to left.
This is the explicit Jordan loop used to expand source §2.1, Lemma `lem:geom` (3).
Only the restriction to `[0,1]` is used. -/
def boundaryLoop (b : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then (-b + 4 * b * t, bottomLevel)
  else (3 * b - 4 * b * t, r (3 * b - 4 * b * t))

/-- A transverse inner quadrant at a source corner, §2.1, Lemma `lem:geom` (4).
The chart is exactly the two active source factors on its open source. Its image of the
domain is a negative quadrant intersected with its open target, and its inverse is smooth.
Thus the statement includes the used boundary branches, not merely algebraic intersections. -/
structure CornerChart (s : ℕ) (p : ℝ × ℝ) where
  /-- First vanishing factor. -/
  first : Fin 3
  /-- Second vanishing factor. -/
  second : Fin 3
  distinct : first ≠ second
  first_zero : factor s first p = 0
  second_zero : factor s second p = 0
  other_negative : ∀ k, k ≠ first → k ≠ second → factor s k p < 0
  transverse : (gradient s first p).1 * (gradient s second p).2 -
    (gradient s first p).2 * (gradient s second p).1 ≠ 0
  /-- The open coordinate neighborhood supplied by the inverse function theorem. -/
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  mem_source : p ∈ chart.source
  coordinate_eq : ∀ z ∈ chart.source, chart z = (factor s first z, factor s second z)
  smooth : ContDiffOn ℝ ∞ chart chart.source
  smooth_inverse : ContDiffOn ℝ ∞ chart.symm chart.target
  other_negative_near : ∀ z ∈ chart.source, ∀ k,
    k ≠ first → k ≠ second → factor s k z < 0
  domain_image : chart '' (chart.source ∩ domain s) =
    chart.target ∩ {z | z.1 < 0 ∧ z.2 < 0}
  boundary_image : chart '' (chart.source ∩ boundary s) =
    chart.target ∩ {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)}

/-- The complete geometric conclusion for the exact domain of source §2.1,
Lemma `lem:geom` (3)–(4). The graph strip strengthens the omitted topological argument
without changing the curves. The finite arrays and edge partition express exact counts;
the edge derivative is a positive multiple of the source tangent `J ∇F`.

All data here are witnesses in the conclusion of `exists_geometry`. In particular,
neither a Jordan curve nor a corner enumeration is a hypothesis of that theorem. -/
structure Geometry (s : ℕ) where
  domain_open : IsOpen (domain s)
  domain_nonempty : (domain s).Nonempty
  domain_bounded : Bornology.IsBounded (domain s)
  domain_connected : IsConnected (domain s)
  domain_contractible : ContractibleSpace (domain s)
  domain_simplyConnected : SimplyConnectedSpace (domain s)
  /-- The positive abscissa of the bottom `B=C=0` corner. -/
  halfWidth : ℝ
  halfWidth_gt_one : 1 < halfWidth
  /-- The minimum of the two smooth upper roofs, on the closed horizontal interval. -/
  roof : ℝ → ℝ
  roof_continuous : ContinuousOn roof (Icc (-halfWidth) halfWidth)
  roof_left : roof (-halfWidth) = bottomLevel
  roof_right : roof halfWidth = bottomLevel
  roof_above : ∀ x ∈ Ioo (-halfWidth) halfWidth, bottomLevel < roof x
  domain_eq : domain s =
    {p | p.1 ∈ Ioo (-halfWidth) halfWidth ∧ bottomLevel < p.2 ∧ p.2 < roof p.1}
  closure_eq : closure (domain s) =
    {p | p.1 ∈ Icc (-halfWidth) halfWidth ∧ bottomLevel ≤ p.2 ∧ p.2 ≤ roof p.1}
  boundary_eq : boundary s =
    {p | p.1 ∈ Icc (-halfWidth) halfWidth ∧ (p.2 = bottomLevel ∨ p.2 = roof p.1)}
  loop_continuous : ContinuousOn (boundaryLoop halfWidth roof) (Icc 0 1)
  loop_closed : boundaryLoop halfWidth roof 0 = boundaryLoop halfWidth roof 1
  loop_injective : InjOn (boundaryLoop halfWidth roof) (Ico 0 1)
  loop_image : boundaryLoop halfWidth roof '' Icc 0 1 = boundary s
  /-- The `2s` simple abscissas in each of the `2s` source upper rows. -/
  upperX : Fin (2 * s) → Fin (2 * s) → ℝ
  upperX_injective : ∀ j, Function.Injective (upperX j)
  upperX_location : ∀ j k, upperX j k ∈ Ioo (-1) 1
  upperX_simple : ∀ j k, deriv (q s) (upperX j k) ≠ 0
  upper_iff : ∀ p, (A s p = 0 ∧ B s p = 0) ↔
    ∃ j k, p = (upperX j k, level s j)
  upper_on_boundary : ∀ j k, (upperX j k, level s j) ∈ boundary s
  upper_abscissas_distinct : Function.Injective
    (fun jk : Fin (2 * s) × Fin (2 * s) ↦ upperX jk.1 jk.2)
  bottom_iff : ∀ p, (B s p = 0 ∧ C p = 0) ↔
    p = (-halfWidth, bottomLevel) ∨ p = (halfWidth, bottomLevel)
  bottom_A_negative : ∀ p, B s p = 0 → C p = 0 → A s p < 0
  /-- The two unused `A=C=0` intersections are farther out than the bottom corners. -/
  unused_bottom_pair : ∃ a : ℝ, halfWidth < a ∧ ∀ p,
    (A s p = 0 ∧ C p = 0) ↔ p = (-a, bottomLevel) ∨ p = (a, bottomLevel)
  unused_bottom_outside : ∀ p, A s p = 0 → C p = 0 →
    0 < B s p ∧ p ∉ boundary s
  /-- One cyclic enumeration of all `4s²+2` distinct corners. -/
  vertex : Fin (size s) → ℝ × ℝ
  vertex_injective : Function.Injective vertex
  vertex_range : range vertex =
    {p | (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)}
  vertex_on_boundary : ∀ i, vertex i ∈ boundary s
  corner_chart : ∀ i, Nonempty (CornerChart s (vertex i))
  /-- Closed smooth edge parametrizations, oriented from `vertex i` to `vertex (next i)`. -/
  edge : Fin (size s) → ℝ → ℝ × ℝ
  /-- The unique active factor on each open edge. -/
  active : Fin (size s) → Fin 3
  edge_start : ∀ i, edge i 0 = vertex i
  edge_finish : ∀ i, edge i 1 = vertex (next i)
  edge_injective : ∀ i, InjOn (edge i) (Icc 0 1)
  edge_smooth : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (edge i) t
  edge_regular : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (edge i) t ≠ 0
  edge_on_boundary : ∀ i, MapsTo (edge i) (Icc 0 1) (boundary s)
  edge_factor_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, factor s (active i) (edge i t) = 0
  edge_other_negative : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k,
    k ≠ active i → factor s k (edge i t) < 0
  edge_oriented : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
    deriv (edge i) t = a • J (gradient s (active i) (edge i t))
  edge_partition : boundary s \ range vertex = ⋃ i, edge i '' Ioo 0 1
  edge_disjoint : ∀ i j, i ≠ j → Disjoint (edge i '' Ioo 0 1) (edge j '' Ioo 0 1)
  /-- Edge zero is the bottom segment, traversed to the right. -/
  bottom_edge : ∀ t ∈ Icc (0 : ℝ) 1,
    edge ⟨0, by unfold size; omega⟩ t = (-halfWidth + 2 * halfWidth * t, bottomLevel)
  bottom_active : active ⟨0, by unfold size; omega⟩ = 2

/-- Geometry of the original Chebyshev host, with no geometric input hypotheses.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, Lemma `lem:geom`
(3)–(4), lines 185–193, and §2.2, line 205. DAG node: `G01_ChebyshevGeometry`.

Proof (to be formalized in stage 3):

1. Use `G01H_HeightControl` for the exact source constants. It gives positive epsilon,
   distinct levels in `(9/10,19/20)`, simple roots of R, `H' > 0` above c₀,
   `c₀² < H(c₀) < 1/4`, and `H(1)>1`. Put `u=1-H(c₀)`, so `3/4<u<1`.
   `G01L_ChebyshevLevels` gives the unique `b>1` with `q(b)=u`, evenness of q,
   and `{q<u}=(-b,b)`, `{q≤u}=[-b,b]`. For `y>c₀`, `B(x,y)<0` forces `|x|<b`.

2. On `[-b,b]`, set `a(x)=sqrt(1-q(x))` and `d(x)=k(1-q(x))`, where k is the
   inverse height function from `G01H_HeightControl`. Its argument lies between
   `H(c₀)>0` and `1<H(1)`. Both roofs extend smoothly near this interval, including
   its endpoints; d equals c₀ at the endpoints, whereas a equals `sqrt(H(c₀))>c₀`.
   Both exceed c₀ inside. Their minimum r is continuous, equals c₀ at the endpoints,
   and exceeds c₀ inside. Strict monotonicity of H and positivity of y identify the
   exact domain as `-b<x<b, c₀<y<r(x)` in both directions.

3. Apply `G01T_GraphStripTopology` to this strip. Its explicit homeomorphism from
   `(-b,b) × (0,1)` is `(x,t) ↦ (x,c₀+t*(r(x)-c₀))`, with inverse vertical
   coordinate `(y-c₀)/(r(x)-c₀)`. This proves openness, nonemptiness, boundedness,
   connectedness, contractibility and simple connectivity. Its closure is the closed
   strip and its frontier is precisely the roof plus the bottom. The displayed
   `boundaryLoop` joins the two graphs continuously. Each half is injective by its
   strictly monotone x coordinate; their interiors are disjoint because r>c₀.
   It is therefore injective on `[0,1)`, closes at 1, and covers the entire frontier.

4. Subtract A from B. Since epsilon is positive, A=B=0 holds precisely when
   `y=c_j` and `q(x)=1-c_j²`. These levels lie strictly in `(0,1/4)`, so
   `G01L_ChebyshevLevels` gives exactly `2s` distinct roots in `(-1,1)` per row,
   with `q'(x)≠0`. Enumerate each root set to construct upperX. Distinct positive
   row heights give distinct q levels, so even abscissas from different rows differ.
   At each point the two roofs agree with c_j>c₀, placing all `4s²` points on the
   frontier. Their gradient determinant is `epsilon*q'(x)*R'(c_j)≠0`.

5. At y=c₀, B=0 is q=u, giving precisely `(-b,c₀)` and `(b,c₀)`. Here
   `A=-epsilon*R(c₀)<0`, and the B,C determinant is `-q'(±b)≠0`.
   The equation A=C=0 instead has level `1-c₀²=15/16>u`; strict exterior
   monotonicity gives exactly `(-a,c₀),(a,c₀)` with a>b. At these unused points
   `B=epsilon*R(c₀)>0`, so neither lies in the closure of the domain. Thus there
   are no triple intersections, and the listed corner set has exactly `4s²+2` points.

6. At each listed point apply `G01Q_TransverseSector` to the two vanishing factors
   and the negative third factor. Restrict the inverse-function chart so the third
   factor stays negative. The chart is exactly the ordered pair of active factors,
   has smooth inverse, and maps the local domain to its target intersected with the
   negative quadrant. Preservation of local closure and interior gives precisely
   the two nonpositive semiaxes as the boundary image. This constructs CornerChart
   and proves that every counted intersection is an actual transverse inner corner.

7. Enumerate vertices starting with `(-b,c₀)`, then `(b,c₀)`, then the upper
   corners in strictly decreasing x order. The final successor is the first vertex.
   Edge zero is the affine bottom segment. The remaining `4s²+1` edges are the roof
   between consecutive marked abscissas, traversed to the left. There are no further
   A=B points in any open interval, so continuity fixes one active roof on it.
   Parametrize its x coordinate affinely and use that smooth roof, extended past
   the endpoints, as the y coordinate. This gives smoothness and a nonzero derivative
   even at endpoints, and injectivity follows from the nonzero constant x derivative.
   The other two factors are negative in every edge interior. Graph-strip topology
   proves the exhaustive disjoint partition of the boundary minus its vertices.

8. On the bottom `J∇C=(1,0)`, so its derivative is `2b*J∇C`. On a roof edge,
   the active factor F has `∂yF>0` (it is `2y` or `H'(y)`). Differentiating
   `F(x(t),y(t))=0` shows that its derivative is
   `(-x'(t)/∂yF)*J∇F`, a strictly positive multiple, also at both endpoints by
   the smooth extension of this active roof. Thus all edges have the common
   counterclockwise orientation and no unlisted boundary singularities occur.
   Collect the constructed data and the conclusions above into Geometry.
-/
theorem exists_geometry (s : ℕ) (hs : 2 ≤ s) : Nonempty (Geometry s) := by
  obtain ⟨c⟩ := exists_algebraicCorners s hs
  obtain ⟨r, hr, hl, hu, hpos, hdom⟩ := exists_stripRoof s hs c
  have ht := graphStripTopology (-c.halfWidth) c.halfWidth bottomLevel r
    (by linarith [c.halfWidth_gt_one]) hr hl hu hpos
  dsimp only at ht
  rw [← hdom] at ht
  obtain ⟨hne, hopen, hbounded, hconnected, _, hcontract, hsimply, hclosure,
    hboundary, hcont, hclosed, _, _, hinj, himage, _⟩ := ht
  let γ : ℝ → ℝ × ℝ := fun t ↦
    if t ≤ 1 / 2 then (-c.halfWidth + 2 * (c.halfWidth - -c.halfWidth) * t, bottomLevel)
    else (c.halfWidth - 2 * (c.halfWidth - -c.halfWidth) * (t - 1 / 2),
      r (c.halfWidth - 2 * (c.halfWidth - -c.halfWidth) * (t - 1 / 2)))
  have hloop : γ = boundaryLoop c.halfWidth r := by
    funext t
    dsimp [γ, boundaryLoop]
    have h₁ : 2 * (c.halfWidth - -c.halfWidth) * t = 4 * c.halfWidth * t := by ring
    have h₂ : c.halfWidth - 2 * (c.halfWidth - -c.halfWidth) * (t - 1 / 2) =
        3 * c.halfWidth - 4 * c.halfWidth * t := by ring
    rw [h₁, h₂]
  change ContinuousOn γ (Icc 0 1) at hcont
  change γ 0 = γ 1 at hclosed
  change InjOn γ (Ico 0 1) at hinj
  change γ '' Icc 0 1 = _ at himage
  rw [hloop] at hcont hclosed hinj himage
  obtain ⟨hupperBoundary, v, e, a, hvinj, hvrange, hvboundary, hchart, hstart,
    hfinish, heinj, hesmooth, hereg, heboundary, hezero, heneg, heorient,
    hepart, hedisj, hebottom, habottom⟩ := exists_boundaryCycle s hs c r hr hl hu hpos hdom
  refine ⟨{
    domain_open := hopen
    domain_nonempty := hne
    domain_bounded := hbounded
    domain_connected := hconnected
    domain_contractible := hcontract
    domain_simplyConnected := hsimply
    halfWidth := c.halfWidth
    halfWidth_gt_one := c.halfWidth_gt_one
    roof := r
    roof_continuous := hr
    roof_left := hl
    roof_right := hu
    roof_above := hpos
    domain_eq := hdom
    closure_eq := hclosure
    boundary_eq := hboundary
    loop_continuous := hcont
    loop_closed := hclosed
    loop_injective := hinj
    loop_image := himage
    upperX := c.upperX
    upperX_injective := c.upperX_injective
    upperX_location := c.upperX_location
    upperX_simple := c.upperX_simple
    upper_iff := c.upper_iff
    upper_on_boundary := hupperBoundary
    upper_abscissas_distinct := c.upper_abscissas_distinct
    bottom_iff := c.bottom_iff
    bottom_A_negative := c.bottom_A_negative
    unused_bottom_pair := c.unused_bottom_pair
    unused_bottom_outside := c.unused_bottom_outside
    vertex := v
    vertex_injective := hvinj
    vertex_range := hvrange
    vertex_on_boundary := hvboundary
    corner_chart := ?_
    edge := e
    active := a
    edge_start := hstart
    edge_finish := hfinish
    edge_injective := heinj
    edge_smooth := hesmooth
    edge_regular := hereg
    edge_on_boundary := heboundary
    edge_factor_zero := hezero
    edge_other_negative := heneg
    edge_oriented := heorient
    edge_partition := hepart
    edge_disjoint := hedisj
    bottom_edge := hebottom
    bottom_active := habottom
  }⟩
  intro i
  obtain ⟨j, k, chart, hne, hj, hk, hother, htrans, hp, hcoord,
    hsmooth, hinverse, hnear, hdomain, hfrontier⟩ := hchart i
  exact ⟨⟨j, k, hne, hj, hk, hother, htrans, chart, hp, hcoord,
    hsmooth, hinverse, hnear, hdomain, hfrontier⟩⟩

end Hilbert16.ChebyshevGeometry
