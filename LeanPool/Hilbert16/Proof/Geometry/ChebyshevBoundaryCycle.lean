/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import LeanPool.Hilbert16.Proof.Geometry.TransverseSector
public import LeanPool.Hilbert16.Topology.GraphStrip
public import Mathlib.Data.Fin.VecNotation
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevCornerCharts
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevOrientedEdges

/-!
# Cyclic smooth boundary assembly for the exact Chebyshev strip

Source: §2.1 Lemma `lem:geom` (3)–(4), lines 186–193; §2.2 line 205.
DAG node: `G01E_ChebyshevBoundaryCycle`.
The local bindings reproduce the existing geometry interface definitionally, avoiding an
dependency cycle with its consumer. Every map and set is still an original source factor.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData
open scoped ContDiff

/-- Assemble the corner charts and cyclic regular edges after algebraic classification.
Source: §2.1 Lemma `lem:geom` (3)–(4), lines 186–193; §2.2 line 205.

Proof to be formalized:

1. Use the graph-strip theorem on [-b,b] and the given r. For each upper point,
A=B=0 and y=c_j>c₀. Strict increase of H makes its inverse roof equal c_j, and
positivity makes the square-root roof equal c_j. The given domain equality forces r
to equal the minimum roof on the open interval: two distinct upper endpoints for the
same open vertical interval would admit a height in exactly one interval. Thus every
upper point lies on the frontier. The bottom pair are its two tips.

2. Enumerate the distinct upper abscissas in strictly decreasing order. Start vertex
zero at (-b,c₀), vertex one at (b,c₀), then list these 4s² upper points. AlgebraicCorners
proves injectivity across rows, all upper abscissas are in (-1,1), and b>1; hence this
is an injective list of length 4s²+2 with exactly the stated range. All successive
horizontal intervals have positive length, including the final interval back to -b.

3. At an upper point, differentiate A and B. Their coordinate gradients are
(q'(x),2y) and (q'(x),H'(y)); the determinant is epsilon*q'(x)*R'(c_j), nonzero by
AlgebraicCorners and heightControl. C<0 there. At either bottom point, gradients of
B and C are (q'(x),H'(c₀)) and (0,-1), with determinant -q'(x) nonzero by bottom_simple;
A<0 by bottom_A_negative. All factors are polynomial and therefore smooth.
Apply transverseSector on the whole plane, with active factors (A,B) and third C at
upper points, and active factors (B,C) and third A at bottom points. Its source keeps
the third factor negative. Permuting the conjunction defining the domain identifies
its domain and frontier images with the exact original domain and boundary. Extract
the chart, smoothness in both directions, coordinate identities and the two images.

4. Parametrize edge zero by x=-b+2bt, y=c₀. For each remaining edge use the affine
strictly decreasing x coordinate between consecutive vertices, and the active smooth
roof as y. On an open interval between consecutive upper abscissas, the two roofs
never agree: agreement would give an additional A=B intersection, excluded by upper_iff.
Continuity therefore fixes one of the two strict orders throughout the interval.
The smaller roof is active there; by continuity it remains equal to r at both endpoints.
The square-root roof is smooth near the closed interval because its input is bounded
below by H(c₀)>0. The inverse-height roof has smooth local extensions at all points,
including tips, from heightControl. Glue these extensions on a neighborhood of the
compact interval using uniqueness of the local inverse (H'>0); extend the resulting
function arbitrarily outside that open neighborhood. This provides a total edge map
smooth at every t in [0,1], even at its endpoints. Its x derivative is a nonzero
constant, so the edge is regular and injective. On its interior exactly one factor
vanishes, while C and the other roof factor are negative.

5. The finite marked-graph conclusion of graphStripTopology gives exhaustive disjoint
open roof arcs and the open bottom segment. Reindex its increasing list into the
bottom-first decreasing list above. The final edge ends at vertex zero, exactly the
modular successor used in the statement. The explicit affine parameters are bijections
from (0,1) onto their abscissa intervals, so the graph arcs are precisely the stated
edge images and yield the partition and pairwise disjointness.

6. On the bottom J∇C=(1,0) and the derivative is 2b times that vector. On every roof
edge the active factor has positive vertical derivative, either 2y or H'(y).
Differentiate the identity F(edge(t))=0 on a neighborhood of each parameter, using
the individual smooth roof extension. The tangent is therefore
(-x'(t)/∂yF)*(-∂yF,∂xF), a positive multiple of J∇F, including at endpoints.
This proves the orientation and all closed-edge assertions without differentiating
the nonsmooth minimum across a corner. Collect the finite data and charts.

Edge cases: s=2 is allowed; all 18 vertices remain distinct. Roof extrema inside an
edge are not corners. The excluded A=C pair never enters the list. No global smoothness
of the minimum roof and no injectivity of a closed loop on [0,1] is asserted. -/
theorem exists_boundaryCycle (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    (r : ℝ → ℝ) (hr : ContinuousOn r (Icc (-c.halfWidth) c.halfWidth))
    (hl : r (-c.halfWidth) = bottomLevel) (hu : r c.halfWidth = bottomLevel)
    (hpos : ∀ x ∈ Ioo (-c.halfWidth) c.halfWidth, bottomLevel < r x)
    (hdom : domain s = {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧
      bottomLevel < p.2 ∧ p.2 < r p.1}) :
    let n := 4 * s ^ 2 + 2
    let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
    let grad : Fin 3 → (ℝ × ℝ) → ℝ × ℝ := fun i p ↦
      (fderiv ℝ (F i) p (1, 0), fderiv ℝ (F i) p (0, 1))
    let succ : Fin n → Fin n := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    (∀ j k, (c.upperX j k, level s j) ∈ boundary s) ∧
    ∃ (v : Fin n → ℝ × ℝ) (e : Fin n → ℝ → ℝ × ℝ) (a : Fin n → Fin 3),
      Function.Injective v ∧
      range v = {p | (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)} ∧
      (∀ i, v i ∈ boundary s) ∧
      (∀ i, ∃ (j k : Fin 3) (chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
        j ≠ k ∧ F j (v i) = 0 ∧ F k (v i) = 0 ∧
        (∀ l, l ≠ j → l ≠ k → F l (v i) < 0) ∧
        (grad j (v i)).1 * (grad k (v i)).2 -
          (grad j (v i)).2 * (grad k (v i)).1 ≠ 0 ∧
        v i ∈ chart.source ∧
        (∀ z ∈ chart.source, chart z = (F j z, F k z)) ∧
        ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
        (∀ z ∈ chart.source, ∀ l, l ≠ j → l ≠ k → F l z < 0) ∧
        chart '' (chart.source ∩ domain s) =
          chart.target ∩ {z | z.1 < 0 ∧ z.2 < 0} ∧
        chart '' (chart.source ∩ boundary s) =
          chart.target ∩ {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)}) ∧
      (∀ i, e i 0 = v i) ∧ (∀ i, e i 1 = v (succ i)) ∧
      (∀ i, InjOn (e i) (Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (e i) t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (e i) t ≠ 0) ∧
      (∀ i, MapsTo (e i) (Icc 0 1) (boundary s)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F (a i) (e i t) = 0) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k, k ≠ a i → F k (e i t) < 0) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧
        deriv (e i) t = d • J (grad (a i) (e i t))) ∧
      boundary s \ range v = ⋃ i, e i '' Ioo 0 1 ∧
      (∀ i j, i ≠ j → Disjoint (e i '' Ioo 0 1) (e j '' Ioo 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        e ⟨0, by omega⟩ t = (-c.halfWidth + 2 * c.halfWidth * t, bottomLevel)) ∧
      a ⟨0, by omega⟩ = 2 := by
  dsimp only
  have hupper : ∀ j k, (c.upperX j k, level s j) ∈ boundary s := by
    intro j k
    exact (algebraicCorner_chart s hs c _
      (Or.inl ((c.upper_iff _).mpr ⟨j, k, rfl⟩))).1
  obtain ⟨v, e, a, hvinj, hvrange, hstart, hend, heinj, hesmooth, hereg,
    hemap, hezero, heneg, heorient, hepart, hedisj, hebottom, habottom⟩ :=
    exists_orientedEdgeCycle s hs c r hr hl hu hpos hdom
  have hv (i : Fin (4 * s ^ 2 + 2)) :
      (A s (v i) = 0 ∧ B s (v i) = 0) ∨ (B s (v i) = 0 ∧ C (v i) = 0) := by
    have hi : v i ∈ range v := mem_range_self i
    rw [hvrange] at hi
    exact hi
  exact ⟨hupper, v, e, a, hvinj, hvrange,
    fun i ↦ (algebraicCorner_chart s hs c (v i) (hv i)).1,
    fun i ↦ (algebraicCorner_chart s hs c (v i) (hv i)).2,
    hstart, hend, heinj, hesmooth, hereg, hemap, hezero, heneg, heorient,
    hepart, hedisj, hebottom, habottom⟩

end Hilbert16.ChebyshevGeometry
