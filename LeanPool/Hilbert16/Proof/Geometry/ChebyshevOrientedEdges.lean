/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import LeanPool.Hilbert16.Topology.GraphStrip
public import Mathlib.Data.Fin.VecNotation
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevSmoothEdges
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBoundaryNormals
public import LeanPool.Hilbert16.Geometry.OrientedLevelArc
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Remaining smooth oriented edge cycle of the exact Chebyshev strip

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193; §2.2, line 205.
DAG node: `G01E_ChebyshevOrientedEdges`.
The corner charts and their frontier membership are proved separately in
`ChebyshevCornerCharts`. This obligation is exclusively the global edge construction.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData
open scoped ContDiff

/-- The original strip has a bottom-first cyclic list of smooth regular oriented edges.
Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193; §2.2, line 205.

Proof to be formalized:

1. On [-b,b], put w(x)=1-q(x), where b=c.halfWidth. The closed sublevel
classification gives H(c₀)≤w≤1<H(1), since q is a square. Apply heightControl's
inverse e on [H(c₀),H(1)] and set h(x)=e.symm(w(x)), g(x)=sqrt(w(x)). Both are
continuous; h≥c₀ and g>c₀. On (-b,b), both inequalities are strict. The original
three inequalities are precisely c₀<y<min(g(x),h(x)) there, by strict increase of
H on [c₀,∞) and positivity of y. Equality with the assumed strip domain forces
r(x)=min(g(x),h(x)): if two positive interval endpoints differed, their midpoint
would belong to exactly one of the two vertical sections. At both tips h=c₀ and
r=c₀. At each upper intersection g=h=level(s,j), so the corresponding graph point
has the given height. No other equality g=h is possible: it would be A=B=0 and
hence an upper intersection by c.upper_iff.

2. The upper abscissas are all distinct, lie in (-1,1), and b>1. Sort their finite
set increasingly and adjoin -b and b. The resulting strictly increasing list x has
4s²+2 entries, using card(Fin(2s)×Fin(2s))=4s². List v₀=(-b,c₀), v₁=(b,c₀),
then the upper graph points in decreasing abscissa order. Distinct abscissas prove
injectivity and c.upper_iff/c.bottom_iff give precisely the required range.

3. On each open interval between successive entries of x, g-h is continuous and
never zero. Connectedness and the intermediate value theorem make its sign constant.
Choose the smaller branch there. Continuity extends its equality with r to both
endpoints. The branch g has a smooth extension near the closed interval since
w≥H(c₀)>0. For h, use the local smooth inverse extensions of heightControl at
each w-value, including at both ends. Shrink each extension so its values lie in
an open interval on which H'>0. This is possible also at c₀ and 1 by continuity
of H' and its strict positivity there. Choose one such open interval containing
[c₀,1], on which H is strictly increasing. Shrink all local inverse images into
this interval. Their identities H(g(v))=v then force agreement on every overlap.
They glue to one smooth inverse on a neighborhood of the compact w-image. Compose
with w to obtain a smooth height function near the closed abscissa interval, and
extend it arbitrarily to a total function. The values outside that neighborhood
are never used. Thus each chosen active branch is smooth through both endpoints;
no smoothness of the minimum across a corner is asserted.

4. Set e₀(t)=(-b+2bt,c₀) with active factor C. For each remaining edge take the
affine decreasing abscissa from its starting vertex to its successor and pair it
with the chosen smooth branch from step 3. Its first derivative is a nonzero
constant, proving both injectivity on [0,1] and nonzero derivative, including at
the endpoints. A or B vanishes identically along its branch; on the open edge
the other is strictly negative and C<0. At the bottom B<0 follows from c.sublevel,
and A<B<0 because H(c₀)>c₀². The frontier formula from graphStripTopology proves
that all closed edges lie in boundary s. The initial and final values are exactly
the chosen vertices, with the last roof edge ending at v₀ as required by modular
successor. There are 4s²+1 roof intervals and one bottom edge.

5. The finite marked-graph part of graphStripTopology says that the frontier minus
these graph vertices is the disjoint union of the open bottom segment and the
open graph arcs over consecutive x-intervals. The affine abscissa maps are
bijections from (0,1) onto these intervals. Reindex the increasing graph arcs by
the decreasing vertex order of step 2. This gives exactly the asserted union and
pairwise disjointness, with no omissions at unmarked extrema of a roof.

6. On the bottom J∇C=(1,0), so the derivative equals 2b times J∇C. On any roof
edge the active factor has positive vertical derivative, either 2y or H'(y).
Its composition with the smooth extended edge vanishes on an open neighborhood
of [0,1]. Differentiation gives ∂xF*x'+∂yF*y'=0. Since x'<0 and ∂yF>0, its
tangent is d*J∇F for d=-x'/∂yF>0. The same computation holds at both endpoints,
because the individual active branch, rather than the minimum roof, was extended.
These verifications provide all clauses simultaneously for the constructed data.

Edge cases: s=2 gives 18 distinct vertices and 18 edges. The A=C intersections
outside ±b are never listed; no artificial corner is inserted at a roof extremum. -/
theorem exists_orientedEdgeCycle (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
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
    ∃ (v : Fin n → ℝ × ℝ) (e : Fin n → ℝ → ℝ × ℝ) (a : Fin n → Fin 3),
      Function.Injective v ∧
      range v = {p | (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)} ∧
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
  let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
  obtain ⟨v, e, a, hvinj, hvrange, hstart, hend, heinj, hesmooth,
    hemap, hezero, heneg, hepart, hedisj, hebottom, habottom, haroof, hdx⟩ :=
    exists_smoothEdgeCycle s hs c r hr hl hu hpos hdom
  have hF (k : Fin 3) : ContDiff ℝ ∞ (F k) := by
    fin_cases k
    · exact (factor_derivatives s).1
    · exact (factor_derivatives s).2.1
    · exact (factor_derivatives s).2.2.1
  have hbottom_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (e ⟨0, by omega⟩) t = (2 * c.halfWidth, 0) := by
    have hd : HasDerivAt
        (fun u : ℝ ↦ (-c.halfWidth + 2 * c.halfWidth * u, bottomLevel))
        (2 * c.halfWidth, 0) t := by
      convert (((hasDerivAt_id t).const_mul (2 * c.halfWidth)).const_add
        (-c.halfWidth)).prodMk (hasDerivAt_const t bottomLevel) using 1 <;> simp
    have hd' := hd.hasDerivWithinAt.congr_of_mem hebottom ht
    exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _
      ((hesmooth _ t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt hd'
  have htangent (i : Fin (4 * s ^ 2 + 2)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      deriv (e i) t ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧
        deriv (e i) t = d • J
          (fderiv ℝ (F (a i)) (e i t) (1, 0), fderiv ℝ (F (a i)) (e i t) (0, 1)) := by
    apply orientedLevelArc (F (a i)) (e i) zero_lt_one ht
      ((hF (a i)).differentiable (by simp)).differentiableAt
      ((hesmooth i t ht).differentiableAt (by simp)) (hezero i)
    obtain ⟨_, hA, hB, hC⟩ := boundary_vertical_normals s hs (e i t) (hemap i ht)
    by_cases hi : i = ⟨0, by omega⟩
    · subst i
      rw [habottom]
      change (deriv (e ⟨0, by omega⟩) t).1 * fderiv ℝ C _ (0, 1) < 0
      rw [hbottom_deriv t ht, hC]
      dsimp only
      have hb := c.halfWidth_gt_one
      linarith
    · have hnormal : ∀ k : Fin 3, k ≠ 2 → 0 < fderiv ℝ (F k) (e i t) (0, 1) := by
        intro k hk
        fin_cases k
        · exact hA
        · exact hB
        · exact (hk rfl).elim
      exact mul_neg_of_neg_of_pos (hdx i hi t ht) (hnormal (a i) (haroof i hi))
  exact ⟨v, e, a, hvinj, hvrange, hstart, hend, heinj, hesmooth,
    fun i t ht ↦ (htangent i t ht).1, hemap, hezero, heneg,
    fun i t ht ↦ (htangent i t ht).2, hepart, hedisj, hebottom, habottom⟩

end Hilbert16.ChebyshevGeometry
