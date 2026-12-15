/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BandEdgeClassification
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBranches
public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import LeanPool.Hilbert16.Paper.ChebyshevLevels
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Band classification and sampling of the Chebyshev boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–222,
with the host of §2.1. DAG node: `G04B_BandSampling`.

All edges below are the existing connected components of the actual boundary minus its
vertices. The predicates only describe their heights, endpoints and samples; they neither
replace those edges nor assume the classification. In particular, a turning point is retained
inside its top or bottom-valley edge. Exact counts always include finiteness.

Indices of A bands are zero-based (`i + 1` in the source); indices of interior B bands
are also zero-based (`i + 1` in the source). The two extreme B rows have indices `0` and `s`.
The bottom C sample is interior to an open segment, not to an ambient open subset of the plane.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.SamplingData

open ChebyshevData

/-- An edge has exactly two distinct endpoint vertices at the specified heights.
Source: §2.1 and §2.3, lines 217–222. The difference uses ambient closure of the open edge. -/
def HasEndpointsAt (s : ℕ) (E : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
    closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b

/-- The A edges wholly contained in the source band `(c_{2l-1}, c_{2l})`, §2.3,
line 219, where `l = i.val + 1`. -/
def aBandEdges (s : ℕ) (i : Fin s) : Set (Set (ℝ × ℝ)) :=
  {E | IsComponentEdge s .A E ∧ ∀ p ∈ E,
    level s ⟨2 * i.val, by omega⟩ < p.2 ∧
      p.2 < level s ⟨2 * i.val + 1, by omega⟩}

/-- The interior B edges in `(c_{2l},c_{2l+1})`, source §2.3, line 220,
where `l = i.val + 1` and `1 ≤ l ≤ s-1`. -/
def bMiddleEdges (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) : Set (Set (ℝ × ℝ)) :=
  {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
    level s ⟨2 * i.val + 1, by omega⟩ < p.2 ∧
      p.2 < level s ⟨2 * i.val + 2, by omega⟩}

/-- The B edges above the last switching level, including their smooth peaks.
Source: §2.3, line 220. -/
def bTopEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
  {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
    level s ⟨2 * s - 1, by omega⟩ < p.2}

/-- The lower B edges that return to `c₁`, including their smooth valleys.
Source: §2.3, line 220. Endpoint geometry, rather than sample count, selects the class. -/
def bValleyEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
  {E | IsComponentEdge s .B E ∧
    (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
    HasEndpointsAt s E (level s ⟨0, by omega⟩) (level s ⟨0, by omega⟩)}

/-- The lower B edges joining a bottom vertex to height `c₁`.
Source: §2.3, line 220. The outer branches continue through `x = ±1`. -/
def bOuterEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
  {E | IsComponentEdge s .B E ∧
    (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
    HasEndpointsAt s E bottomLevel (level s ⟨0, by omega⟩)}

/-- All prescribed horizontal heights, including the bottom height.
Source: §2.3, lines 219–221. -/
def samplingHeights (s : ℕ) : Set ℝ :=
  Set.range (d s) ∪ Set.range (e s) ∪ {bottomLevel}

/-- An A or B edge has exactly `n` intersections with its assigned horizontal row,
and these are its entire sample set. Source: §2.3, lines 219–220.
This predicate is not used for the horizontal C edge. -/
def HasRowSamples (s : ℕ) (E : Set (ℝ × ℝ)) (y : ℝ) (n : ℕ) : Prop :=
  edgeSamples s E = E ∩ {p | p.2 = y} ∧
    (edgeSamples s E).Finite ∧ (edgeSamples s E).ncard = n

/-- The complete source band and sampling conclusions, §2.3, lines 217–222.
Each field is a conclusion to be proved for the fixed host, not an input hypothesis.
The determinant is between the active-curve normal and the horizontal-line normal `(0,1)`;
its entries are the actual partial derivatives of the defining function. -/
structure BandSamplingConclusion (s : ℕ) (hs : 2 ≤ s) : Prop where
  /-- Every A band has exactly `2s` edges, each crossing its row once. -/
  a_bands : ∀ i : Fin s,
    (aBandEdges s i).Finite ∧ (aBandEdges s i).ncard = 2 * s ∧
    ∀ E ∈ aBandEdges s i,
      HasEndpointsAt s E (level s ⟨2 * i.val, by omega⟩)
        (level s ⟨2 * i.val + 1, by omega⟩) ∧ HasRowSamples s E (d s i) 1
  /-- Every interior B band has exactly `2s` edges, each crossing its row once. -/
  b_middle : ∀ i : Fin (s - 1),
    (bMiddleEdges s hs i).Finite ∧ (bMiddleEdges s hs i).ncard = 2 * s ∧
    ∀ E ∈ bMiddleEdges s hs i,
      HasEndpointsAt s E (level s ⟨2 * i.val + 1, by omega⟩)
        (level s ⟨2 * i.val + 2, by omega⟩) ∧
      HasRowSamples s E (e s ⟨i.val + 1, by omega⟩) 1
  /-- Each of the `s` top B edges returns to the last level and crosses its row twice. -/
  b_top : (bTopEdges s hs).Finite ∧ (bTopEdges s hs).ncard = s ∧
    ∀ E ∈ bTopEdges s hs,
      HasEndpointsAt s E (level s ⟨2 * s - 1, by omega⟩)
        (level s ⟨2 * s - 1, by omega⟩) ∧ HasRowSamples s E (e s ⟨s, by omega⟩) 2
  /-- Each of the `s-1` valley B edges has two samples at `e₀`. -/
  b_valley : (bValleyEdges s hs).Finite ∧ (bValleyEdges s hs).ncard = s - 1 ∧
    ∀ E ∈ bValleyEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 2
  /-- Each of the two exterior B edges has one sample at `e₀`. -/
  b_outer : (bOuterEdges s hs).Finite ∧ (bOuterEdges s hs).ncard = 2 ∧
    ∀ E ∈ bOuterEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 1
  /-- The sole C edge is the actual open bottom segment; its sample is `(0,c₀)`. -/
  c_edge : ∃ b : ℝ, 1 < b ∧
    let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
    {E' | IsComponentEdge s .C E'} = {E} ∧
      closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} ∧
      (-b, bottomLevel) ∈ vertices s ∧ (b, bottomLevel) ∈ vertices s ∧
      (0, bottomLevel) ∈ E ∧ edgeSamples s E = samplesC
  /-- The listed classes exhaust exactly the existing open edges. -/
  exhaustive : ∀ E : Set (ℝ × ℝ), E ∈ openEdges s ↔
    (∃ i : Fin s, E ∈ aBandEdges s i) ∨
    (∃ i : Fin (s - 1), E ∈ bMiddleEdges s hs i) ∨
    E ∈ bTopEdges s hs ∨ E ∈ bValleyEdges s hs ∨ E ∈ bOuterEdges s hs ∨
    IsComponentEdge s .C E
  /-- Every edge has a unique active component. -/
  unique_component : ∀ E ∈ openEdges s,
    ∃! F : PerturbationFamily.Component, IsComponentEdge s F E
  /-- The inactive factors are strictly negative throughout each open edge. -/
  inactive_negative : ∀ (F : PerturbationFamily.Component) E,
    IsComponentEdge s F E → ∀ p ∈ E, ∀ G : PerturbationFamily.Component,
      G ≠ F → componentValue s G p < 0
  /-- Exact total edge count. -/
  total_count : (openEdges s).Finite ∧ (openEdges s).ncard = 4 * s ^ 2 + 2
  /-- Exact A edge count. -/
  a_count : {E | IsComponentEdge s .A E}.Finite ∧
    {E | IsComponentEdge s .A E}.ncard = 2 * s ^ 2
  /-- Exact B edge count. -/
  b_count : {E | IsComponentEdge s .B E}.Finite ∧
    {E | IsComponentEdge s .B E}.ncard = 2 * s ^ 2 + 1
  /-- Exact C edge count. -/
  c_count : {E | IsComponentEdge s .C E}.Finite ∧
    {E | IsComponentEdge s .C E}.ncard = 1
  /-- Every full real A row has `2s` simple abscissas, all strictly between `-1` and `1`. -/
  a_rows : ∀ i : Fin s,
    {x : ℝ | A s (x, d s i) = 0}.Finite ∧
    {x : ℝ | A s (x, d s i) = 0}.ncard = 2 * s ∧
    ∀ x : ℝ, A s (x, d s i) = 0 → x ∈ Set.Ioo (-1 : ℝ) 1 ∧ deriv (q s) x ≠ 0
  /-- Every full real B row has `2s` simple abscissas, including rows `0` and `s`. -/
  b_rows : ∀ i : Fin (s + 1),
    {x : ℝ | B s (x, e s i) = 0}.Finite ∧
    {x : ℝ | B s (x, e s i) = 0}.ncard = 2 * s ∧
    ∀ x : ℝ, B s (x, e s i) = 0 → x ∈ Set.Ioo (-1 : ℝ) 1 ∧ deriv (q s) x ≠ 0
  /-- The full prescribed samples lie on the boundary and avoid all vertices. -/
  samples_on_edges : samples s ⊆ boundary s \ vertices s
  /-- Every sample belongs to precisely one open edge. -/
  unique_sample_edge : ∀ p ∈ samples s, ∃! E, E ∈ openEdges s ∧ p ∈ E
  /-- An edge meets exactly one of all prescribed horizontal heights, even at nonsample points. -/
  unique_height : ∀ E ∈ openEdges s,
    ∃! y : ℝ, y ∈ samplingHeights s ∧ ∃ p ∈ E, p.2 = y
  /-- All A row heights, B row heights and the bottom height are distinct. -/
  distinct_heights : Function.Injective (d s) ∧ Function.Injective (e s) ∧
    (∀ i j, d s i ≠ e s j) ∧
    (∀ i, d s i ≠ bottomLevel) ∧ (∀ i, e s i ≠ bottomLevel)
  /-- Each A sample has exactly its A factor zero. -/
  a_sample_signs : ∀ p ∈ samplesA s, A s p = 0 ∧ B s p < 0 ∧ C p < 0
  /-- Each B sample has exactly its B factor zero. -/
  b_sample_signs : ∀ p ∈ samplesB s, B s p = 0 ∧ A s p < 0 ∧ C p < 0
  /-- The C sample has exactly its C factor zero. -/
  c_sample_signs : ∀ p ∈ samplesC, C p = 0 ∧ A s p < 0 ∧ B s p < 0
  /-- Transversality uses the determinant of the two normals, not a horizontal tangent. -/
  transverse : ∀ (F : PerturbationFamily.Component), (F = .A ∨ F = .B) →
    ∀ p ∈ samples s, componentValue s F p = 0 →
      DifferentiableAt ℝ (componentValue s F) p ∧
      Matrix.det !![deriv (fun x : ℝ ↦ componentValue s F (x, p.2)) p.1,
        deriv (fun y : ℝ ↦ componentValue s F (p.1, y)) p.2; 0, 1] = deriv (q s) p.1 ∧
      deriv (q s) p.1 ≠ 0

/-- The exhaustive band classification and horizontal sampling theorem for the source host.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–222;
DAG node `G04B_BandSampling`. The only hypothesis is the source requirement `2 ≤ s`.

Proof:

1. Order every source row and determine the sign bands. HeightControl gives
c₀=1/4<e₀=89/100<c₁<⋯<c_{2s}<97/100=e_s<1. Each d_l is strictly between c_{2l−1},c_{2l}, and each
interior e_l between c_{2l},c_{2l+1}. Thus all sampling heights, including c₀, are pairwise
distinct. In (c_j,c_{j+1}) exactly 2s−j factors of R(y)=∏(y−c_i) are negative, so R is negative
for odd j and positive for even j. It is positive below c₁ and above c_{2s}. In particular
R(d_l)<0, R(e_l)>0. The positive epsilon does not change these signs.

2. Obtain the actual roof of the same boundary. Let u_B=1−H(c₀). HeightControl gives 3/4<u_B<1;
ChebyshevLevels gives the unique b>1 with q(b)=u_B, q even, and {q<u_B}=(−b,b). Let k be the
increasing inverse of H on [H(c₀),H(1)]. For −b≤x≤b define a(x)=√(1−q(x)), b_roof(x)=k(1−q(x)),
r(x)=min(a(x),b_roof(x)). The arguments lie in [H(c₀),1]⊂[H(c₀),H(1)], so these formulas use only
the inverse on its proved domain. Continuity follows from the polynomial q, square root and
inverse homeomorphism. At ±b, b_roof=c₀<a=√H(c₀); in the interior both roofs exceed c₀. For y>c₀,
B<0 implies H(y)<1−q(x) and forces |x|<b. Strict monotonicity of H on [c₀,∞) then makes B<0
equivalent to y<b_roof(x), while A<0 is equivalent to y<a(x). Therefore the original Ω is exactly
{−b<x<b,c₀<y<r(x)}. GraphStripTopology gives Γ=graph(r on [−b,b]) union [−b,b]×{c₀}.

3. Identify active factors and the marked points on the roof. At any roof point above c₀, if A=0
then B=epsilon*R(y), and if B=0 then A=−epsilon*R(y). Since the other factor must be ≤0, an A-only
point has R(y)<0 and a B-only point has R(y)>0. Conversely, at an A point with y>c₀ and R(y)<0,
B<0 implies a(x)<b_roof(x), so it is the actual roof. At a B point with y>c₀ and R(y)>0, A<0
implies b_roof(x)<a(x), with the same conclusion. A roof switch occurs exactly at y=c_j and
q(x)=1−c_j². G01 identifies these upper points and (±b,c₀) as all vertices, with no A=C or triple
vertex. Its vertices agree with SamplingData.vertices, since both specify points of Γ with at
least two zero factors. Away from these points there is exactly one active component.

4. Locate all turning heights above and below the switching levels. Put α=k(3/4), β=k(1). The
height bounds give c₀<α<e₀<c₁<⋯<c_{2s}<e_s<β<1: apply the increasing inverse to H(c₀)<3/4<H(e₀)
and H(e_s)<1<H(1), retaining the level ordering from step 1. At q=0 the B roof has height
β>c_{2s}, and R(β)>0, hence it is below the A roof of height 1; at q=1/4 the B roof has height
α<c₁, and R(α)>0, hence it is below the A roof of height √(3/4). The A minimum height satisfies
√(3/4)<9/10<c₁. The branch lemma supplies the descending abscissas
r₀=b,r_i=cos(iπ/(2s)),r_{2s}=−b. On each interval [r_{k+1},r_k], q is strictly monotone. Both
roofs are strictly decreasing functions of q on the relevant range, so their minimum is strictly
decreasing in q as well: if both individual values decrease strictly, choosing the minimizing
function at the earlier argument proves strict decrease of their minimum. Thus the actual roof is
strictly monotone along each branch, with s peaks of height β, s−1 internal valleys of height α,
and its two endpoints at c₀.

5. Place every row crossing on every branch. For any c_j, its squared level u_j=1−c_j² lies
strictly between 0 and 1/4. The branch lemma gives one and only one x in each of the 2s original
branch interiors with q(x)=u_j; at this point H(c_j)=c_j², so both roofs equal c_j. Different j
give different u_j and different x, in the strict height order of the roof on the branch. These
are precisely all upper vertices. Consequently each branch contains exactly 2s ordered upper
marked points; none is a turning point. All marked abscissas are distinct across branches since
they are interior points of disjoint branch intervals. Include −b and b as the two lower marked
endpoints.

6. Classify the strips between adjacent switching rows. GraphStripTopology, applied to all marked
roof abscissas of step 5, identifies the connected components of Γ minus V as the roof graphs over
intervals between consecutive marked abscissas, together with one open bottom segment. On each
monotone branch the two crossings at c_j,c_{j+1} are consecutive marked points globally: their
abscissa interval stays in that branch and contains no other row level. The roof height varies
strictly between those two heights, so this is one whole open edge, not a proper portion of an
edge. For odd j=2l−1 it is an A edge by step 3; for even j=2l it is a B edge. There are exactly 2s
such edges for each of the s A bands and each of the s−1 interior B bands. For an A midpoint d_l,
0<1−d_l²<1/4, so its unique branch fiber lies between the same two marked points and is the unique
sample on that edge. For an interior B midpoint e_l, monotonicity and H(e₀)>3/4, H(e_s)<1 give
0<1−H(e_l)<1/4; its unique branch fiber likewise lies between the same marked points. This proves
exactly one sample per internal edge without assuming cardinality from a picture.

7. Join the two upper pieces at each peak. At each odd interior r_i, the adjacent branches meet at
q=0 and roof height β>e_s>c_{2s}. The two closest upper marked points are their c_{2s} crossings.
Between these abscissas there is no marked point: both branch pieces have y>c_{2s}, and their
common peak is not a vertex because B=0 while A,C<0. GraphStripTopology therefore makes their
union, including the peak, one whole B edge. There are s odd indices, so s such top edges. The
value 1−H(e_s) lies in (0,1/4); each adjacent branch supplies exactly one crossing at e_s, on its
own side of the peak and between the upper marked endpoint and the peak. These are two distinct
points on the same edge. All top-band roof points are in these pieces, so this classification is
exhaustive there.

8. Join the lower pieces at internal valleys and handle the two exterior ends. At each even
interior r_i, the roof height is α<e₀<c₁. The two closest marked points on its adjacent branches
are their c₁ crossings; the valley itself has B=0 and A,C<0 and is not marked. The interval
between these two crossings is therefore one B edge, and each side contains the unique point with
height e₀. There are s−1 even interior indices, giving s−1 double-sample bottom-valley edges. The
remaining lower roof pieces run from b or −b (height c₀) to the nearest c₁ crossing on the first
or last extended branch. Each is one B edge with exactly one e₀ sample, by strict monotonicity and
the branch fiber at 1−H(e₀)∈(0,1/4). These outer branches continue past ±1 without a turn; cutting
them there would incorrectly add edges. These two exterior pieces and the internal-valley pieces
exhaust the lower band c₀<y<c₁.

9. Handle the bottom edge and finish the exhaustive counts. The remaining component is exactly
E_C={ (x,c₀):−b<x<b }. Since q(x)<u_B there, B=q(x)+H(c₀)−1<0 and A=B−epsilon*R(c₀)<0, while C=0.
It is the only C edge. Because b>1, (0,c₀) belongs to this open segment, strictly between its
endpoints. The previous cases partition all roof intervals between marked points, so no other edge
is possible. Count A edges as s*(2s)=2s². Count B edges as (s−1)*(2s)+s+(s−1)+2=2s²+1. Including
E_C gives 4s²+2 components. The top and valley joins are separate graph intervals with distinct
endpoints, not identifications of different edges.

10. Locate all samples and prove simplicity and inactive signs. For each A row, d_l∈(9/10,19/20),
hence 0<1−d_l²<1/4. For each B row, e₀≤e_l≤e_s and H is increasing, so 3/4<H(e_l)<1 and
0<1−H(e_l)<1/4. ChebyshevLevels says each full real fiber of q has exactly 2s distinct points, all
in (−1,1), with q′ nonzero. These are exactly the row abscissas in samplesA and samplesB by their
definitions; there are no extra real solutions on exterior branches. Step 1 gives
B=epsilon*R(d_l)<0 at any A sample and A=−epsilon*R(e_l)<0 at any B sample; also C=c₀−y<0. Thus
every sample has exactly its own active factor, lies on its designated edge by the preceding
explicit classification, and is outside V. The bottom sample is in E_C by step 9 and likewise has
A,B<0.

11. Verify the unique sample height on each edge. An A edge lies wholly in its band
(c_{2l−1},c_{2l}), whose only prescribed height is d_l. An interior B edge lies wholly in
(c_{2l},c_{2l+1}), whose only prescribed height is e_l. A top B edge lies in (c_{2s},β], whose
only prescribed height is e_s. A bottom B edge lies in (c₀,c₁), whose only prescribed height is
e₀. The C edge has constant height c₀. The strict row ordering from step 1 excludes every other
height on each edge. Since all samples have the correct single active factor, intersection with
the union samplesA∪samplesB∪samplesC adds no samples from another component. Hence edgeSamples is
exactly the one- or two-point set counted above.

12. Compute the horizontal intersection determinant. Differentiate the explicit polynomial
defining functions in the two real coordinates: ∇A=(q′(x),2y), ∇B=(q′(x),H′(y)). For either active
factor F, det(∇F,(0,1))=q′(x), which is nonzero by step 10. Here (0,1) is the gradient of the
horizontal-line defining function y−d_l or y−e_l. Thus the determinant is between the two normals
and proves transverse intersection of the two regular level curves. Equivalently the active-curve
tangent J∇F has nonzero vertical component q′, so it is not parallel to the horizontal tangent
(1,0).

The sets aBandEdges and bMiddleEdges encode the open bands in steps 6–8; HasEndpointsAt
records their two removed vertices. In particular, the valley and exterior lower classes are
distinguished by endpoint heights, not by their sample counts. All edge and row counts are
finite because the branch and turning-point enumerations are finite. Distinct row heights
follow from step 1. Strict inactive signs on every open edge follow from step 3 and the bottom
segment computation. Connected components of the boundary minus vertices partition that set,
which proves unique_sample_edge. Step 11 proves unique_height using every prescribed row,
not merely membership in the union of sample sets. Polynomiality gives differentiability in
the transverse field; step 12 computes its actual partial-derivative determinant.
-/
theorem bandSampling (s : ℕ) (hs : 2 ≤ s) : BandSamplingConclusion s hs := by
  rcases bandEdgeClassification s hs with
    ⟨h_a_bands, h_b_middle, h_b_top, h_b_valley, h_b_outer, h_c_edge, h_exhaustive,
      h_unique_component, h_inactive_negative, h_total_count, h_a_count, h_b_count, h_c_count,
      h_samples_on_edges, h_unique_height, h_a_sample_signs, h_b_sample_signs,
      h_c_sample_signs⟩
  refine {
    a_bands := h_a_bands
    b_middle := h_b_middle
    b_top := h_b_top
    b_valley := h_b_valley
    b_outer := h_b_outer
    c_edge := h_c_edge
    exhaustive := h_exhaustive
    unique_component := h_unique_component
    inactive_negative := h_inactive_negative
    total_count := h_total_count
    a_count := h_a_count
    b_count := h_b_count
    c_count := h_c_count
    samples_on_edges := h_samples_on_edges
    unique_height := h_unique_height
    a_sample_signs := h_a_sample_signs
    b_sample_signs := h_b_sample_signs
    c_sample_signs := h_c_sample_signs
    a_rows := sampling_a_rows s hs
    b_rows := sampling_b_rows s hs
    distinct_heights := sampling_distinct_heights s
    unique_sample_edge := ?_
    transverse := ?_ }
  · intro p hp
    have hpD := h_samples_on_edges hp
    refine ⟨connectedComponentIn (boundary s \ vertices s) p,
      ⟨⟨⟨p, hpD⟩, rfl⟩, mem_connectedComponentIn hpD⟩, ?_⟩
    rintro E ⟨⟨q, rfl⟩, hpE⟩
    exact connectedComponentIn_eq hpE
  · intro F hF p hp hz
    obtain ⟨hd, hdet⟩ := horizontal_normal s F hF p
    refine ⟨hd, hdet, ?_⟩
    rcases hF with rfl | rfl
    · change A s p = 0 at hz
      rcases hp with (ha | hb) | hc
      · rcases p with ⟨x, y⟩
        rcases ha with ⟨⟨i, rfl⟩, ha⟩
        exact ((sampling_a_rows s hs i).2.2 x ha).2
      · exact False.elim ((h_b_sample_signs p hb).2.1.ne hz)
      · exact False.elim ((h_c_sample_signs p hc).2.1.ne hz)
    · change B s p = 0 at hz
      rcases hp with (ha | hb) | hc
      · exact False.elim ((h_a_sample_signs p ha).2.1.ne hz)
      · rcases p with ⟨x, y⟩
        rcases hb with ⟨⟨i, rfl⟩, hb⟩
        exact ((sampling_b_rows s hs i).2.2 x hb).2
      · exact False.elim ((h_c_sample_signs p hc).2.2.ne hz)

end Hilbert16.SamplingData
