/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import Mathlib.Data.Set.Card
public import LeanPool.Hilbert16.Proof.Geometry.LowBandEndpoints
public import LeanPool.Hilbert16.Proof.Geometry.EdgeHeightBands

/-! # Band Edge Exhaustion -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- The six source edge classes exhaust the actual connected components.
No class is defined by a sampling cardinality.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
lines 179–193, and §2.3, lines 217–222. The only hypothesis is `2 ≤ s`.
The sets below are exactly the sets in `bandEdgeEnumeration`; edges remain the
actual connected components of the original boundary with its vertices removed.

Proof (remaining formalization obligation):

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

DAG node `G04B_BandEdgeExhaustion`.
For the reverse implication, every displayed class includes IsComponentEdge,
whose first conjunct is membership in openEdges. For the forward implication,
classify each successive marked-abscissa interval: within one branch it joins
adjacent row heights; across an unmarked turn it joins two top or two first-row
crossings; at the two tips it joins the bottom to the first row. These are precisely
the five upper alternatives, and the remaining bottom component is a C edge.
The low-band alternatives use actual closure endpoints, supplied by graph-strip
components, so no assertion follows just from drawing a level band.
-/
theorem bandEdgeExhaustion (s : ℕ) (hs : 2 ≤ s) :
    let HasEndpointsAt (s : ℕ) (E : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
      ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b
    let aBandEdges (s : ℕ) (i : Fin s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .A E ∧ ∀ p ∈ E,
        level s ⟨2 * i.val, by omega⟩ < p.2 ∧
          p.2 < level s ⟨2 * i.val + 1, by omega⟩}
    let bMiddleEdges (s : ℕ) (hs : 2 ≤ s) (i : Fin (s - 1)) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
        level s ⟨2 * i.val + 1, by omega⟩ < p.2 ∧
          p.2 < level s ⟨2 * i.val + 2, by omega⟩}
    let bTopEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
        level s ⟨2 * s - 1, by omega⟩ < p.2}
    let bValleyEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt s E (level s ⟨0, by omega⟩) (level s ⟨0, by omega⟩)}
    let bOuterEdges (s : ℕ) (hs : 2 ≤ s) : Set (Set (ℝ × ℝ)) :=
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt s E bottomLevel (level s ⟨0, by omega⟩)}
    -- exhaustive
    (∀ E : Set (ℝ × ℝ), E ∈ openEdges s ↔
    (∃ i : Fin s, E ∈ aBandEdges s i) ∨
    (∃ i : Fin (s - 1), E ∈ bMiddleEdges s hs i) ∨
    E ∈ bTopEdges s hs ∨ E ∈ bValleyEdges s hs ∨ E ∈ bOuterEdges s hs ∨
    IsComponentEdge s .C E) := by
  dsimp only
  intro E
  constructor
  · intro hE
    obtain ⟨F, hF, _⟩ := edge_unique_component s E hE
    cases F with
    | A =>
      obtain ⟨i, hi⟩ := aEdge_height_band s hs E hF
      exact Or.inl ⟨i, hF, hi⟩
    | B =>
      rcases bEdge_height_band s hs E hF with ⟨i, hi⟩ | htop | hlo
      · exact Or.inr (Or.inl ⟨i, hF, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hF, htop⟩))
      · rcases lowBEdge_endpoints s hs E hF hlo with hvalley | houter
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hF, hlo, hvalley⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hF, hlo, houter⟩))))
    | C => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF))))
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | htop | hvalley | houter | hc)
    · exact hi.1.1
    · exact hi.1.1
    · exact htop.1.1
    · exact hvalley.1.1
    · exact houter.1.1
    · exact hc.1

end Hilbert16.SamplingData
