/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingRows
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevBranches
public import LeanPool.Hilbert16.Proof.Geometry.BandEdgeEnumeration
public import LeanPool.Hilbert16.Proof.Geometry.SamplingBoundary
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Geometric edge classification remaining after the sampling-row calculation

Source: §2.3, lines 217–222. DAG node `G04B_BandEdgeClassification`.
The local predicates below expand exactly the existing frozen BandSampling predicates;
this avoids an import cycle without relocating or changing those declarations.
This module has one named proof obligation. It does not assume the classification.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- The geometric part of the band classification for the source host.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–222;
DAG node `G04B_BandEdgeClassification`. The only hypothesis is the source requirement `2 ≤ s`.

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
theorem bandEdgeClassification (s : ℕ) (hs : 2 ≤ s) :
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
    let samplingHeights (s : ℕ) : Set ℝ :=
      Set.range (d s) ∪ Set.range (e s) ∪ {bottomLevel}
    let HasRowSamples (s : ℕ) (E : Set (ℝ × ℝ)) (y : ℝ) (n : ℕ) : Prop :=
      edgeSamples s E = E ∩ {p | p.2 = y} ∧
        (edgeSamples s E).Finite ∧ (edgeSamples s E).ncard = n
    -- a_bands
    (∀ i : Fin s,
    (aBandEdges s i).Finite ∧ (aBandEdges s i).ncard = 2 * s ∧
    ∀ E ∈ aBandEdges s i,
      HasEndpointsAt s E (level s ⟨2 * i.val, by omega⟩)
        (level s ⟨2 * i.val + 1, by omega⟩) ∧ HasRowSamples s E (d s i) 1) ∧
    -- b_middle
    (∀ i : Fin (s - 1),
    (bMiddleEdges s hs i).Finite ∧ (bMiddleEdges s hs i).ncard = 2 * s ∧
    ∀ E ∈ bMiddleEdges s hs i,
      HasEndpointsAt s E (level s ⟨2 * i.val + 1, by omega⟩)
        (level s ⟨2 * i.val + 2, by omega⟩) ∧
      HasRowSamples s E (e s ⟨i.val + 1, by omega⟩) 1) ∧
    -- b_top
    ((bTopEdges s hs).Finite ∧ (bTopEdges s hs).ncard = s ∧
    ∀ E ∈ bTopEdges s hs,
      HasEndpointsAt s E (level s ⟨2 * s - 1, by omega⟩)
        (level s ⟨2 * s - 1, by omega⟩) ∧ HasRowSamples s E (e s ⟨s, by omega⟩) 2) ∧
    -- b_valley
    ((bValleyEdges s hs).Finite ∧ (bValleyEdges s hs).ncard = s - 1 ∧
    ∀ E ∈ bValleyEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 2) ∧
    -- b_outer
    ((bOuterEdges s hs).Finite ∧ (bOuterEdges s hs).ncard = 2 ∧
    ∀ E ∈ bOuterEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 1) ∧
    -- c_edge
    (∃ b : ℝ, 1 < b ∧
    let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
    {E' | IsComponentEdge s .C E'} = {E} ∧
      closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} ∧
      (-b, bottomLevel) ∈ vertices s ∧ (b, bottomLevel) ∈ vertices s ∧
      (0, bottomLevel) ∈ E ∧ edgeSamples s E = samplesC) ∧
    -- exhaustive
    (∀ E : Set (ℝ × ℝ), E ∈ openEdges s ↔
    (∃ i : Fin s, E ∈ aBandEdges s i) ∨
    (∃ i : Fin (s - 1), E ∈ bMiddleEdges s hs i) ∨
    E ∈ bTopEdges s hs ∨ E ∈ bValleyEdges s hs ∨ E ∈ bOuterEdges s hs ∨
    IsComponentEdge s .C E) ∧
    -- unique_component
    (∀ E ∈ openEdges s,
    ∃! F : PerturbationFamily.Component, IsComponentEdge s F E) ∧
    -- inactive_negative
    (∀ (F : PerturbationFamily.Component) E,
    IsComponentEdge s F E → ∀ p ∈ E, ∀ G : PerturbationFamily.Component,
      G ≠ F → componentValue s G p < 0) ∧
    -- total_count
    ((openEdges s).Finite ∧ (openEdges s).ncard = 4 * s ^ 2 + 2) ∧
    -- a_count
    ({E | IsComponentEdge s .A E}.Finite ∧
    {E | IsComponentEdge s .A E}.ncard = 2 * s ^ 2) ∧
    -- b_count
    ({E | IsComponentEdge s .B E}.Finite ∧
    {E | IsComponentEdge s .B E}.ncard = 2 * s ^ 2 + 1) ∧
    -- c_count
    ({E | IsComponentEdge s .C E}.Finite ∧
    {E | IsComponentEdge s .C E}.ncard = 1) ∧
    -- samples_on_edges
    (samples s ⊆ boundary s \ vertices s) ∧
    -- unique_height
    (∀ E ∈ openEdges s,
    ∃! y : ℝ, y ∈ samplingHeights s ∧ ∃ p ∈ E, p.2 = y) ∧
    -- a_sample_signs
    (∀ p ∈ samplesA s, A s p = 0 ∧ B s p < 0 ∧ C p < 0) ∧
    -- b_sample_signs
    (∀ p ∈ samplesB s, B s p = 0 ∧ A s p < 0 ∧ C p < 0) ∧
    -- c_sample_signs
    (∀ p ∈ samplesC, C p = 0 ∧ A s p < 0 ∧ B s p < 0) := by
  classical
  dsimp only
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
  let samplingHeights (s : ℕ) : Set ℝ :=
    Set.range (d s) ∪ Set.range (e s) ∪ {bottomLevel}
  let HasRowSamples (s : ℕ) (E : Set (ℝ × ℝ)) (y : ℝ) (n : ℕ) : Prop :=
    edgeSamples s E = E ∩ {p | p.2 = y} ∧
      (edgeSamples s E).Finite ∧ (edgeSamples s E).ncard = n
  obtain ⟨hA, hM, hT, hV, hO, hC, hEx⟩ := bandEdgeEnumeration s hs
  have row_eq {E : Set (ℝ × ℝ)} {y z : ℝ} {n m : ℕ}
      (hn : 0 < n) (hy : HasRowSamples s E y n) (hz : HasRowSamples s E z m) :
      y = z ∧ n = m := by
    obtain ⟨p, hp⟩ := (Set.ncard_pos hy.2.1).mp (by omega)
    exact ⟨((hy.1 ▸ hp).2).symm.trans ((hz.1 ▸ hp).2), hy.2.2.symm.trans hz.2.2⟩
  have hlabel {E : Set (ℝ × ℝ)} {F G : PerturbationFamily.Component}
      (hF : IsComponentEdge s F E) (hG : IsComponentEdge s G E) : F = G :=
    (edge_unique_component s E hF.1).unique hF hG
  have hAset : {E | IsComponentEdge s .A E} = ⋃ i, aBandEdges s i := by
    ext E
    constructor
    · intro he
      rcases (hEx E).mp he.1 with ⟨i, hi⟩ | ⟨i, hi⟩ | hi | hi | hi | hi
      · exact Set.mem_iUnion.mpr ⟨i, hi⟩
      all_goals cases hlabel he (by first | exact hi.1 | exact hi)
    · intro he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      exact hi.1
  have hAdisj : Pairwise (fun i j : Fin s ↦ Disjoint (aBandEdges s i) (aBandEdges s j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro E hi hj
    have h := (row_eq (by decide) ((hA i).2.2 E hi).2 ((hA j).2.2 E hj).2).1
    exact hij ((sampling_distinct_heights s).1 h)
  have hAfin : (⋃ i, aBandEdges s i).Finite := Set.finite_iUnion (fun i ↦ (hA i).1)
  have hAn : (⋃ i, aBandEdges s i).ncard = 2 * s ^ 2 := by
    rw [Set.ncard_iUnion_of_finite (fun i ↦ (hA i).1) hAdisj]
    simp only [finsum_eq_sum_of_fintype, (hA _).2.1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  let b : (Fin (s - 1) ⊕ Fin 3) → Set (Set (ℝ × ℝ)) :=
    Sum.elim (bMiddleEdges s hs) ![bTopEdges s hs, bValleyEdges s hs, bOuterEdges s hs]
  let rowB : (Fin (s - 1) ⊕ Fin 3) → Fin (s + 1) :=
    Sum.elim (fun i ↦ ⟨i.val + 1, by omega⟩)
      ![⟨s, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let numB : (Fin (s - 1) ⊕ Fin 3) → ℕ := Sum.elim (fun _ ↦ 1) ![2, 2, 1]
  have hBrow (i) (E) (hE : E ∈ b i) : HasRowSamples s E (e s (rowB i)) (numB i) := by
    cases i with
    | inl i => exact ((hM i).2.2 E hE).2
    | inr i =>
      fin_cases i
      · exact (hT.2.2 E hE).2
      · exact hV.2.2 E hE
      · exact hO.2.2 E hE
  have hBpos (i) : 0 < numB i := by
    cases i with
    | inl i => norm_num [numB]
    | inr i => fin_cases i <;> norm_num [numB]
  have hBkey : Function.Injective (fun i ↦ (rowB i, numB i)) := by
    intro i j hij
    have hr := congrArg (fun p ↦ (p.1 : Fin (s+1)).val) hij
    have hn := congrArg Prod.snd hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        congr 1
        apply Fin.ext
        dsimp [rowB] at hr
        omega
      | inr j =>
        fin_cases j <;> simp [rowB, numB] at hr hn
    | inr i =>
      cases j with
      | inl j =>
        fin_cases i <;> simp [rowB, numB] at hr hn
      | inr j =>
        fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [rowB, numB] at hr hn; omega)
  have hBdisj : Pairwise (fun i j ↦ Disjoint (b i) (b j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro E hi hj
    obtain ⟨hr, hn⟩ := row_eq (hBpos i) (hBrow i E hi) (hBrow j E hj)
    exact hij (hBkey (Prod.ext ((sampling_distinct_heights s).2.1 hr) hn))
  have hBfin (i) : (b i).Finite := by
    cases i with
    | inl i => exact (hM i).1
    | inr i =>
      fin_cases i <;> first | exact hT.1 | exact hV.1 | exact hO.1
  have hBcard (i) : (b i).ncard = Sum.elim (fun _ : Fin (s-1) ↦ 2*s) ![s,s-1,2] i := by
    cases i with
    | inl i => exact (hM i).2.1
    | inr i =>
      fin_cases i <;> first | exact hT.2.1 | exact hV.2.1 | exact hO.2.1
  have hBset : {E | IsComponentEdge s .B E} = ⋃ i, b i := by
    ext E
    constructor
    · intro he
      rcases (hEx E).mp he.1 with ⟨i, hi⟩ | ⟨i, hi⟩ | hi | hi | hi | hi
      · cases hlabel he hi.1
      · exact Set.mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inr 0, hi⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inr 1, hi⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inr 2, hi⟩
      · cases hlabel he hi
    · intro he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      cases i with
      | inl i => exact hi.1
      | inr i => fin_cases i <;> exact hi.1
  have hBfinite : (⋃ i, b i).Finite := Set.finite_iUnion hBfin
  have hBn : (⋃ i, b i).ncard = 2 * s ^ 2 + 1 := by
    rw [Set.ncard_iUnion_of_finite hBfin hBdisj]
    simp only [finsum_eq_sum_of_fintype, hBcard, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (s - 1) * (2 * s) + (s + (s - 1) + 2) = 2 * s ^ 2 + 1
    have hsub : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
    nlinarith
  have hAc : {E | IsComponentEdge s .A E}.Finite ∧
      {E | IsComponentEdge s .A E}.ncard = 2*s^2 := by rw [hAset]; exact ⟨hAfin, hAn⟩
  have hBc : {E | IsComponentEdge s .B E}.Finite ∧
      {E | IsComponentEdge s .B E}.ncard = 2*s^2+1 := by rw [hBset]; exact ⟨hBfinite, hBn⟩
  have hCc : {E | IsComponentEdge s .C E}.Finite ∧
      {E | IsComponentEdge s .C E}.ncard = 1 := by
    obtain ⟨w, hw, heq, _⟩ := hC
    rw [heq]
    exact ⟨Set.finite_singleton _, Set.ncard_singleton _⟩
  have hdisj (F G : PerturbationFamily.Component) (hne : F ≠ G) :
      Disjoint {E | IsComponentEdge s F E} {E | IsComponentEdge s G E} :=
    Set.disjoint_left.mpr (fun _ hF hG ↦ hne (hlabel hF hG))
  have htotal : openEdges s = {E | IsComponentEdge s .A E} ∪
      ({E | IsComponentEdge s .B E} ∪ {E | IsComponentEdge s .C E}) := by
    ext E
    constructor
    · intro he
      obtain ⟨F, hF, _⟩ := edge_unique_component s E he
      cases F
      · exact Or.inl hF
      · exact Or.inr (Or.inl hF)
      · exact Or.inr (Or.inr hF)
    · rintro (he | he | he) <;> exact he.1
  have htotalc : (openEdges s).Finite ∧ (openEdges s).ncard = 4*s^2+2 := by
    rw [htotal]
    refine ⟨hAc.1.union (hBc.1.union hCc.1), ?_⟩
    rw [Set.ncard_union_eq ((hdisj .A .B (by decide)).union_right
      (hdisj .A .C (by decide))) hAc.1 (hBc.1.union hCc.1),
      Set.ncard_union_eq (hdisj .B .C (by decide)) hBc.1 hCc.1,
      hAc.2, hBc.2, hCc.2]
    omega
  have hheight : ∀ E ∈ openEdges s,
      ∃! y : ℝ, y ∈ samplingHeights s ∧ ∃ p ∈ E, p.2 = y := by
    intro E hE
    have hrow (y n) (hy : y ∈ samplingHeights s) (hn : 0 < n)
        (hr : HasRowSamples s E y n) :
        ∃! y : ℝ, y ∈ samplingHeights s ∧ ∃ p ∈ E, p.2 = y :=
      edge_sample_height_unique s hs E hE y hy hr.1
        ((Set.ncard_pos hr.2.1).mp (by omega))
    rcases (hEx E).mp hE with ⟨i, hi⟩ | ⟨i, hi⟩ | hi | hi | hi | hi
    · exact hrow _ 1 (Or.inl (Or.inl ⟨i, rfl⟩)) (by decide) ((hA i).2.2 E hi).2
    · exact hrow _ 1 (Or.inl (Or.inr ⟨_, rfl⟩)) (by decide) ((hM i).2.2 E hi).2
    · exact hrow _ 2 (Or.inl (Or.inr ⟨_, rfl⟩)) (by decide) (hT.2.2 E hi).2
    · exact hrow _ 2 (Or.inl (Or.inr ⟨_, rfl⟩)) (by decide) (hV.2.2 E hi)
    · exact hrow _ 1 (Or.inl (Or.inr ⟨_, rfl⟩)) (by decide) (hO.2.2 E hi)
    · obtain ⟨p, hp⟩ := hi.2.1
      have hpC := hi.2.2 hp
      change bottomLevel - p.2 = 0 at hpC
      refine ⟨bottomLevel, ⟨Or.inr rfl, p, hp, by linarith⟩, ?_⟩
      rintro y ⟨_, q, hq, hqy⟩
      have hqC := hi.2.2 hq
      change bottomLevel - q.2 = 0 at hqC
      linarith
  exact ⟨hA, hM, hT, hV, hO, hC, hEx, edge_unique_component s,
    edge_inactive_negative s, htotalc, hAc, hBc, hCc, samples_on_boundary s hs,
    hheight, sampling_signs s hs⟩

end Hilbert16.SamplingData
