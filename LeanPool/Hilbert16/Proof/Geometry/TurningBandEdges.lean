/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningBandCrossings
public import LeanPool.Hilbert16.Proof.Geometry.TurningBandSections
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import Mathlib.Data.Set.Card

/-! # Turning Band Edges -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- The top, valley and exterior B edges have their exact numbers and sample
multiplicities, with their source endpoint heights.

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

DAG node `G04B_TurningBandEdges`.
-/
theorem turningBandEdges (s : ℕ) (hs : 2 ≤ s) :
    let HasEndpointsAt (s : ℕ) (E : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
      ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b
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
    let HasRowSamples (s : ℕ) (E : Set (ℝ × ℝ)) (y : ℝ) (n : ℕ) : Prop :=
      edgeSamples s E = E ∩ {p | p.2 = y} ∧
        (edgeSamples s E).Finite ∧ (edgeSamples s E).ncard = n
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
    ∀ E ∈ bOuterEdges s hs, HasRowSamples s E (e s ⟨0, by omega⟩) 1) := by
  dsimp only
  obtain ⟨⟨htc, ht⟩, ⟨hvc, hv⟩, ⟨hoc, ho⟩⟩ := turningBandCrossings s hs
  refine ⟨⟨?_, htc, ?_⟩, ⟨?_, hvc, ?_⟩, ⟨?_, hoc, ?_⟩⟩
  · exact Set.finite_of_ncard_pos (by rw [htc]; omega)
  · intro E hE
    obtain ⟨hend, hn⟩ := ht E hE
    have hrow := b_top_edgeSamples s hs E hE.1 hE.2
    have hcount : (edgeSamples s E).ncard = 2 := by rw [hrow]; exact hn
    exact ⟨hend, hrow, Set.finite_of_ncard_pos (by rw [hcount]; decide), hcount⟩
  · exact Set.finite_of_ncard_pos (by rw [hvc]; omega)
  · intro E hE
    have hrow := b_lower_edgeSamples s hs E hE.1 (fun p hp ↦ (hE.2.1 p hp).2)
    have hcount : (edgeSamples s E).ncard = 2 := by rw [hrow]; exact hv E hE
    exact ⟨hrow, Set.finite_of_ncard_pos (by rw [hcount]; decide), hcount⟩
  · exact Set.finite_of_ncard_pos (by rw [hoc]; omega)
  · intro E hE
    have hrow := b_lower_edgeSamples s hs E hE.1 (fun p hp ↦ (hE.2.1 p hp).2)
    have hcount : (edgeSamples s E).ncard = 1 := by rw [hrow]; exact ho E hE
    exact ⟨hrow, Set.finite_of_ncard_pos (by rw [hcount]; decide), hcount⟩

end Hilbert16.SamplingData
