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
public import LeanPool.Hilbert16.Proof.Geometry.TurningArcGeometry

/-! # Turning Band Crossings -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- Geometric classification and horizontal crossing counts in the extreme B bands.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 179–193,
and §2.3, lines 217–222. DAG node: `G04B_TurningBandCrossings`.

The proof combines TurningArcSections with the remaining whole-edge
identification in TurningArcGeometry. The sections here are intersections
with a horizontal line, not filtered sampling sets. No sampling-set identity is
assumed. All cardinalities are positive under `2 ≤ s`, so they imply finiteness.

Source proof route (the geometric steps are isolated in TurningArcGeometry):

1. Apply HeightControl and ChebyshevLevels. Put u=1-H(c₀), and let b>1 be
   the positive solution q(b)=u. Evenness and exterior strict monotonicity give
   {q<u}=(-b,b). Let k be the increasing inverse of H on [H(c₀),H(1)]. For
   x in [-b,b], the value 1-q(x) lies in [H(c₀),1]. The two candidate roofs
   are sqrt(1-q(x)) and k(1-q(x)); their minimum r is continuous, equals c₀
   at both tips and exceeds c₀ inside. The inequalities A,B,C<0 identify the
   original domain with {-b<x<b, c₀<y<r(x)}. GraphStripTopology identifies
   its actual boundary with this graph and the bottom segment.

2. At an A point B=epsilon*R(y), and at a B point A=-epsilon*R(y).
   Above the last level or between c₀ and the first level all 2s factors
   of R have the same sign, hence R>0. Thus in these extreme bands the
   roof is the B roof and its points away from the tips have A,C<0.
   The upper vertices are precisely y=c_j, q(x)=1-c_j²; the bottom vertices
   are (±b,c₀), by ChebyshevGeometry. These are exactly SamplingData.vertices.

3. Write alpha=k(3/4), beta=k(1). HeightControl gives
   c₀<alpha<e₀<c₁<...<c_(2s)<e_s<beta<1. The original branch endpoints
   t_i=cos(i*pi/(2s)) have q=0 at odd i and q=1/4 at even i. Extend the
   two exterior endpoints to ±b. ChebyshevBranches makes q strictly monotone
   on each extended branch, with no extra turn at ±1. Both roof functions
   are strictly decreasing in q; their minimum is also strictly decreasing
   (compare with whichever function minimizes at the larger q argument).
   Each level c_j therefore has exactly one crossing on each branch, in
   the original open branch: 0<1-c_j²<1/4. Different branches and different
   levels have distinct crossing abscissas. Mark these points and both tips.

4. Sort all marked abscissas and apply the marked-component clause of
   GraphStripTopology. The roof over each interval between consecutive marks
   is one entire connected component after vertices are removed, with its
   two endpoint vertices as closure minus the edge. Every such roof arc is
   one of these components. In particular an unmarked turning point remains
   inside its component; it does not cut the component into two edges.

5. At each of the s odd indices join the two branch pieces from their
   c_(2s) crossings through the peak of height beta. They contain no other
   mark, so step 4 makes them a whole B edge, with both endpoint heights
   c_(2s). Distinct odd indices give disjoint intervals and therefore distinct
   edges. Strict branch monotonicity shows that every top-band point belongs
   to one of them, so this list exhausts the top edges. Since
   0<1-H(e_s)<1-c_(2s)²<1/4, each adjacent branch has exactly one e_s
   crossing in its piece. These are distinct and are the only two crossings.
   This proves the top edge and horizontal-section cardinalities.

6. At each of the s-1 even interior indices join the two pieces from their
   c₁ crossings through the valley of height alpha. Again they have no other
   mark, form one B edge and have both endpoint heights c₁. Their intervals
   are disjoint and have two e₀ crossings, one on each side of the valley,
   because 0<1-c₁²<1-H(e₀)<1/4. The only other bottom-band roof pieces
   are the two exterior intervals from a tip to its nearest c₁ crossing.
   Each is one B edge with endpoint heights c₀,c₁, and one e₀ crossing on
   its extended monotone branch. They remain single edges through ±1.
   All bottom-band points lie in these pieces, so the classes selected by
   their endpoint heights are exactly the s-1 valleys and two exterior edges.
   The strict inequalities exclude a coincident endpoint, sample or turn.

For s=2 this gives two top edges, one valley and two exterior edges. No
classification of the interior bands is used and no boundary definition changes.
-/
theorem turningBandCrossings (s : ℕ) (hs : 2 ≤ s) :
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
    -- b_top
    ((bTopEdges s hs).ncard = s ∧
    ∀ E ∈ bTopEdges s hs,
      HasEndpointsAt s E (level s ⟨2 * s - 1, by omega⟩)
        (level s ⟨2 * s - 1, by omega⟩) ∧ (E ∩ {p | p.2 = e s ⟨s, by omega⟩}).ncard = 2) ∧
    -- b_valley
    ((bValleyEdges s hs).ncard = s - 1 ∧
    ∀ E ∈ bValleyEdges s hs, (E ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard = 2) ∧
    -- b_outer
    ((bOuterEdges s hs).ncard = 2 ∧
    ∀ E ∈ bOuterEdges s hs, (E ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard = 1) := by
  dsimp only
  obtain ⟨⟨htop,hends⟩,hvalley,houter⟩ := turningArcGeometry s hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← htop]
    simpa using Set.ncard_range_of_injective (topTurningArc_injective s hs)
  · intro E hE
    obtain ⟨i,rfl⟩ := htop.symm ▸ hE
    exact ⟨hends i, topTurningArc_section s hs i⟩
  · rw [← hvalley]
    simpa using Set.ncard_range_of_injective (valleyTurningArc_injective s hs)
  · intro E hE
    obtain ⟨i,rfl⟩ := hvalley.symm ▸ hE
    exact valleyTurningArc_section s hs i
  · rw [← houter]
    simpa using Set.ncard_range_of_injective (outerTurningArc_injective s hs)
  · intro E hE
    obtain ⟨i,rfl⟩ := houter.symm ▸ hE
    exact outerTurningArc_section s hs i

end Hilbert16.SamplingData
