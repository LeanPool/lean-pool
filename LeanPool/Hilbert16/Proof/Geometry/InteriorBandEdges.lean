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
public import LeanPool.Hilbert16.Proof.Geometry.InteriorBandComponents
public import LeanPool.Hilbert16.Proof.Geometry.InteriorBandSampleRows
public import LeanPool.Hilbert16.Proof.Geometry.BandSectionCounting
public import LeanPool.Hilbert16.Proof.Geometry.SamplingBoundary

/-! # Interior Band Edges -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData

/-- Each interior A or B band has exactly 2s edges, with the prescribed endpoints
and exactly one sample at its midpoint height.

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

Formalization: `interiorBandComponents` isolates the remaining graph-component
geometry (steps 2–6). `bandSectionCounting` proves the section-to-edge bijection,
and `a_band_sample_row`/`b_band_sample_row` prove step 11. The proof below combines
these with the full real row counts. It introduces no additional assumptions;
its remaining transitive geometric obligation has DAG node
`G04B_InteriorBandComponents`.

DAG node `G04B_InteriorBandEdges`.
-/
theorem interiorBandEdges (s : ℕ) (hs : 2 ≤ s) :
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
      HasRowSamples s E (e s ⟨i.val + 1, by omega⟩) 1) := by
  have hsingle (E : Set (ℝ × ℝ)) (y : ℝ)
      (h : ∃! p : ℝ × ℝ, p ∈ E ∧ p.2 = y) :
      (E ∩ {p | p.2 = y}).Finite ∧ (E ∩ {p | p.2 = y}).ncard = 1 := by
    obtain ⟨p, hp, hu⟩ := h
    have heq : E ∩ {p | p.2 = y} = {p} := by
      ext q
      constructor
      · intro hq
        exact hu q hq
      · intro hq
        exact (Set.mem_singleton_iff.mp hq) ▸ hp
    rw [heq]
    exact ⟨Set.finite_singleton p, Set.ncard_singleton p⟩
  dsimp only
  constructor
  · intro i
    let 𝓔 : Set (Set (ℝ × ℝ)) := {E | IsComponentEdge s .A E ∧ ∀ p ∈ E,
      level s ⟨2*i.val, by omega⟩ < p.2 ∧ p.2 < level s ⟨2*i.val+1, by omega⟩}
    obtain ⟨hcover, hgeom⟩ := interiorBandComponents s hs ⟨2*i.val, by omega⟩
      (by dsimp; omega) .A (by simp)
    have hy := d_between_levels s hs i
    have hcross := fun E hE ↦ (hgeom E hE).2 (d s i) hy
    have hcount := bandSectionCounting s .A 𝓔 (d s i) (fun _ hE ↦ hE.1)
      (fun x hx ↦ samples_on_boundary s hs (Or.inl (Or.inl ⟨⟨i, rfl⟩, hx⟩)))
      (hcover (d s i) hy) hcross (sampling_a_rows s hs i).1
    refine ⟨hcount.1, hcount.2.trans (sampling_a_rows s hs i).2.1, ?_⟩
    intro E hE
    have hrow := a_band_sample_row s hs i E hE.1 hE.2
    have hcard := hsingle E (d s i) (hcross E hE)
    exact ⟨(hgeom E hE).1, hrow, hrow ▸ hcard⟩
  · intro i
    let 𝓔 : Set (Set (ℝ × ℝ)) := {E | IsComponentEdge s .B E ∧ ∀ p ∈ E,
      level s ⟨2*i.val+1, by omega⟩ < p.2 ∧ p.2 < level s ⟨2*i.val+2, by omega⟩}
    obtain ⟨hcover, hgeom⟩ := interiorBandComponents s hs ⟨2*i.val+1, by omega⟩
      (by dsimp; omega) .B (by simp)
    have hy : level s ⟨2*i.val+1, by omega⟩ < e s ⟨i.val+1, by omega⟩ ∧
        e s ⟨i.val+1, by omega⟩ < level s ⟨2*i.val+2, by omega⟩ := by
      have h := e_between_levels s hs ⟨i.val+1, by omega⟩ (by simp) (by dsimp; omega)
      simpa only [show 2*(i.val+1) = 2*i.val+2 by omega,
        show 2*i.val+2-1 = 2*i.val+1 by omega] using h
    have hcross := fun E hE ↦ (hgeom E hE).2 (e s ⟨i.val+1, by omega⟩) hy
    have hcount := bandSectionCounting s .B 𝓔 (e s ⟨i.val+1, by omega⟩)
      (fun _ hE ↦ hE.1)
      (fun x hx ↦ samples_on_boundary s hs
        (Or.inl (Or.inr ⟨⟨⟨i.val+1, by omega⟩, rfl⟩, hx⟩)))
      (hcover (e s ⟨i.val+1, by omega⟩) hy) hcross
      (sampling_b_rows s hs ⟨i.val+1, by omega⟩).1
    refine ⟨hcount.1,
      hcount.2.trans (sampling_b_rows s hs ⟨i.val+1, by omega⟩).2.1, ?_⟩
    intro E hE
    have hrow := b_band_sample_row s hs i E hE.1 hE.2
    have hcard := hsingle E (e s ⟨i.val+1, by omega⟩) (hcross E hE)
    exact ⟨(hgeom E hE).1, hrow, hrow ▸ hcard⟩

end Hilbert16.SamplingData
