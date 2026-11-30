/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningArcSections
public import LeanPool.Hilbert16.Proof.Geometry.TurningArcCoverage
public import LeanPool.Hilbert16.Proof.Geometry.TurningArcComponents
public import LeanPool.Hilbert16.Proof.Geometry.TurningArcEndpoints

/-! Whole-edge identification for explicit extreme-band B arcs.
Source: §2.1, lines 179–193; §2.3, lines 217–222.
DAG node: `G04B_TurningArcGeometry`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- The explicit extreme-band algebraic arcs are exactly the actual B edges in
those bands, with the indicated endpoint vertices.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
lines 179–193, and §2.3, lines 217–222. This is the remaining topological
identification, separate from the proved horizontal-section computations.

Proof to formalize:
1. Use ChebyshevGeometry.exists_geometry for the exact graph-strip boundary
and its complete upper and bottom vertex description. Write b for halfWidth,
r for the roof, t_i for turningPartition s i. HeightControl makes H strictly
increasing on [c₀,∞). The vertical inequalities of the original domain give
r(x)=min(sqrt(1-q(x)),H⁻¹(1-q(x))) on [-b,b]. Both terms strictly decrease
with q wherever they occur. The upper vertices are exactly the crossings of
r with c_j, one per original monotone q branch for each j; the two tips have
height c₀. There are no further marked abscissas.
2. Above c_(2s) and between c₀ and c₁, R is positive (all 2s factors have
the same sign). Thus a point with B=0 in either band has A=-epsilon*R<0
and C<0 and lies on the inverse-height roof. Conversely the roof there has
B=0: the smaller roof is the inverse-height one. In particular the sets in
this theorem use the original boundary, not a replacement curve.
3. On each adjacent pair of branches around t_(2i+1), q decreases from
1/4 to zero and increases back to 1/4 in the spatial direction. The two
c_(2s) crossings bound an open interval inside (t_(2i+2),t_(2i)). Its roof
is exactly topTurningArc i, including its unmarked turning point. No other
vertex lies between these endpoints, since its height would be another
c_j≤c_(2s). Apply the marked-component clause of graphStripTopology to
this consecutive pair of marked abscissas. It is one whole open edge,
and closure minus the edge is exactly its two distinct c_(2s) vertices.
Every roof point above c_(2s) lies in exactly one such interval, by the
complete branch decomposition; equality of connected components proves
that these arcs exhaust the top B edges.
4. Around t_(2i+2), q increases from zero to 1/4 and decreases to zero.
The two c₁ crossings bound an interval inside (t_(2i+3),t_(2i+1)); the
roof is below c₁ there and above c₀ since H(c₀)<1/4<3/4≤1-q.
This is exactly valleyTurningArc i. The same marked-interval argument
proves that it is a whole B edge with two c₁ endpoints. The odd endpoints
have roof above c₁, so these windows contain no further lower-band piece.
5. Extend the first and last monotone branches from ±1 to ±b using
chebyshev_branches. Each has precisely one c₁ crossing, and the roof
between that crossing and its tip lies strictly between c₀ and c₁.
These two intervals are outerTurningArc 0 and 1. At ±1 the roof is
strictly between c₀ and c₁, so ±1 introduces no vertex or extra edge.
Their closures have endpoints at c₀ and c₁; order the witnesses with
the bottom vertex first on both sides.
6. The branch partition exhausts all points of the roof below c₁.
The bottom segment cannot be a B edge, since B is strictly negative
in its interior. Thus every lower B edge is a valley or an exterior
arc. Distinct endpoint height multisets distinguish these two classes:
c₀<c₁ and every closure difference consists of two distinct points.
This proves both exact range identities, including their reverse inclusions.

At s=2 there is one valley window and two top windows. All relevant
crossing levels are strictly inside (0,1/4); no turn is a marked vertex.
No cardinality or sampling-set identity is assumed in this statement. -/
theorem turningArcGeometry (s : ℕ) (hs : 2 ≤ s) :
    let HasEndpointsAt (E : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
      ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p,q} ∧ p.2 = a ∧ q.2 = b
    (range (topTurningArc s hs) =
      {E | IsComponentEdge s .B E ∧ ∀ p ∈ E, level s ⟨2*s-1, by omega⟩ < p.2} ∧
      ∀ i, HasEndpointsAt (topTurningArc s hs i)
        (level s ⟨2*s-1, by omega⟩) (level s ⟨2*s-1, by omega⟩)) ∧
    range (valleyTurningArc s hs) =
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt E (level s ⟨0, by omega⟩) (level s ⟨0, by omega⟩)} ∧
    range (outerTurningArc s hs) =
      {E | IsComponentEdge s .B E ∧
        (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) ∧
        HasEndpointsAt E bottomLevel (level s ⟨0, by omega⟩)} := by
  dsimp only
  obtain ⟨htop,hvalley,houter⟩ := turningArc_isComponentEdge s hs
  have heq (E F : Set (ℝ × ℝ)) (hE : E ∈ openEdges s) (hF : F ∈ openEdges s)
      (p : ℝ × ℝ) (hpE : p ∈ E) (hpF : p ∈ F) : E = F := by
    obtain ⟨a,rfl⟩ := hE
    obtain ⟨b,rfl⟩ := hF
    exact (connectedComponentIn_eq hpE).trans (connectedComponentIn_eq hpF).symm
  have hdis (E : Set (ℝ × ℝ))
      (hv : ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p,q} ∧ p.2 = level s ⟨0, by omega⟩ ∧
        q.2 = level s ⟨0, by omega⟩)
      (ho : ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p,q} ∧ p.2 = bottomLevel ∧
        q.2 = level s ⟨0, by omega⟩) : False := by
    obtain ⟨p,q,_,_,_,hpq,hp,hq⟩ := hv
    obtain ⟨a,b,_,_,_,hab,ha,_⟩ := ho
    have hamem : a ∈ ({p,q} : Set _) := by rw [← hpq, hab]; simp
    have hlev := (heightControl s hs).2.2.2.2.2.2.1 ⟨0, by omega⟩
    rcases hamem with rfl | rfl <;> dsimp [bottomLevel] at ha <;> linarith [hlev.1]
  refine ⟨⟨?_,fun i ↦ topTurningArc_endpoints s hs i (htop i)⟩,?_,?_⟩
  · ext E
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨htop i,fun p hp ↦ hp.2.2⟩
    · rintro ⟨hE,hy⟩
      obtain ⟨p,hp⟩ := hE.2.1
      obtain ⟨i,hi⟩ := topTurningArc_cover s hs p (hE.2.2 hp) (hy p hp)
      exact ⟨i,(heq E _ hE.1 (htop i).1 p hp hi).symm⟩
  · ext E
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hvalley i,fun p hp ↦ hp.2.2,valleyTurningArc_endpoints s hs i (hvalley i)⟩
    · rintro ⟨hE,hy,hend⟩
      obtain ⟨p,hp⟩ := hE.2.1
      rcases lowTurningArc_cover s hs p (hE.2.2 hp) (hy p hp) with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact ⟨i,(heq E _ hE.1 (hvalley i).1 p hp hi).symm⟩
      · have h := heq E _ hE.1 (houter i).1 p hp hi
        subst E
        exact (hdis _ hend (outerTurningArc_endpoints s hs i (houter i))).elim
  · ext E
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨houter i,fun p hp ↦ hp.2.2,outerTurningArc_endpoints s hs i (houter i)⟩
    · rintro ⟨hE,hy,hend⟩
      obtain ⟨p,hp⟩ := hE.2.1
      rcases lowTurningArc_cover s hs p (hE.2.2 hp) (hy p hp) with ⟨i,hi⟩ | ⟨i,hi⟩
      · have h := heq E _ hE.1 (hvalley i).1 p hp hi
        subst E
        exact (hdis _ (valleyTurningArc_endpoints s hs i (hvalley i)) hend).elim
      · exact ⟨i,(heq E _ hE.1 (houter i).1 p hp hi).symm⟩

end Hilbert16.SamplingData
