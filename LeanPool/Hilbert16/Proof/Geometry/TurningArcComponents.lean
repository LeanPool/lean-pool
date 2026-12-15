/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.TurningArcSections
public import LeanPool.Hilbert16.Proof.Geometry.TurningArcConnected
public import LeanPool.Hilbert16.Proof.Geometry.EdgeHeightBands

/-! The remaining local component construction in the extreme B bands.
Source: §2.1, lines 179–193; §2.3, lines 217–222.
DAG node: `G04B_TurningArcComponents`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData

/-- Each explicit turning arc is a whole B component of the vertex-deleted boundary.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
lines 179–193, and §2.3, lines 217–222.

Proof to formalize: take the graph-strip geometry of the exact domain, with
half-width b and roof r. Write c₀=bottomLevel, c₁ for the first switching row,
c₂ₛ for the last, and t_k=cos(k*pi/(2s)). The two defining upper roofs are
sqrt(1-q(x)) and H⁻¹(1-q(x)). On [c₀,1], H is strictly increasing, and
H(c_j)=c_j². In both extreme bands R>0, because all its 2s factors have
the same sign. Thus B=0 there implies A=-epsilon*R<0 and C<0, and the
B graph is the smaller roof. Conversely this part of the roof has B=0.
All B zeros above c₀ have height at most 1, since q≥0 and H(1)>1.
Consequently the inverse on [H(c₀),H(1)] covers every arc point.

For a top window (t_(2i+2),t_(2i)), the level u=1-c₂ₛ² is strictly between
0 and 1/4. There is one q=u crossing on each of its two monotone branches.
Between these crossings q<u, including the intervening odd minimum q=0;
outside them within the window q≥u. Thus the explicit top arc is exactly
the continuous roof graph over the open interval between the crossings.
Its two endpoints have height c₂ₛ. No vertex occurs in the open interval:
every upper vertex has height ≤c₂ₛ and both bottom vertices have height c₀.

For a valley window (t_(2i+3),t_(2i+1)), use u=1-c₁²∈(0,1/4).
The two crossings surround its even maximum q=1/4. Between them q>u,
so the roof lies below c₁; it lies above c₀ since H(c₀)<1/4<3/4≤1-q.
Again the arc is precisely the roof over the interval between crossings.
The endpoints have height c₁, and every upper vertex has height ≥c₁,
so there is no vertex in the open interval.

On the right exterior branch q is strictly increasing from zero at t₁
through 1/4 at 1 to 1-H(c₀) at b. Its unique c₁ crossing therefore bounds
with b an interval on which c₀<r<c₁. This is outerTurningArc 0.
On the left exterior branch use evenness, or the decreasing extended
branch, to obtain outerTurningArc 1 between -b and its c₁ crossing.
The points ±1 are unmarked interior points of these intervals. Each
interval has a bottom tip at one end and a first-row vertex at the other;
no marked abscissa is strictly between its endpoints.

To prove maximality in all cases, enumerate the finite set of vertex
abscissas increasingly, including both tips, using Geometry.upper_iff,
bottom_iff and upper_abscissas_distinct. These are all the vertices since
unused A=C intersections lie outside the boundary. Each interval just
constructed has consecutive marked endpoints in this enumeration.
The marked-component clause of graphStripTopology therefore identifies
its open roof graph with connectedComponentIn (boundary s \ vertices s)
at every point of the graph. The interval is nonempty (the two crossings
are on opposite sides of the turn, or a crossing lies strictly inside a
tip), so its graph belongs to openEdges. The defining equation B=0 then
supplies the remaining clauses of IsComponentEdge. This proves each of
the three universal assertions without any counting or exhaustion input.

At s=2 the construction has two top arcs, one valley arc and two exterior
arcs. Every crossing level remains strictly inside (0,1/4). -/
theorem turningArc_isComponentEdge (s : ℕ) (hs : 2 ≤ s) :
    (∀ i, IsComponentEdge s .B (topTurningArc s hs i)) ∧
    (∀ i, IsComponentEdge s .B (valleyTurningArc s hs i)) ∧
    (∀ i, IsComponentEdge s .B (outerTurningArc s hs i)) := by
  open ChebyshevData Set in
  exact by
    have hconn := turningArc_preconnected_boundary s hs
    have hc := heightControl s hs
    have hlevels := hc.2.2.2.2.2.2.1
    have hm := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hval := (chebyshev_branch_core s hs).2.2.2.1
    have htop (p : ℝ × ℝ) (hB : B s p = 0)
        (hy : level s ⟨2*s-1, by omega⟩ < p.2) : q s p.1 < 1/4 := by
      have hl := hlevels ⟨2*s-1, by omega⟩
      have hH := hm (by change (1/4 : ℝ) ≤ _; linarith [hl.1])
        (by change (1/4 : ℝ) ≤ _; linarith [hl.1]) hy
      simp only [H, R_at_level, mul_zero, add_zero] at hH
      change q s p.1 + H s p.2 - 1 = 0 at hB
      dsimp [H] at hB
      nlinarith [hl.1]
    have hlow (p : ℝ × ℝ) (hB : B s p = 0)
        (hy : bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) : 0 < q s p.1 := by
      have hl := hlevels ⟨0, by omega⟩
      have hH := hm hy.1.le (by change (1/4 : ℝ) ≤ _; linarith [hl.1]) hy.2
      simp only [H, R_at_level, mul_zero, add_zero] at hH
      change q s p.1 + H s p.2 - 1 = 0 at hB
      dsimp [H] at hB
      nlinarith [hl.1, hl.2]
    -- An arc needs only preconnectedness and boundary inclusion. Maximality follows
    -- from the height and horizontal barriers, without enumerating all vertices.
    have component (E : Set (ℝ × ℝ)) (hpconn : IsPreconnected E)
        (hsub : E ⊆ boundary s \ vertices s) (hne : E.Nonempty)
        (hzero : ∀ p ∈ E, B s p = 0)
        (hconf : ∀ D, IsComponentEdge s .B D → ∀ p ∈ E, p ∈ D → D ⊆ E) :
        IsComponentEdge s .B E := by
      obtain ⟨p, hp⟩ := hne
      let D := connectedComponentIn (boundary s \ vertices s) p
      have hpD : p ∈ D := mem_connectedComponentIn (hsub hp)
      have hD : D ∈ openEdges s := ⟨⟨p, hsub hp⟩, rfl⟩
      obtain ⟨F, hF, _⟩ := edge_unique_component s D hD
      have hFB : F = .B := by
        by_contra hn
        exact (ne_of_lt (edge_inactive_negative s F D hF p hpD .B (Ne.symm hn)))
          (hzero p hp)
      subst F
      have heq : D = E := (hconf D hF p hp hpD).antisymm
        (hpconn.subset_connectedComponentIn hp hsub)
      exact heq ▸ hF
    have barrier (D : Set (ℝ × ℝ)) (hD : IsPreconnected D) (a : ℝ)
        (havoid : ∀ z ∈ D, z.1 ≠ a) (p : ℝ × ℝ) (hp : p ∈ D) :
        (a < p.1 → ∀ z ∈ D, a < z.1) ∧
        (p.1 < a → ∀ z ∈ D, z.1 < a) := by
      constructor
      · intro hi z hz
        by_contra! hh
        obtain ⟨w, hw, heq⟩ := hD.intermediate_value hz hp continuous_fst.continuousOn
          ⟨hh, hi.le⟩
        exact havoid w hw heq
      · intro hi z hz
        by_contra! hh
        obtain ⟨w, hw, heq⟩ := hD.intermediate_value hp hz continuous_fst.continuousOn
          ⟨hi.le, hh⟩
        exact havoid w hw heq
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hne : (topTurningArc s hs i).Nonempty := by
        have hn := Set.nonempty_of_ncard_ne_zero
          (show (topTurningArc s hs i ∩ {p | p.2 = e s ⟨s, by omega⟩}).ncard ≠ 0 by
            rw [topTurningArc_section s hs i]; omega)
        exact hn.mono inter_subset_left
      apply component _ (hconn.1 i).1 (hconn.1 i).2 hne (fun _ hp ↦ hp.2.1)
      intro D hD p hp hpD
      have hy := (upperEdge_same_side s .B (by decide) D hD p hpD _).1 hp.2.2
      have havoid (k : ℕ) (hk : k ≤ 2*s) (he : Even k) :
          ∀ z ∈ D, z.1 ≠ turningPartition s k := by
        intro z hz hzx
        have hq := htop z (hD.2.2 hz) (hy z hz)
        have hv := (hval k hk).1 he
        change q s (turningPartition s k) = 1/4 at hv
        rw [hzx, hv] at hq
        exact (lt_irrefl _) hq
      have hd := (openEdge_connected s hD.1).2.2
      have hlo := (barrier D hd _ (havoid (2*i.val+2) (by omega) ⟨i.val+1, by omega⟩)
        p hpD).1 hp.1.1
      have hhi := (barrier D hd _ (havoid (2*i.val) (by omega) ⟨i.val, by omega⟩)
        p hpD).2 hp.1.2
      exact fun z hz ↦ ⟨⟨hlo z hz, hhi z hz⟩, hD.2.2 hz, hy z hz⟩
    · intro i
      have hne : (valleyTurningArc s hs i).Nonempty := by
        have hn := Set.nonempty_of_ncard_ne_zero
          (show (valleyTurningArc s hs i ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard ≠ 0 by
            rw [valleyTurningArc_section s hs i]; omega)
        exact hn.mono inter_subset_left
      apply component _ (hconn.2.1 i).1 (hconn.2.1 i).2 hne (fun _ hp ↦ hp.2.1)
      intro D hD p hp hpD
      have hy (z : ℝ × ℝ) (hz : z ∈ D) :
          bottomLevel < z.2 ∧ z.2 < level s ⟨0, by omega⟩ :=
        ⟨sub_neg.mp (edge_inactive_negative s .B D hD z hz .C (by decide)),
         (upperEdge_same_side s .B (by decide) D hD p hpD _).2 hp.2.2.2 z hz⟩
      have havoid (k : ℕ) (hk : k ≤ 2*s) (ho : Odd k) :
          ∀ z ∈ D, z.1 ≠ turningPartition s k := by
        intro z hz hzx
        have hq := hlow z (hD.2.2 hz) (hy z hz)
        have hv := (hval k hk).2 ho
        change q s (turningPartition s k) = 0 at hv
        rw [hzx, hv] at hq
        exact (lt_irrefl _) hq
      have hd := (openEdge_connected s hD.1).2.2
      have hlo := (barrier D hd _ (havoid (2*i.val+3) (by omega) ⟨i.val+1, by omega⟩)
        p hpD).1 hp.1.1
      have hhi := (barrier D hd _ (havoid (2*i.val+1) (by omega) ⟨i.val, rfl⟩)
        p hpD).2 hp.1.2
      exact fun z hz ↦ ⟨⟨hlo z hz, hhi z hz⟩, hD.2.2 hz, hy z hz⟩
    · intro i
      have hne : (outerTurningArc s hs i).Nonempty := by
        have hn := Set.nonempty_of_ncard_ne_zero
          (show (outerTurningArc s hs i ∩ {p | p.2 = e s ⟨0, by omega⟩}).ncard ≠ 0 by
            rw [outerTurningArc_section s hs i]; omega)
        exact hn.mono inter_subset_left
      apply component _ (hconn.2.2 i).1 (hconn.2.2 i).2 hne (fun _ hp ↦ hp.2.1)
      intro D hD p hp hpD
      have hy (z : ℝ × ℝ) (hz : z ∈ D) :
          bottomLevel < z.2 ∧ z.2 < level s ⟨0, by omega⟩ :=
        ⟨sub_neg.mp (edge_inactive_negative s .B D hD z hz .C (by decide)),
         (upperEdge_same_side s .B (by decide) D hD p hpD _).2 hp.2.2.2 z hz⟩
      have havoid (k : ℕ) (hk : k ≤ 2*s) (ho : Odd k) :
          ∀ z ∈ D, z.1 ≠ turningPartition s k := by
        intro z hz hzx
        have hq := hlow z (hD.2.2 hz) (hy z hz)
        have hv := (hval k hk).2 ho
        change q s (turningPartition s k) = 0 at hv
        rw [hzx, hv] at hq
        exact (lt_irrefl _) hq
      have hd := (openEdge_connected s hD.1).2.2
      intro z hz
      refine ⟨?_, hD.2.2 hz, hy z hz⟩
      by_cases hi : i.val = 0
      · have hp' : turningPartition s 1 < p.1 := by simpa only [hi, ite_true] using hp.1
        simpa only [hi, ite_true] using
          (barrier D hd _ (havoid 1 (by omega) ⟨0, rfl⟩) p hpD).1 hp' z hz
      · have hp' : p.1 < turningPartition s (2*s-1) := by
          simpa only [hi, ite_false] using hp.1
        simpa only [hi, ite_false] using
          (barrier D hd _ (havoid (2*s-1) (by omega) ⟨s-1, by omega⟩) p hpD).2 hp' z hz

end Hilbert16.SamplingData
