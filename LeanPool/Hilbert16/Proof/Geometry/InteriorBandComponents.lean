/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.InteriorBandLevelControl
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeEndpoints
public import LeanPool.Hilbert16.Topology.ConnectedRegularFiber

/-! Geometry of a band between two consecutive switching heights.
Source: §2.1, lines 179–193, and §2.3, lines 217–222.
DAG node `G04B_InteriorBandComponents`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Consecutive switching rows cut each monotone roof branch into one whole edge.
This statement concerns every intermediate horizontal section, without sampling
sets or cardinality assertions.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
lines 179–193 and §2.3, lines 217–222. DAG `G04B_InteriorBandComponents`.

Proof to formalize: Write c=level(s,j), c'=level(s,j+1). HeightControl gives
0.9<c<c'<0.95, H(c)=c² and H(c')=c'². Both y² and H(y) increase strictly
above c₀. On (c,c'), exactly 2s-j-1 factors of R are negative, so R is
negative for even j and positive for odd j. Thus F is the active roof factor
throughout this band, and its other two factors are strictly negative.
The q level at any y in this band lies in (1-c'²,1-c²)⊂(0,1/4).

The Chebyshev branch theorem partitions (-1,1) into 2s monotone branches
with range (0,1/4). Invert q on each branch at 1-y² (F=A) or 1-H(y) (F=B).
The inverse is continuous, including the two switching levels, since q is a
continuous strictly monotone map on the closed branch. The resulting map
y↦(x(y),y) is a homeomorphism from [c,c'] onto a closed boundary arc;
its open arc contains no vertex, and its two endpoints are distinct upper
vertices. No additional abscissas occur: ChebyshevLevels excludes solutions
outside these branches at these levels.

Each open arc is a whole connected component of Γ minus V. To verify
maximality, use the graph-strip representation of the same boundary and
the complete vertex characterization in ChebyshevGeometry. The two endpoint
abscissas are consecutive marked abscissas: the interval lies in a single
monotone branch, and another marked point there would have a level strictly
between the consecutive c,c'. GraphStripTopology identifies the graph over
this interval as one connected component after deleting all marked points.
Conversely every F edge confined to this band contains a point on exactly
one such arc and is that component. The compact closed arc is its closure
(the open parameter interval is dense in the closed one), so removing the
open arc leaves precisely its endpoints. Its height parameter gives exactly
one point at every y in (c,c'). Every real F-zero at such y lies on one of
these arcs, proving the component-membership assertion as well.

The strict j+1<2s excludes the top and bottom turning pieces. At s=2 the
odd case is exactly the one interior B band; the even cases are both A bands.
-/
theorem interiorBandComponents (s : ℕ) (hs : 2 ≤ s) (j : Fin (2 * s))
    (hj : j.val + 1 < 2 * s) (F : PerturbationFamily.Component)
    (hF : F = if Even j.val then .A else .B) :
    let a := level s j
    let b := level s ⟨j.val + 1, hj⟩
    let 𝓔 := {E | IsComponentEdge s F E ∧ ∀ p ∈ E, a < p.2 ∧ p.2 < b}
    (∀ y ∈ Ioo a b, ∀ x, componentValue s F (x, y) = 0 →
      connectedComponentIn (boundary s \ vertices s) (x, y) ∈ 𝓔) ∧
    ∀ E ∈ 𝓔,
      (∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b) ∧
      ∀ y ∈ Ioo a b, ∃! p : ℝ × ℝ, p ∈ E ∧ p.2 = y := by
  -- Regular Chebyshev levels and Rolle replace explicit inverse-branch construction.
  classical
  dsimp only
  constructor
  · intro y hy x hz
    exact interiorBand_component_mem s hs j hj F hF (x, y) hy hz
  · intro E hE
    have hFC : F ≠ .C := by rw [hF]; split <;> decide
    have hconn := (openEdge_connected s hE.1.1).2.2.closure
    have hband : closure E ⊆
        {z | z.2 ∈ Icc (level s j) (level s ⟨j.val+1, hj⟩)} :=
      closure_minimal (fun z hz ↦ ⟨(hE.2 z hz).1.le, (hE.2 z hz).2.le⟩)
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const))
    have hzero : closure E ⊆ {z | componentValue s F z = 0} :=
      closure_minimal hE.1.2.2
        (isClosed_eq (continuous_componentValue s F) continuous_const)
    have hreg : ∀ z ∈ closure E, deriv (q s) z.1 ≠ 0 := fun z hz ↦
      (interiorBand_zero_regular s hs j ⟨j.val+1, hj⟩ F hFC z
        (hband hz) (hzero hz)).2
    have hqcont : Continuous (q s) := by unfold q f; fun_prop
    have hinj : InjOn Prod.snd (closure E) := by
      cases F with
      | A =>
        apply injOn_snd_of_regular_level (g := fun y ↦ 1-y^2) hconn hqcont ?_ hreg
        intro p hp
        have hz := hzero hp
        change q s p.1 + p.2^2 - 1 = 0 at hz
        linarith
      | B =>
        apply injOn_snd_of_regular_level (g := fun y ↦ 1-H s y) hconn hqcont ?_ hreg
        intro p hp
        have hz := hzero hp
        change q s p.1 + H s p.2 - 1 = 0 at hz
        linarith
      | C => exact (hFC rfl).elim
    obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
    have hvheight (p : ℝ × ℝ) (hpV : p ∈ vertices s) (hpcl : p ∈ closure E) :
        p.2 = level s j ∨ p.2 = level s ⟨j.val+1, hj⟩ := by
      have hb := hband hpcl
      have hjb := (heightControl s hs).2.2.2.2.2.2.1 j
      have hbottom : bottomLevel < p.2 := by
        dsimp [bottomLevel]
        linarith [hb.1, hjb.1]
      have hc : C p ≠ 0 := ne_of_lt (sub_neg.mpr hbottom)
      rcases hpV.2 with hab | hac | hbc
      · obtain ⟨l, k, rfl⟩ := (g.upper_iff p).mp hab
        have hm := (heightControl s hs).2.2.2.2.2.2.2.1
        have hlo : j ≤ l := hm.le_iff_le.mp hb.1
        have hhi : l ≤ (⟨j.val+1, hj⟩ : Fin (2*s)) := hm.le_iff_le.mp hb.2
        have heq : l = j ∨ l = (⟨j.val+1, hj⟩ : Fin (2*s)) := by
          have hloval : j.val ≤ l.val := hlo
          have hhival : l.val ≤ j.val+1 := hhi
          rcases (show l.val = j.val ∨ l.val = j.val+1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        exact heq.imp (congrArg (level s)) (congrArg (level s))
      · exact (hc hac.2).elim
      · exact (hc hbc.2).elim
    obtain ⟨p, r, hpr, hpV, hrV, hend⟩ := openEdge_endpoints_of_geometry s g E hE.1.1
    have hpcl : p ∈ closure E :=
      (hend.symm ▸ (show p ∈ ({p,r} : Set _) from by simp)).1
    have hrcl : r ∈ closure E :=
      (hend.symm ▸ (show r ∈ ({p,r} : Set _) from by simp)).1
    have hne : p.2 ≠ r.2 := fun h ↦ hpr (hinj hpcl hrcl h)
    have hends : ∃ p r : ℝ × ℝ, p ≠ r ∧ p ∈ vertices s ∧ r ∈ vertices s ∧
        closure E \ E = {p, r} ∧ p.2 = level s j ∧ r.2 = level s ⟨j.val+1, hj⟩ := by
      rcases hvheight p hpV hpcl with hp | hp <;>
        rcases hvheight r hrV hrcl with hr | hr
      · exact (hne (hp.trans hr.symm)).elim
      · exact ⟨p, r, hpr, hpV, hrV, hend, hp, hr⟩
      · exact ⟨r, p, hpr.symm, hrV, hpV, hend.trans (pair_comm _ _), hr, hp⟩
      · exact (hne (hp.trans hr.symm)).elim
    refine ⟨hends, ?_⟩
    obtain ⟨u, v, _, _, _, huv, hu, hv⟩ := hends
    have hucl : u ∈ closure E :=
      (huv.symm ▸ (show u ∈ ({u,v} : Set _) from by simp)).1
    have hvcl : v ∈ closure E :=
      (huv.symm ▸ (show v ∈ ({u,v} : Set _) from by simp)).1
    intro y hy
    obtain ⟨w, hw, hwy⟩ := hconn.intermediate_value hucl hvcl continuous_snd.continuousOn
      (show y ∈ Icc u.2 v.2 by rw [hu, hv]; exact Ioo_subset_Icc_self hy)
    have hwE : w ∈ E := by
      by_contra hn
      have he : w ∈ ({u,v} : Set _) := huv ▸ (show w ∈ closure E \ E from ⟨hw, hn⟩)
      rcases he with rfl | rfl
      · exact (ne_of_gt hy.1) (hwy.symm.trans hu)
      · exact (ne_of_lt hy.2) (hwy.symm.trans hv)
    refine ⟨w, ⟨hwE, hwy⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    exact hinj (subset_closure hz) hw (hzy.trans hwy.symm)

end Hilbert16.SamplingData
