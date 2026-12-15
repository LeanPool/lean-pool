/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeEndpoints
public import Mathlib.Topology.Order.IntermediateValue

/-! Low-band endpoint classification, source §2.3, line 220.
DAG node `G04B_LowBandEndpoints`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- A B edge below the first switching row has either two first-row endpoints,
or one bottom endpoint and one first-row endpoint.

Proof: the two distinct closure endpoints are vertices. The height bounds extend
to the closure. The source vertex classification and row ordering restrict their
heights to c₀ or c₁. If both were bottom vertices they would be the two tips. The
connected closure would then meet the abscissa of any upper vertex. This point is
not a tip and therefore lies on the open edge. Its height is above c₀, so the
graph-strip boundary forces it to equal that upper vertex, a contradiction. -/
theorem lowBEdge_endpoints (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : IsComponentEdge s .B E)
    (hlo : ∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) :
    let HasEndpointsAt (a b : ℝ) : Prop :=
      ∃ p q : ℝ × ℝ, p ≠ q ∧ p ∈ vertices s ∧ q ∈ vertices s ∧
        closure E \ E = {p, q} ∧ p.2 = a ∧ q.2 = b
    HasEndpointsAt (level s ⟨0, by omega⟩) (level s ⟨0, by omega⟩) ∨
      HasEndpointsAt bottomLevel (level s ⟨0, by omega⟩) := by
  dsimp only
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  obtain ⟨p, q, hpq, hpV, hqV, hend⟩ := openEdge_endpoints_of_geometry s g E hE.1
  have hpcl : p ∈ closure E := (hend.symm ▸ (show p ∈ ({p,q} : Set _) from by simp)).1
  have hqcl : q ∈ closure E := (hend.symm ▸ (show q ∈ ({p,q} : Set _) from by simp)).1
  have hbound : closure E ⊆ {z | z.2 ≤ level s ⟨0, by omega⟩} :=
    closure_minimal (fun z hz ↦ (hlo z hz).2.le) (isClosed_le continuous_snd continuous_const)
  have hheight (z : ℝ × ℝ) (hzV : z ∈ vertices s) (hzcl : z ∈ closure E) :
      z.2 = bottomLevel ∨ z.2 = level s ⟨0, by omega⟩ := by
    rcases hzV.2 with hab | hac | hbc
    · obtain ⟨j, k, rfl⟩ := (g.upper_iff z).mp hab
      right
      apply le_antisymm (hbound hzcl)
      exact (heightControl s hs).2.2.2.2.2.2.2.1.monotone
        (show (⟨0, by omega⟩ : Fin (2*s)) ≤ j from Nat.zero_le _)
    · exact ((g.unused_bottom_outside z hac.1 hac.2).2 hzV.1).elim
    · left
      rcases (g.bottom_iff z).mp hbc with rfl | rfl <;> rfl
  have hnotboth : ¬ (p.2 = bottomLevel ∧ q.2 = bottomLevel) := by
    rintro ⟨hpy, hqy⟩
    have hBcl : closure E ⊆ {z | B s z = 0} :=
      closure_minimal hE.2.2
        (isClosed_eq (continuous_componentValue s .B) continuous_const)
    have hpc := (g.bottom_iff p).mp ⟨hBcl hpcl, by simp [C, hpy]⟩
    have hqc := (g.bottom_iff q).mp ⟨hBcl hqcl, by simp [C, hqy]⟩
    have hends : (-g.halfWidth, bottomLevel) ∈ closure E ∧
        (g.halfWidth, bottomLevel) ∈ closure E := by
      rcases hpc with rfl | rfl <;> rcases hqc with rfl | rfl
      · exact (hpq rfl).elim
      · exact ⟨hpcl, hqcl⟩
      · exact ⟨hqcl, hpcl⟩
      · exact (hpq rfl).elim
    let j : Fin (2*s) := ⟨0, by omega⟩
    let x := g.upperX j j
    have hxloc : x ∈ Ioo (-1 : ℝ) 1 := g.upperX_location j j
    have hw := g.halfWidth_gt_one
    obtain ⟨z, hzcl, hzx⟩ := (openEdge_connected s hE.1).2.2.closure.intermediate_value
      hends.1 hends.2 continuous_fst.continuousOn
      (show x ∈ Icc (-g.halfWidth) g.halfWidth from ⟨by linarith [hxloc.1],
        by linarith [hxloc.2]⟩)
    have hzE : z ∈ E := by
      by_contra hn
      have h : z ∈ ({p,q} : Set _) := hend ▸ (show z ∈ closure E \ E from ⟨hzcl, hn⟩)
      rcases h with rfl | rfl
      · rcases hpc with he | he <;> have hh := congrArg Prod.fst he <;>
          dsimp at hh <;> linarith [hxloc.1, hxloc.2]
      · rcases hqc with he | he <;> have hh := congrArg Prod.fst he <;>
          dsimp at hh <;> linarith [hxloc.1, hxloc.2]
    have hzbd := (openEdge_connected s hE.1).1 hzE
    have hzroof : z.2 = g.roof z.1 := by
      have h := g.boundary_eq ▸ hzbd.1
      exact h.2.resolve_left (ne_of_gt (hlo z hzE).1)
    have hu : (x, level s j) ∈ boundary s := g.upper_on_boundary j j
    have hlev := (heightControl s hs).2.2.2.2.2.2.1 j
    have huroof : level s j = g.roof x := by
      have h := g.boundary_eq ▸ hu
      apply h.2.resolve_left
      dsimp [bottomLevel]
      linarith [hlev.1]
    have hzu : z = (x, level s j) := Prod.ext hzx (by rw [hzroof, hzx, huroof])
    apply hzbd.2
    rw [hzu]
    exact ⟨hu, Or.inl ((g.upper_iff _).mpr ⟨j, j, rfl⟩)⟩
  rcases hheight p hpV hpcl with hp | hp <;> rcases hheight q hqV hqcl with hq | hq
  · exact (hnotboth ⟨hp, hq⟩).elim
  · exact Or.inr ⟨p, q, hpq, hpV, hqV, hend, hp, hq⟩
  · exact Or.inr ⟨q, p, Ne.symm hpq, hqV, hpV, hend.trans (pair_comm _ _), hq, hp⟩
  · exact Or.inl ⟨p, q, hpq, hpV, hqV, hend, hp, hq⟩

end Hilbert16.SamplingData
