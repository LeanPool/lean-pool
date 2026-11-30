/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.RSignBands
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeFactors
public import Mathlib.Topology.Order.IntermediateValue

/-! Whole-edge height confinement, source §2.3, lines 217–222.
DAG node `G04B_EdgeHeightBands`. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- The height of a non-bottom edge never equals a switching row: at such a
point R=0 and A=B, so the active factor would force a removed vertex. -/
theorem upperEdge_avoids_levels (s : ℕ) (F : PerturbationFamily.Component)
    (hF : F ≠ .C) (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s F E)
    (p : ℝ × ℝ) (hp : p ∈ E) (i : Fin (2 * s)) : p.2 ≠ level s i := by
  intro hy
  have hR : (R s).eval p.2 = 0 := hy ▸ R_at_level s i
  have heq : A s p = B s p := by simp [A, B, H, hR]
  have hz := hE.2.2 hp
  have hn := (openEdge_connected s hE.1).1 hp
  apply hn.2
  refine ⟨hn.1, Or.inl ?_⟩
  cases F with
  | A => exact ⟨hz, heq ▸ hz⟩
  | B => exact ⟨heq ▸ hz, hz⟩
  | C => exact (hF rfl).elim

/-- The continuous height on a connected upper edge stays on the same side of
each switching row as any chosen basepoint. Crossing would contradict the IVT
and `upperEdge_avoids_levels`. -/
theorem upperEdge_same_side (s : ℕ) (F : PerturbationFamily.Component)
    (hF : F ≠ .C) (E : Set (ℝ × ℝ)) (hE : IsComponentEdge s F E)
    (p : ℝ × ℝ) (hp : p ∈ E) (i : Fin (2 * s)) :
    (level s i < p.2 → ∀ z ∈ E, level s i < z.2) ∧
    (p.2 < level s i → ∀ z ∈ E, z.2 < level s i) := by
  have hc := (openEdge_connected s hE.1).2.2
  constructor
  · intro hi z hz
    by_contra! hh
    obtain ⟨w, hw, heq⟩ := hc.intermediate_value hz hp continuous_snd.continuousOn
      ⟨hh, hi.le⟩
    exact upperEdge_avoids_levels s F hF E hE w hw i heq
  · intro hi z hz
    by_contra! hh
    obtain ⟨w, hw, heq⟩ := hc.intermediate_value hp hz continuous_snd.continuousOn
      ⟨hi.le, hh⟩
    exact upperEdge_avoids_levels s F hF E hE w hw i heq

/-- Every A edge lies wholly in one negative-sign band. At a basepoint B<0
and A=0 imply R<0; the product classification selects a band, and connectedness
prevents either boundary row from being crossed. -/
theorem aEdge_height_band (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : IsComponentEdge s .A E) : ∃ i : Fin s, ∀ p ∈ E,
      level s ⟨2*i.val, by omega⟩ < p.2 ∧
        p.2 < level s ⟨2*i.val+1, by omega⟩ := by
  obtain ⟨p, hp⟩ := hE.2.1
  have hz : A s p = 0 := hE.2.2 hp
  have hn : B s p < 0 := edge_inactive_negative s .A E hE p hp .B (by decide)
  have heps := (heightControl s hs).2.2.2.1
  have hR : (R s).eval p.2 < 0 := by
    have hm : epsilon s * (R s).eval p.2 < 0 := by dsimp [A, B, H] at *; linarith
    exact (mul_neg_iff.mp hm).resolve_right (fun h ↦ (not_lt_of_gt heps) h.1) |>.2
  obtain ⟨i, hi⟩ := (R_negative_iff_band s hs p.2).mp hR
  exact ⟨i, fun z hz ↦
    ⟨(upperEdge_same_side s .A (by decide) E hE p hp _).1 hi.1 z hz,
      (upperEdge_same_side s .A (by decide) E hE p hp _).2 hi.2 z hz⟩⟩

/-- Every B edge lies wholly in an interior positive band, the top band, or the
bottom band. The same argument uses A<0, B=0 and hence R>0. The strict lower
height bound in the bottom band comes from the inactive factor C<0. -/
theorem bEdge_height_band (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : IsComponentEdge s .B E) :
    (∃ i : Fin (s-1), ∀ p ∈ E,
      level s ⟨2*i.val+1, by omega⟩ < p.2 ∧
        p.2 < level s ⟨2*i.val+2, by omega⟩) ∨
    (∀ p ∈ E, level s ⟨2*s-1, by omega⟩ < p.2) ∨
    (∀ p ∈ E, bottomLevel < p.2 ∧ p.2 < level s ⟨0, by omega⟩) := by
  obtain ⟨p, hp⟩ := hE.2.1
  have hz : B s p = 0 := hE.2.2 hp
  have hn : A s p < 0 := edge_inactive_negative s .B E hE p hp .A (by decide)
  have heps := (heightControl s hs).2.2.2.1
  have hR : 0 < (R s).eval p.2 := by
    have hm : 0 < epsilon s * (R s).eval p.2 := by dsimp [A, B, H] at *; linarith
    exact (mul_pos_iff_of_pos_left heps).mp hm
  rcases R_positive_bands s hs p.2 hR with hlo | htop | ⟨i, hi⟩
  · right; right
    intro z hz
    have hc : C z < 0 := edge_inactive_negative s .B E hE z hz .C (by decide)
    exact ⟨sub_neg.mp hc,
      (upperEdge_same_side s .B (by decide) E hE p hp _).2 hlo z hz⟩
  · exact Or.inr (Or.inl ((upperEdge_same_side s .B (by decide) E hE p hp _).1 htop))
  · left
    exact ⟨i, fun z hz ↦
      ⟨(upperEdge_same_side s .B (by decide) E hE p hp _).1 hi.1 z hz,
        (upperEdge_same_side s .B (by decide) E hE p hp _).2 hi.2 z hz⟩⟩

end Hilbert16.SamplingData
