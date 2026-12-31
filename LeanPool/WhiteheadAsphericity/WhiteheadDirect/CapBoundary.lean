/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapFill
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapAttachment

/-!
# The boundary and the support of a triangulated disk
-/
@[expose] public section

open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect
universe u

variable {K L F : Type u} {D : Simplices K L}

open CyclicTowers.DiskHEP (boundaryInclusion)
namespace CapPlan.Fill
open Tile
variable {P : CapPlan D F} (d : P.Fill)

theorem cover (j : F) (i : Fin (P.n j)) (k : Fin 3)
    (y : P.shape.simplex (.inr (⟨j, i⟩, k))) : P.shape.chart _ y ∈ range (d.disk j) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨r, s, h⟩ := P.core_onto j i y
    exact ⟨_, (d.inner j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r, s, h⟩ := P.band_first_onto j i y
    exact ⟨_, (d.outer j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r, s, h⟩ := P.band_second_onto j i y
    exact ⟨_, (d.outer j i r s).trans (Simplices.Space.ext h)⟩

theorem positive (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∈ P.shape.star (P.center j) ∨ ∃ l, d.disk j z ∈ P.shape.star (P.ring j l) := by
  obtain ⟨i, r, s, rfl⟩ := (P.grid j).hits z
  rw [RimGrid.norm] at hz
  have enough (x : P.shape.Space)
      (h : 0 < x.val (P.ring j i) + x.val (P.ring j ((P.grid j).next i))) :
      ∃ l, x ∈ P.shape.star (P.ring j l) := by
    rcases lt_or_ge 0 (x.val (P.ring j i)) with l|l
    · exact ⟨i, l⟩
    exact ⟨(P.grid j).next i, show 0 < x.val _ by linarith⟩
  rcases halves r with ⟨u, rfl⟩|⟨u, rfl⟩
  · rw [d.inner]
    rcases u.property.1.eq_or_lt with h|h
    · left
      change 0 < (P.core j i u s).val (P.center j)
      rw [P.core_center, ite_eq_left rfl, ← h, sub_zero]
      exact zero_lt_one
    exact .inr (enough _ ((P.core_sum j i u s).symm ▸ h))
  · rw [d.outer]
    refine .inr (enough _ ?_)
    rw [P.band_sum]
    dsimp [out] at hz
    linarith

theorem away (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∉ range P.base.map := by
  rw [P.base.image P.base_full]
  intro h
  rcases d.positive j z hz with hc|⟨i, hi⟩
  · obtain ⟨k, hk⟩ := h _ hc
    cases hk
  · obtain ⟨k, hk⟩ := h _ hi
    cases hk

variable (s : F → C(Period.S, D.Space))
    (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ))
include formula

theorem rim (j : F) (z : Period.S) :
    d.disk j (boundaryInclusion 2 z) = P.base.map (s j z) := by
  classical
  obtain ⟨i, t, rfl⟩ := (P.grid j).onto z
  have he : boundaryInclusion 2 ((P.grid j).arc i t) = (P.grid j).point i (out 1) t := by
    rw [out_one]
    exact Subtype.ext ((P.grid j).point_one i t).symm
  rw [he, d.outer]
  apply Simplices.Space.ext
  rw [P.band_one, P.base.map_val, formula]
  funext k
  rcases k with k|k
  · rw [show (Sum.inl k : P.Vertex) = P.base.vertex k from rfl, P.base.on_vertex]
    simp [base, old, wt]
  · rw [P.base.outside _ _ (by simp [base, old])]
    simp [old, wt]

theorem support (j : F) (z : Disk 2) (k : P.Vertex) (h : d.disk j z ∈ P.shape.star k) :
    (∃ i, k = P.old i ∧ ∃ t, s j t ∈ D.star i) ∨ k = P.center j ∨ ∃ l, k = P.ring j l := by
  obtain ⟨i, r, t, rfl⟩ := (P.grid j).hits z
  have tag (l : Fin (P.n j)) : ∃ w, s j w ∈ D.star (P.p j l) := by
    refine ⟨(P.grid j).arc l 0, ?_⟩
    change 0 < (s j _).val _
    rw [formula]
    simp [wt]
  by_contra hn
  have H (l : Fin (P.n j)) : k ≠ P.old (P.p j l) := fun he => hn (.inl ⟨_, he, tag l⟩)
  have hc : k ≠ P.center j := fun he => hn (.inr (.inl he))
  have hr (l : Fin (P.n j)) : k ≠ P.ring j l := fun he => hn (.inr (.inr ⟨l, he⟩))
  change 0 < (d.disk j _).val k at h
  apply ne_of_gt h
  rcases halves r with ⟨u, rfl⟩|⟨u, rfl⟩
  · rw [d.inner]
    simp [core, wt, hr, hc]
  · rw [d.outer]
    simp [band, bandVal, wt, hr, H]

end CapPlan.Fill
end WhiteheadDirect
