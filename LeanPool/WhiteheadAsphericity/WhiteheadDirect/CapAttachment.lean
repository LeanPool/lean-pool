/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CapPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.SimplicialInduced
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RelativeAttach

/-!
# Attaching the triangulated caps

The old complex is full, since the old corners of each new tile are
contained in a single old face. To recover the quotient topology test
closedness on each generating tile. A new tile lies in the image of one
compact closed disk, so the argument works also with infinitely many caps.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (boundaryInclusion)
noncomputable section
namespace WhiteheadDirect.CapPlan
universe u

variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)

theorem base_full : ∀ t, {i | P.base.vertex i ∈ P.shape.face t}.Nonempty →
    ∃ l, ∀ i, P.base.vertex i ∈ P.shape.face t → i ∈ D.face l := by
  classical
  rintro (l|⟨⟨j, i⟩, s⟩) _
  · refine ⟨l, fun k hk => ?_⟩
    obtain ⟨m, hm, h⟩ := Finset.mem_map.mp (show P.oldEmb k ∈ (D.face l).map P.oldEmb from hk)
    exact P.oldEmb.injective h ▸ hm
  obtain ⟨l, h, h'⟩ := P.edge j i
  refine ⟨l, fun k hk => ?_⟩
  have sub : k = P.p j i ∨ k = P.p j ((P.grid j).next i) := by
    change P.old k ∈ P.tile j i s at hk
    fin_cases s <;> simp [tile, old, ring, center] at hk <;> tauto
  rcases sub with rfl|rfl
  · exact h
  · exact h'

theorem old_chart (l : L) (y : P.shape.simplex (.inl l)) :
    P.shape.chart (.inl l) y ∈ range P.base.map := by
  classical
  rw [P.base.image P.base_full]
  intro i hi
  have mem : i ∈ (D.face l).map P.oldEmb := by_contra fun hn =>
    ne_of_gt hi (y.property.2.2 i hn)
  obtain ⟨k, _, h⟩ := Finset.mem_map.mp mem
  exact ⟨k, h⟩

private theorem closed_tile {Y Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (f : Y → W) (g : Z → W) (hg : Continuous g)
    (sub : ∀ z, g z ∈ range f) (A : Set W) (closed : IsClosed (f '' (f ⁻¹' A))) :
    IsClosed (g ⁻¹' A) := by
  rw [image_preimage_eq_inter_range] at closed
  convert closed.preimage hg using 1
  exact Set.ext fun z => ⟨fun h => ⟨h, sub z⟩, fun h => h.1⟩

private theorem quotient (d : F → C(Disk 2, P.shape.Space))
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j, i⟩, s))),
      P.shape.chart _ y ∈ range (d j)) :
    IsQuotientMap (Sum.elim (Subtype.val : range P.base.map → P.shape.Space)
      (fun p : Σ _ : F, Disk 2 => d p.1 p.2)) := by
  classical
  let : T2Space P.shape.Space :=
    T2Space.of_injective_continuous (fun _ _ h => Simplices.Space.ext h) P.shape.continuous_val
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_, fun A => ⟨fun hA => hA.preimage (continuous_subtype_val.sumElim
    (continuous_sigma fun j => (d j).continuous)), ?_⟩⟩
  · intro y
    obtain ⟨⟨l|⟨⟨j, i⟩, s⟩, z⟩, rfl⟩ := P.shape.quotient.surjective y
    · exact ⟨.inl ⟨_, P.old_chart l z⟩, rfl⟩
    · obtain ⟨w, hw⟩ := cover j i s z
      exact ⟨.inr ⟨j, w⟩, hw⟩
  intro hA
  rw [isClosed_sum_iff, isClosed_sigma_iff] at hA
  apply P.shape.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro (l|⟨⟨j, i⟩, s⟩)
  · have hc := (P.base.closedEmbedding P.base_full).isClosed_range
    exact closed_tile (Subtype.val : range P.base.map → P.shape.Space)
      (P.shape.chart (.inl l)) (P.shape.continuous_chart _) (fun z => ⟨⟨_, P.old_chart l z⟩, rfl⟩)
      A (hc.isClosedMap_subtype_val _ hA.1)
  · have hc : IsClosed (d j ⁻¹' A) := hA.2 j
    exact closed_tile (d j) (P.shape.chart (.inr (⟨j, i⟩, s))) (P.shape.continuous_chart _)
      (cover j i s) A (hc.isCompact.image (d j).continuous).isClosed

theorem attachment (d : F → C(Disk 2, P.shape.Space)) (r : F → C(Period.S, D.Space))
    (rim : ∀ j z, d j (boundaryInclusion 2 z) = P.base.map (r j z))
    (off : ∀ j (z : Disk 2), ‖z.val‖ < 1 → d j z ∉ range P.base.map)
    (disj : ∀ j k (z w : Disk 2), ‖z.val‖ < 1 → ‖w.val‖ < 1 → d j z = d k w → j = k ∧ z = w)
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j, i⟩, s))),
      P.shape.chart _ y ∈ range (d j)) :
    ∃ (a : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ a.lower),
      (∀ j, a.chart j = d j) ∧ (∀ j z, Cells.attach a j z = e (r j z)) ∧
      ∀ x, (e x).val = P.base.map x := by
  classical
  have hb := P.base.closedEmbedding P.base_full
  let a : Attachment P.shape.Space F 2 :=
    { lower := range P.base.map
      closed_lower := hb.isClosed_range
      chart := d
      boundary := by
        intro j z hz
        let w : Period.S := ⟨z.val, by rw [mem_sphere, dist_zero_right]; exact hz⟩
        exact ⟨r j w, (rim j w).symm⟩
      interior := off
      disjoint := disj
      quotient := P.quotient d cover }
  exact ⟨a, hb.isEmbedding.toHomeomorph, fun _ => rfl, fun j z => Subtype.ext (rim j z),
    fun _ => rfl⟩

end WhiteheadDirect.CapPlan
