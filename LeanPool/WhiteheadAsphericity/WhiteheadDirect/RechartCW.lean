/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RetainedCW

/-!
# Replacing the characteristic maps of the two-cells

The open cells and the images of their frontiers are kept fixed. A
continuous replacement on a closed disk need only have singleton fibres
through its interior points. Compactness of the disk then gives continuity
of the inverse on the open image.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
noncomputable section
namespace WhiteheadDirect

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The boundary and interior conditions allowing replacement of the two-cell charts. -/
structure RechartCW (d : OldCell X 2 → C(Disk 2, X)) : Prop where
  inj : ∀ j (z w : Disk 2), ‖z.val‖ < 1 → d j z = d j w → z = w
  interior : ∀ j, d j '' {z : Disk 2 | ‖z.val‖ < 1} = RelCWComplex.openCell 2 j
  frontier : ∀ j, d j '' {z : Disk 2 | ‖z.val‖ = 1} = RelCWComplex.cellFrontier 2 j

namespace RechartCW

variable {d : OldCell X 2 → C(Disk 2, X)} (h : RechartCW d)

/-- Use the replacement charts for two-cells and retain the original charts in other dimensions. -/
def chart : ∀ n : ℕ, OldCell X n → PartialEquiv (Fin n → ℝ) X
  | 0, i => RelCWComplex.map 0 i
  | 1, i => RelCWComplex.map 1 i
  | 2, i => CellChart.ofDisk (d i) (h.inj i)
  | n+3, i => RelCWComplex.map (n+3) i

theorem chart_other (n : ℕ) (i : OldCell X n) (hn : n ≠ 2) :
    h.chart n i = RelCWComplex.map n i := by
  match n with
  | 0 | 1 | _+3 => rfl
  | 2 => exact (hn rfl).elim

theorem source (n : ℕ) (i : OldCell X n) : (h.chart n i).source = ball 0 1 := by
  by_cases hn : n = 2
  · subst n
    rfl
  · rw [h.chart_other n i hn,RelCWComplex.source_eq]

theorem continuous_chart (n : ℕ) (i : OldCell X n) :
    ContinuousOn (h.chart n i) (closedBall 0 1) := by
  by_cases hn : n = 2
  · subst n
    exact CellChart.continuous (d i)
  · rw [h.chart_other n i hn]
    exact RelCWComplex.continuousOn n i

theorem inverse_continuous [T2Space X] (n : ℕ) (i : OldCell X n) :
    ContinuousOn (h.chart n i).symm (h.chart n i).target := by
  by_cases hn : n = 2
  · subst n
    exact CellChart.ofDisk_inverse (d i) (h.inj i)
  · rw [h.chart_other n i hn]
    exact RelCWComplex.continuousOn_symm n i

private theorem image_two (i : OldCell X 2) {S : Set (Fin 2 → ℝ)}
    (hs : S ⊆ closedBall 0 1) :
    h.chart 2 i '' S = d i '' {z : Disk 2 | z.val ∈ S} := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hs hz⟩,hz,(CellChart.total_apply (d i) z (hs hz)).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.val,hz,CellChart.total_apply (d i) _ z.property⟩

theorem chart_open (n : ℕ) (i : OldCell X n) :
    h.chart n i '' ball 0 1 = RelCWComplex.openCell n i := by
  by_cases hn : n = 2
  · subst n
    rw [h.image_two i ball_subset_closedBall,← h.interior i]
    simp only [mem_ball,dist_zero_right]
  · rw [h.chart_other n i hn]
    rfl

theorem chart_frontier (n : ℕ) (i : OldCell X n) :
    h.chart n i '' sphere 0 1 = RelCWComplex.cellFrontier n i := by
  by_cases hn : n = 2
  · subst n
    rw [h.image_two i sphere_subset_closedBall,← h.frontier i]
    simp only [mem_sphere,dist_zero_right]
  · rw [h.chart_other n i hn]
    rfl

theorem chart_closed (n : ℕ) (i : OldCell X n) :
    h.chart n i '' closedBall 0 1 = RelCWComplex.closedCell n i := by
  have eq : closedBall (0 : Fin n → ℝ) 1 = sphere 0 1 ∪ ball 0 1 := by
    ext z
    rw [mem_closedBall,mem_union,mem_sphere,mem_ball]
    exact le_iff_eq_or_lt
  rw [eq,image_union,h.chart_frontier,h.chart_open,
    RelCWComplex.cellFrontier_union_openCell_eq_closedCell]

theorem separate : (univ : Set (Σ n, OldCell X n)).PairwiseDisjoint
    (fun z => h.chart z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨k,j⟩ _ hn
  change Disjoint (h.chart n i '' ball 0 1) (h.chart k j '' ball 0 1)
  rw [h.chart_open,h.chart_open]
  exact RelCWComplex.disjoint_openCell_of_ne hn

theorem lower (n : ℕ) (i : OldCell X n) : MapsTo (h.chart n i) (sphere 0 1)
    (⋃ k, ⋃ (_ : k < n), ⋃ j, h.chart k j '' closedBall 0 1) := by
  intro z hz
  have hf : h.chart n i z ∈ RelCWComplex.cellFrontier n i :=
    h.chart_frontier n i ▸ mem_image_of_mem _ hz
  obtain ⟨_,hh⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hh hf)
  obtain ⟨lt,hk⟩ := mem_iUnion.mp hk
  obtain ⟨j,hj⟩ := mem_iUnion.mp hk
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr
    ⟨j,(h.chart_closed k j).symm ▸ (mem_iUnion.mp hj).choose_spec⟩⟩⟩

theorem cover : (⋃ n, ⋃ i, h.chart n i '' closedBall 0 1) = univ := by
  simp only [h.chart_closed]
  exact CWComplex.union

variable [T2Space X] [fin : CWComplex.Finite (univ : Set X)]

/-- New finite CW structure with the original cell types in every dimension. -/
@[instance_reducible] def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (OldCell X) h.chart fin.eventually_isEmpty_cell fin.finite_cell
    h.source h.continuous_chart h.inverse_continuous h.separate h.lower h.cover

theorem finiteCW : letI := h.cw; CWComplex.Finite (univ : Set X) := by
  let := h.cw
  exact { eventually_isEmpty_cell := fin.eventually_isEmpty_cell, finite_cell := fin.finite_cell }

theorem dimCW (hd : DimLETwo (univ : Set X)) :
    letI := h.cw
    DimLETwo (univ : Set X) := hd

theorem map_two (i : OldCell X 2) (z : Disk 2) :
    letI := h.cw
    @RelCWComplex.map X _ (univ : Set X) ∅ inferInstance 2 i z.val = d i z :=
  CellChart.total_apply (d i) _ z.property

theorem map_other (n : ℕ) (i : OldCell X n) (hn : n ≠ 2) :
    let old := RelCWComplex.map n i
    letI := h.cw
    @RelCWComplex.map X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_other n i hn

theorem openCell_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.openCell n i
    letI := h.cw
    @RelCWComplex.openCell X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_open n i

theorem cellFrontier_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.cellFrontier n i
    letI := h.cw
    @RelCWComplex.cellFrontier X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_frontier n i

theorem closedCell_eq (n : ℕ) (i : OldCell X n) :
    let old := RelCWComplex.closedCell n i
    letI := h.cw
    @RelCWComplex.closedCell X _ (univ : Set X) ∅ inferInstance n i = old :=
  h.chart_closed n i

end RechartCW
end WhiteheadDirect
