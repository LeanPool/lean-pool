/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWHEP

/-!
# Ordinary finite CW pairs

An ordinary finite CW structure with a subcomplex gives a finite relative
structure by retaining precisely the cells outside the subcomplex. This
allows the extension and restoration results to take actual subcomplexes
of ordinary finite CW complexes as input.
-/

@[expose] public section

open Set Topology Metric
open scoped unitInterval

namespace CyclicTowers.CWStage

variable {W : Type*} [TopologicalSpace W]

theorem finite_compact (C : Set W) [CWComplex C] [CWComplex.Finite C] : IsCompact C := by
  let : Finite (Σ n, RelCWComplex.cell C n) := CWComplex.finite_cells_of_finite
  have he : (⋃ n, ⋃ i : RelCWComplex.cell C n, RelCWComplex.closedCell n i) = C :=
    CWComplex.union
  have hc := isCompact_iUnion (f := fun z : Σ n, RelCWComplex.cell C n =>
      RelCWComplex.closedCell z.1 z.2) (fun _ => RelCWComplex.isCompact_closedCell)
  rw [iUnion_sigma] at hc
  exact he ▸ hc

variable [T2Space W]

/-- No relative structure has to be chosen as extra input. -/
theorem relative_pair (C : Set W) [CWComplex C] [fin : CWComplex.Finite C]
    (D : CWComplex.Subcomplex C) :
    ∃ h : RelCWComplex C (D : Set W), @RelCWComplex.Finite W _ C _ h := by
  let cells (n : ℕ) := {i : RelCWComplex.cell C n // i ∉ D.I n}
  let phi (n : ℕ) (i : cells n) := RelCWComplex.map n i.val
  have dim : ∀ᶠ n in Filter.atTop, IsEmpty (cells n) := by
    filter_upwards [fin.eventually_isEmpty_cell] with n hn
    exact ⟨fun i => hn.false i.val⟩
  have num : ∀ n, Finite (cells n) := by
    intro n
    let := fin.finite_cell n
    exact Finite.of_injective (fun i : cells n => i.val) Subtype.val_injective
  have src : ∀ n i, (phi n i).source = ball 0 1 :=
    fun n i => RelCWComplex.source_eq n i.val
  have cont : ∀ n i, ContinuousOn (phi n i) (closedBall 0 1) :=
    fun n i => RelCWComplex.continuousOn n i.val
  have rev : ∀ n i, ContinuousOn (phi n i).symm (phi n i).target :=
    fun n i => RelCWComplex.continuousOn_symm n i.val
  have dis : (univ : Set (Σ n, cells n)).PairwiseDisjoint
      (fun z => phi z.1 z.2 '' ball 0 1) := by
    rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
    apply RelCWComplex.disjoint_openCell_of_ne (i := i.val) (j := j.val)
    intro he
    cases i with
    | mk x hx =>
      cases j with
      | mk y hy =>
        cases he
        exact hne rfl
  have db : ∀ n i, Disjoint (phi n i '' ball 0 1) (D : Set W) :=
    fun _ i => D.disjoint_openCell_subcomplex_of_notMem i.property
  have attaches : ∀ n i, MapsTo (phi n i) (sphere 0 1)
      ((D : Set W) ∪ ⋃ m, ⋃ (_ : m < n), ⋃ j, phi m j '' closedBall 0 1) := by
    intro n i v hv
    obtain ⟨_,hs⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i.val
    have hh := hs (show phi n i v ∈ RelCWComplex.cellFrontier n i.val from ⟨v,hv,rfl⟩)
    simp only [mem_iUnion] at hh
    obtain ⟨m,hm,j,_,hj⟩ := hh
    by_cases h : j ∈ D.I m
    · exact .inl (D.closedCell_subset_of_mem h hj)
    · exact .inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩⟩⟩)
  have covers : (D : Set W) ∪ ⋃ n, ⋃ i, phi n i '' closedBall 0 1 = C := by
    apply Subset.antisymm
    · apply union_subset D.subset_complex
      exact iUnion_subset fun n => iUnion_subset fun i =>
        RelCWComplex.closedCell_subset_complex n i.val
    · intro w hw
      have he : (⋃ n, ⋃ i : RelCWComplex.cell C n, RelCWComplex.closedCell n i) = C :=
        CWComplex.union
      have hw' := he.symm ▸ hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw'
      obtain ⟨i,hi⟩ := mem_iUnion.mp hn
      by_cases h : i ∈ D.I n
      · exact .inl (D.closedCell_subset_of_mem h hi)
      · exact .inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩⟩)
  exact ⟨RelCWComplex.mkFinite C _ cells phi dim num src cont rev dis db attaches D.closed covers,
    RelCWComplex.finite_mkFinite C _ cells phi dim num src cont rev dis db attaches D.closed covers⟩

/-- Homotopy extension for a subcomplex of an ordinary finite Hausdorff
CW complex, with an arbitrary target. -/
theorem subcomplex_extension [CWComplex (univ : Set W)] [CWComplex.Finite (univ : Set W)]
    (D : CWComplex.Subcomplex (univ : Set W)) {Y : Type*} [TopologicalSpace Y]
    (f : C(W, Y)) (h : C(I × D, Y)) (zero : ∀ d, h (0, d) = f d.val) :
    ∃ H : C(I × W,Y), (∀ w, H (0,w) = f w) ∧ ∀ t (d : D), H (t,d.val) = h (t,d) := by
  obtain ⟨rel,fin⟩ := relative_pair univ D
  let : CompactSpace W := ⟨finite_compact univ⟩
  exact @homotopy_extension W Y _ _ _ _ (D : Set W) rel fin f h zero

end CyclicTowers.CWStage

namespace CyclicTowers.Pullback.Restoration

variable {Y Z B W : Type*}
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace W]
  [T2Space W] [T2Space Y] [T2Space Z]
  {q : C(Y, B)} {s : C(Z, B)} {b : B} {r : C(W, Y)} {p : C(W, Z)}
  [CWComplex (univ : Set W)] [CWComplex.Finite (univ : Set W)]

theorem contractible_subcomplex (R : Restoration q s b r p)
    (D : CWComplex.Subcomplex (univ : Set W))
    (exceptional : (D : Set W) = {w | s (p w) = b})
    (ca : ContractibleSpace (Fiber q b)) [ContractibleSpace Z] : ContractibleSpace W := by
  let : CompactSpace W := ⟨CWStage.finite_compact univ⟩
  apply R.contractible _ ca
  have hep : ∀ h : C(I × (↑(D : Set W)), W), (∀ d, h (0,d) = d.val) →
      ∃ H : C(I × W,W), (∀ w, H (0,w) = w) ∧ ∀ t (d : ↑(D : Set W)), H (t,d.val) = h (t,d) :=
    fun h h0 => CWStage.subcomplex_extension D (ContinuousMap.id W) h h0
  rw [exceptional] at hep
  exact hep

end CyclicTowers.Pullback.Restoration
