/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Cone

/-!
# Rudin's κ-Dowker space is collectionwise normal

Let `H` be a discrete family of subsets of Rudin's κ-Dowker space. We build, by transfinite
recursion along `κ⁺`, a sequence of open partitions of a neighbourhood of `⋃ i, H i`. At each
stage, each cell `U` is refined into disjoint open pieces, and every piece that still meets two
members of `H` has a strictly smaller coordinatewise supremum than `U` in some coordinate. If
some coordinate supremum `a` of `U` has cofinality at most `κ`, the pieces are strips cut out by
a cofinal family of size at most `κ` below `a`; otherwise the cone lemma supplies a bound `f`
below the suprema and the pieces are the cells of equal coordinate pattern relative to `f`.
At limit stages one intersects the earlier partitions, which stays open since intersections of
at most `κ` open sets are open. Since ordinals are well-founded and there are only `κ`
coordinates, every point eventually lies in a cell meeting a single member of `H`; the unions of
such cells are the required disjoint open expansions.

## Main results

* `TopologyByExample.KappaDowker.Space.collectionwise_normal`: every discrete family has
  pairwise disjoint open expansions.
* the space is normal (and hence, being Hausdorff, `T4`).

This file is adapted from the library's proof that Rudin's Dowker space is collectionwise
normal, in `TopologyByExample.Spaces.RudinPart02` (`upper`, `coordinatePattern`, `GoodCell`,
`CellRefinement`, `OpenPartition`, `commonPartition`, `refinePartition`, `partitionSequence`,
`goodNeighbourhood` and `collectionwise_normal` there), generalised from countable to `κ`-sized
intersections and from a recursion through `ω₁` to one through `κ⁺`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace
open Cardinal hiding univ

namespace TopologyByExample.KappaDowker

variable {κ : Cardinal.{0}} {P : Params κ}

namespace Space

/-! ## Coordinate suprema -/

/-- The set of `i`th coordinates of the points of a set is bounded above. -/
theorem bddAbove_coord_image (U : Set (Space P)) (i : Idx κ) :
    BddAbove ((fun x : Space P ↦ x.coord i) '' U) :=
  ⟨P.top i, by rintro _ ⟨x, -, rfl⟩; exact x.le_top i⟩

/-- The coordinatewise supremum of a set of points. -/
def upper (U : Set (Space P)) (i : Idx κ) : Ordinal.{0} :=
  sSup ((fun x : Space P ↦ x.coord i) '' U)

/-- Any coordinate bound for every point bounds the coordinate supremum. -/
theorem upper_le_of_forall {U : Set (Space P)} {i : Idx κ} {a : Ordinal.{0}}
    (h : ∀ x ∈ U, x.coord i ≤ a) : upper U i ≤ a :=
  csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- The coordinate supremum stays below the top value. -/
theorem upper_le_top (U : Set (Space P)) (i : Idx κ) : upper U i ≤ P.top i :=
  upper_le_of_forall fun x _ ↦ x.le_top i

/-- Every point of a set lies below its coordinatewise supremum. -/
theorem coord_le_upper {U : Set (Space P)} {x : Space P} (hx : x ∈ U) (i : Idx κ) :
    x.coord i ≤ upper U i :=
  le_csSup (bddAbove_coord_image U i) ⟨x, hx, rfl⟩

/-- Coordinatewise suprema respect inclusion. -/
theorem upper_mono {U V : Set (Space P)} (hUV : U ⊆ V) (i : Idx κ) : upper U i ≤ upper V i :=
  upper_le_of_forall fun _ hx ↦ coord_le_upper (hUV hx) i

/-! ## Coordinate patterns -/

/-- The points with the same pattern of weak coordinate cuts at `f` as `x`. -/
def coordPattern (f : Idx κ → Ordinal.{0}) (x : Space P) : Set (Space P) :=
  {y | ∀ i, y.coord i ≤ f i ↔ x.coord i ≤ f i}

/-- Coordinate pattern cells are open. -/
theorem isOpen_coordPattern (f : Idx κ → Ordinal.{0}) (x : Space P) :
    IsOpen (coordPattern f x) := by
  classical
  have he : coordPattern f x = ⋂ i,
      if x.coord i ≤ f i then {y : Space P | y.coord i ≤ f i}
        else {y : Space P | y.coord i ≤ f i}ᶜ := by
    ext y
    simp only [coordPattern, mem_ofPred_eq, mem_iInter]
    apply forall_congr'
    intro i
    by_cases hi : x.coord i ≤ f i <;> simp [hi]
  rw [he]
  refine isOpen_iInter_of_mk_le (Cardinal.mk_ord_toType κ).le fun i ↦ ?_
  split_ifs
  · exact (isClopen_coord_le _ _).isOpen
  · exact (isClopen_coord_le _ _).isClosed.isOpen_compl

/-- Each point belongs to its own pattern cell. -/
theorem mem_coordPattern (f : Idx κ → Ordinal.{0}) (x : Space P) : x ∈ coordPattern f x :=
  fun _ ↦ Iff.rfl

/-- Coordinate pattern cells are equal or disjoint. -/
theorem coordPattern_eq_or_disjoint (f : Idx κ → Ordinal.{0}) (x y : Space P) :
    coordPattern f x = coordPattern f y ∨ Disjoint (coordPattern f x) (coordPattern f y) := by
  by_cases h : (coordPattern f x ∩ coordPattern f y).Nonempty
  · obtain ⟨z, hz, hz'⟩ := h
    left
    ext w
    constructor
    · intro hw i
      exact (hw i).trans ((hz i).symm.trans (hz' i))
    · intro hw i
      exact (hw i).trans ((hz' i).symm.trans (hz i))
  · right
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)

/-! ## Local disjoint refinements -/

section Refinement

variable {ι : Type*} (H : ι → Set (Space P))

/-- A set meets at most one member of the indexed family. -/
def GoodCell (U : Set (Space P)) : Prop :=
  ∀ i j, (U ∩ H i).Nonempty → (U ∩ H j).Nonempty → i = j

/-- A disjoint open refinement of an open cell, selected by its points in the union of the
family, such that each piece meeting two members has a smaller coordinate supremum. -/
structure CellRefinement (U : Set (Space P)) where
  /-- The open piece selected by a point that needs covering. -/
  cell : ↥(U ∩ ⋃ i, H i) → Set (Space P)
  /-- Each selected piece is open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- Each piece contains its selecting point. -/
  mem : ∀ x, x.val ∈ cell x
  /-- Each piece lies in the original cell. -/
  subset : ∀ x, cell x ⊆ U
  /-- Selected pieces are equal or disjoint. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)
  /-- A piece that meets two members has a strictly smaller coordinate supremum. -/
  progress : ∀ x, ¬GoodCell H (cell x) → ∃ i, upper (cell x) i < upper U i

/-- If every coordinate supremum of an open set has cofinality above `κ`, the coordinate
patterns relative to the cone of the discrete family give the required refinement. -/
theorem nonempty_cellRefinement_of_lt_cof {U : Set (Space P)} (hU : IsOpen U)
    (hH : IsDiscreteFamily H) (ht : ∀ i, κ < (upper U i).cof) :
    Nonempty (CellRefinement H U) := by
  classical
  obtain ⟨f, hft, hcone⟩ :=
    exists_discrete_family_cone H hH (upper U) ht (upper_le_top U)
  let V : ↥(U ∩ ⋃ i, H i) → Set (Space P) := fun x ↦ U ∩ coordPattern f x.val
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (isOpen_coordPattern f x.val)
    mem := fun x ↦ ⟨x.property.1, mem_coordPattern f x.val⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    rcases coordPattern_eq_or_disjoint f x.val y.val with he | hd
    · exact Or.inl (congrArg (U ∩ ·) he)
    · exact Or.inr (hd.mono inter_subset_right inter_subset_right)
  · intro x hbad
    have hsome : ∃ k, x.val.coord k ≤ f k := by
      by_contra! hnone
      apply hbad
      intro i j hi hj
      obtain ⟨y, hy, hyi⟩ := hi
      obtain ⟨z, hz, hzj⟩ := hj
      refine hcone i j y hyi z hzj (coord_le_upper hy.1) (coord_le_upper hz.1) ?_ ?_
      · intro k
        exact lt_of_not_ge (fun h ↦ (hnone k).not_ge ((hy.2 k).1 h))
      · intro k
        exact lt_of_not_ge (fun h ↦ (hnone k).not_ge ((hz.2 k).1 h))
    obtain ⟨k, hk⟩ := hsome
    exact ⟨k, (upper_le_of_forall (fun y hy ↦ (hy.2 k).2 hk)).trans_lt (hft k)⟩

/-- If some coordinate supremum of an open set has cofinality at most `κ`, the strips cut out
by a cofinal family of at most `κ` values below it give the required refinement. -/
theorem nonempty_cellRefinement_of_cof_le {U : Set (Space P)} (hU : IsOpen U) (k : Idx κ)
    (hcof : (upper U k).cof ≤ κ) : Nonempty (CellRefinement H U) := by
  classical
  set a := upper U k
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq a.ToType
  rw [Ordinal.cof_toType] at hSc
  have hSκ : #S ≤ κ := hSc.le.trans hcof
  let b : S → Ordinal.{0} := fun η ↦ (η.val.toOrd : Ordinal)
  have hb (η : S) : b η < a := η.val.toOrd.property
  have hlt (x : U) : x.val.coord k < a := by
    refine lt_of_le_of_ne (coord_le_upper x.property k) fun hxeq ↦ ?_
    have hc := x.val.lt_cof k
    rw [hxeq] at hc
    exact hc.not_ge hcof
  have hcover (x : U) : {η : S | x.val.coord k ≤ b η}.Nonempty := by
    obtain ⟨y, hy, hxy⟩ := hS (Ordinal.ToType.mk ⟨x.val.coord k, hlt x⟩)
    refine ⟨⟨y, hy⟩, ?_⟩
    have hle : (⟨x.val.coord k, hlt x⟩ : Iio a) ≤ y.toOrd := by
      simpa only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using
        (Ordinal.ToType.mk (o := a)).symm.monotone hxy
    exact hle
  let index (x : U) : S := wellFounded_lt.min _ (hcover x)
  let strip (η : S) : Set (Space P) :=
    {x | x.coord k ≤ b η} ∩ ⋂ η' : Iio η, {x | x.coord k ≤ b η'.val}ᶜ
  have hstripOpen (η : S) : IsOpen (strip η) :=
    (isClopen_coord_le k (b η)).isOpen.inter (isOpen_iInter_of_mk_le
      ((Cardinal.mk_set_le _).trans hSκ)
      (fun η' ↦ (isClopen_coord_le k (b η'.val)).isClosed.isOpen_compl))
  have hxstrip (x : U) : x.val ∈ strip (index x) := by
    refine ⟨wellFounded_lt.min_mem _ (hcover x), mem_iInter.2 fun η' h ↦ ?_⟩
    exact wellFounded_lt.not_lt_min {η : S | x.val.coord k ≤ b η} (x := η'.val) h η'.property
  have hdisj {η η' : S} (hne : η ≠ η') : Disjoint (strip η) (strip η') := by
    rw [disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hne with h | h
    · exact (mem_iInter.1 hy.2 ⟨η, h⟩) hx.1
    · exact (mem_iInter.1 hx.2 ⟨η', h⟩) hy.1
  let V : ↥(U ∩ ⋃ i, H i) → Set (Space P) := fun x ↦ U ∩ strip (index ⟨x.val, x.property.1⟩)
  refine ⟨{
    cell := V
    isOpen := fun x ↦ hU.inter (hstripOpen _)
    mem := fun x ↦ ⟨x.property.1, hxstrip ⟨x.val, x.property.1⟩⟩
    subset := fun _ ↦ inter_subset_left
    eq_or_disjoint := ?_
    progress := ?_ }⟩
  · intro x y
    by_cases he : index ⟨x.val, x.property.1⟩ = index ⟨y.val, y.property.1⟩
    · exact Or.inl (congrArg (fun η ↦ U ∩ strip η) he)
    · exact Or.inr ((hdisj he).mono inter_subset_right inter_subset_right)
  · intro x _
    have hbound : upper (V x) k ≤ b (index ⟨x.val, x.property.1⟩) :=
      upper_le_of_forall (fun _ hy ↦ hy.2.1)
    exact ⟨k, hbound.trans_lt (hb _)⟩

/-- Every open cell admits a local disjoint open refinement. -/
theorem nonempty_cellRefinement (hH : IsDiscreteFamily H) {U : Set (Space P)} (hU : IsOpen U) :
    Nonempty (CellRefinement H U) := by
  by_cases hcof : ∃ k, (upper U k).cof ≤ κ
  · obtain ⟨k, hk⟩ := hcof
    exact nonempty_cellRefinement_of_cof_le H hU k hk
  · push Not at hcof
    exact nonempty_cellRefinement_of_lt_cof H hU hH hcof

end Refinement

/-! ## Open partitions and their common refinements -/

/-- Open cells partitioning a neighbourhood of a set `K`, selected by the points of `K`. -/
structure OpenPartition (K : Set (Space P)) where
  /-- The cell selected by a covered point. -/
  cell : K → Set (Space P)
  /-- Every selected cell is open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- Every covered point belongs to its selected cell. -/
  mem : ∀ x, x.val ∈ cell x
  /-- Selected cells are equal or disjoint. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)

/-- At most `κ` open partitions have an open common refinement. -/
def commonPartition {K : Set (Space P)} {ι : Type} (hι : #ι ≤ κ)
    (p : ι → OpenPartition K) : OpenPartition K where
  cell x := ⋂ i, (p i).cell x
  isOpen x := isOpen_iInter_of_mk_le hι (fun i ↦ (p i).isOpen x)
  mem x := mem_iInter.2 (fun i ↦ (p i).mem x)
  eq_or_disjoint x y := by
    classical
    by_cases h : ∀ i, (p i).cell x = (p i).cell y
    · exact Or.inl (iInter_congr h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rcases (p i).eq_or_disjoint x y with he | hd
      · exact False.elim (hi he)
      · exact Or.inr (hd.mono (iInter_subset _ i) (iInter_subset _ i))

/-- The common refinement lies in each original selected cell. -/
theorem commonPartition_subset {K : Set (Space P)} {ι : Type} (hι : #ι ≤ κ)
    (p : ι → OpenPartition K) (x : K) (i : ι) :
    (commonPartition hι p).cell x ⊆ (p i).cell x := iInter_subset _ i

section Sequence

variable {ι : Type*} (H : ι → Set (Space P)) (hH : IsDiscreteFamily H)

/-- A fixed choice of local refinement for each open set. -/
def chosenCellRefinement (U : Set (Space P)) (hU : IsOpen U) : CellRefinement H U :=
  Classical.choice (nonempty_cellRefinement H hH hU)

/-- The local refinement of the cell selected by a point. -/
def refinedCell (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i)) : Set (Space P) :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).cell ⟨x.val, p.mem x, x.property⟩

/-- Refining each cell by its local refinement gives an open partition. -/
def refinePartition (p : OpenPartition (⋃ i, H i)) : OpenPartition (⋃ i, H i) where
  cell := refinedCell H hH p
  isOpen x := (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).isOpen _
  mem x := (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).mem _
  eq_or_disjoint x y := by
    rcases p.eq_or_disjoint x y with he | hd
    · have same {U V : Set (Space P)} (hU : IsOpen U) (hV : IsOpen V) (hUV : U = V)
          (u : ↥(U ∩ ⋃ i, H i)) (v : ↥(V ∩ ⋃ i, H i)) :
          (chosenCellRefinement H hH U hU).cell u =
              (chosenCellRefinement H hH V hV).cell v ∨
            Disjoint ((chosenCellRefinement H hH U hU).cell u)
              ((chosenCellRefinement H hH V hV).cell v) := by
        subst V
        exact (chosenCellRefinement H hH U hU).eq_or_disjoint u v
      exact same (p.isOpen x) (p.isOpen y) he
        ⟨x.val, p.mem x, x.property⟩ ⟨y.val, p.mem y, y.property⟩
    · exact Or.inr (hd.mono
        ((chosenCellRefinement H hH (p.cell x) (p.isOpen x)).subset _)
        ((chosenCellRefinement H hH (p.cell y) (p.isOpen y)).subset _))

/-- A refined cell stays inside its original cell. -/
theorem refinePartition_subset (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i)) :
    (refinePartition H hH p).cell x ⊆ p.cell x :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).subset _

/-- A refined cell meeting two members has a strictly smaller coordinate supremum. -/
theorem refinePartition_progress (p : OpenPartition (⋃ i, H i)) (x : ↥(⋃ i, H i))
    (hbad : ¬GoodCell H ((refinePartition H hH p).cell x)) :
    ∃ k, upper ((refinePartition H hH p).cell x) k < upper (p.cell x) k :=
  (chosenCellRefinement H hH (p.cell x) (p.isOpen x)).progress _ hbad

/-- The open partitions indexed by the stages below `κ⁺`: each refines the common refinement of
all earlier ones. -/
def partitionSequence : Stage κ → OpenPartition (⋃ i, H i) :=
  wellFounded_lt.fix fun a prev ↦ refinePartition H hH
    (commonPartition (mk_Iio_stage_le a) (fun b : Iio a ↦ prev b.val b.property))

/-- The defining recursion equation of the partitions. -/
theorem partitionSequence_eq (a : Stage κ) :
    partitionSequence H hH a = refinePartition H hH
      (commonPartition (mk_Iio_stage_le a) (fun b : Iio a ↦ partitionSequence H hH b.val)) := by
  rw [partitionSequence, WellFounded.fix_eq]

/-- A later cell lies inside every earlier cell selected by the same point. -/
theorem partitionSequence_subset {a b : Stage κ} (hba : b < a) (x : ↥(⋃ i, H i)) :
    (partitionSequence H hH a).cell x ⊆ (partitionSequence H hH b).cell x := by
  rw [partitionSequence_eq H hH a]
  exact (refinePartition_subset H hH _ x).trans
    (commonPartition_subset (mk_Iio_stage_le a)
      (fun c : Iio a ↦ partitionSequence H hH c.val) x ⟨b, hba⟩)

/-- If a later cell meets two members, some coordinate supremum is strictly smaller than that of
every earlier cell selected by the same point. -/
theorem partitionSequence_progress {a b : Stage κ} (hba : b < a) (x : ↥(⋃ i, H i))
    (hbad : ¬GoodCell H ((partitionSequence H hH a).cell x)) :
    ∃ k, upper ((partitionSequence H hH a).cell x) k <
      upper ((partitionSequence H hH b).cell x) k := by
  rw [partitionSequence_eq H hH a] at hbad ⊢
  obtain ⟨k, hk⟩ := refinePartition_progress H hH _ x hbad
  exact ⟨k, hk.trans_le (upper_mono
    (commonPartition_subset (mk_Iio_stage_le a)
      (fun c : Iio a ↦ partitionSequence H hH c.val) x ⟨b, hba⟩) k)⟩

/-- Every point eventually lies in a cell meeting at most one member of the family. -/
theorem exists_good_partition_cell (x : ↥(⋃ i, H i)) :
    ∃ a : Stage κ, GoodCell H ((partitionSequence H hH a).cell x) := by
  classical
  let rank : Stage κ → Idx κ → Ordinal.{0} := fun a k ↦
    upper ((partitionSequence H hH a).cell x) k
  have minima (k : Idx κ) : ∃ a : Stage κ, ∀ b, rank a k ≤ rank b k := by
    obtain ⟨v, ⟨a, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      (range (fun a ↦ rank a k)) (range_nonempty _)
    exact ⟨a, fun b ↦ le_of_not_gt (hmin _ (mem_range_self b))⟩
  choose a ha using minima
  obtain ⟨b, hb⟩ := exists_stage_above P.aleph0_le (Cardinal.mk_ord_toType κ).le a
  have := noMaxOrder_stage P.aleph0_le
  obtain ⟨c, hbc⟩ := exists_gt b
  refine ⟨c, ?_⟩
  by_contra hbad
  obtain ⟨k, hk⟩ := partitionSequence_progress H hH hbc x hbad
  have hba : rank b k ≤ rank (a k) k :=
    upper_mono (partitionSequence_subset H hH (hb k) x) k
  exact hk.not_ge (hba.trans (ha k c))

/-- A cell at a later stage lies inside an earlier selected cell or is disjoint from it. -/
theorem partitionSequence_subset_or_disjoint {a b : Stage κ} (hab : a ≤ b)
    (x y : ↥(⋃ i, H i)) :
    (partitionSequence H hH b).cell y ⊆ (partitionSequence H hH a).cell x ∨
      Disjoint ((partitionSequence H hH a).cell x) ((partitionSequence H hH b).cell y) := by
  have hsub : (partitionSequence H hH b).cell y ⊆ (partitionSequence H hH a).cell y := by
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact partitionSequence_subset H hH hlt y
    · exact subset_rfl
  rcases (partitionSequence H hH a).eq_or_disjoint x y with he | hd
  · exact Or.inl (he.symm ▸ hsub)
  · exact Or.inr (hd.mono_right hsub)

/-! ## Collectionwise normality -/

/-- The union of the cells meeting at most one member of the family and meeting `H i`. -/
def goodNeighbourhood (i : ι) : Set (Space P) :=
  ⋃ a : Stage κ, ⋃ x : ↥(⋃ j, H j),
    ⋃ (_ : GoodCell H ((partitionSequence H hH a).cell x)),
    ⋃ (_ : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty),
      (partitionSequence H hH a).cell x

/-- The expansion of a family member is open. -/
theorem isOpen_goodNeighbourhood (i : ι) : IsOpen (goodNeighbourhood H hH i) :=
  isOpen_iUnion fun a ↦ isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
    isOpen_iUnion fun _ ↦ (partitionSequence H hH a).isOpen x

/-- Every member is contained in its expansion. -/
theorem subset_goodNeighbourhood (i : ι) : H i ⊆ goodNeighbourhood H hH i := by
  intro x hx
  let y : ↥(⋃ j, H j) := ⟨x, mem_iUnion.2 ⟨i, hx⟩⟩
  obtain ⟨a, ha⟩ := exists_good_partition_cell H hH y
  have hy := (partitionSequence H hH a).mem y
  exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨y, mem_iUnion.2 ⟨ha,
    mem_iUnion.2 ⟨⟨x, hy, hx⟩, hy⟩⟩⟩⟩

/-- Intersecting good cells cannot be assigned to different members. -/
theorem good_cells_same_member {a b : Stage κ} (x y : ↥(⋃ j, H j))
    (hxgood : GoodCell H ((partitionSequence H hH a).cell x))
    (hygood : GoodCell H ((partitionSequence H hH b).cell y)) {i j : ι}
    (hxi : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty)
    (hyj : (((partitionSequence H hH b).cell y) ∩ H j).Nonempty)
    (hint : (((partitionSequence H hH a).cell x) ∩
      ((partitionSequence H hH b).cell y)).Nonempty) : i = j := by
  have ordered {a b : Stage κ} (hab : a ≤ b) (x y : ↥(⋃ j, H j))
      (hg : GoodCell H ((partitionSequence H hH a).cell x)) {i j : ι}
      (hi : (((partitionSequence H hH a).cell x) ∩ H i).Nonempty)
      (hj : (((partitionSequence H hH b).cell y) ∩ H j).Nonempty)
      (he : (((partitionSequence H hH a).cell x) ∩
        ((partitionSequence H hH b).cell y)).Nonempty) : i = j := by
    rcases partitionSequence_subset_or_disjoint H hH hab x y with hsub | hd
    · exact hg i j hi (hj.mono (inter_subset_inter_left _ hsub))
    · obtain ⟨z, hza, hzb⟩ := he
      exact False.elim (disjoint_left.1 hd hza hzb)
  rcases le_total a b with hab | hba
  · exact ordered hab x y hxgood hxi hyj hint
  · exact (ordered hba y x hygood hyj hxi (by simpa only [inter_comm] using hint)).symm

/-- The expansions of distinct family members are disjoint. -/
theorem pairwiseDisjoint_goodNeighbourhood :
    Pairwise (fun i j ↦ Disjoint (goodNeighbourhood H hH i) (goodNeighbourhood H hH j)) := by
  intro i j hij
  rw [disjoint_left]
  intro z hzi hzj
  obtain ⟨a, hz⟩ := mem_iUnion.1 hzi
  obtain ⟨x, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hxgood, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hxi, hzx⟩ := mem_iUnion.1 hz
  obtain ⟨b, hz⟩ := mem_iUnion.1 hzj
  obtain ⟨y, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hygood, hz⟩ := mem_iUnion.1 hz
  obtain ⟨hyj, hzy⟩ := mem_iUnion.1 hz
  exact hij (good_cells_same_member H hH x y hxgood hygood hxi hyj ⟨z, hzx, hzy⟩)

end Sequence

/-- **Collectionwise normality.** Every discrete family of subsets of Rudin's κ-Dowker space
has pairwise disjoint open expansions. -/
theorem collectionwise_normal {ι : Type*} (H : ι → Set (Space P)) (hH : IsDiscreteFamily H) :
    ∃ U : ι → Set (Space P), (∀ i, IsOpen (U i)) ∧ (∀ i, H i ⊆ U i) ∧
      Pairwise (fun i j ↦ Disjoint (U i) (U j)) :=
  ⟨goodNeighbourhood H hH, isOpen_goodNeighbourhood H hH,
    subset_goodNeighbourhood H hH, pairwiseDisjoint_goodNeighbourhood H hH⟩

instance : NormalSpace (Space P) where
  normal A B hA hB hAB := by
    let H : Bool → Set (Space P) := fun i ↦ if i then B else A
    have hpair : Pairwise (fun i j ↦ Disjoint (H i) (H j)) := by
      intro i j hij
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · exact hAB
      · exact hAB.symm
      · exact False.elim (hij rfl)
    have hclosed : ∀ J : Set Bool, IsClosed (⋃ i ∈ J, H i) := by
      intro J
      have h : IsClosed (⋃ i : J, H i.val) := isClosed_iUnion_of_finite (fun i ↦ by
        cases i.val <;> assumption)
      simpa only [iUnion_subtype] using h
    have hdisc := isDiscreteFamily_of_pairwiseDisjoint_of_isClosed_biUnion hpair hclosed
    obtain ⟨U, hUo, hHU, hUU⟩ := collectionwise_normal H hdisc
    exact ⟨U false, U true, hUo false, hUo true, hHU false, hHU true,
      hUU (by decide : false ≠ true)⟩

example : T1Space (Space P) := inferInstance

example : T4Space (Space P) := inferInstance

end Space

end TopologyByExample.KappaDowker
