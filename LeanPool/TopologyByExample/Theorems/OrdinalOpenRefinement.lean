/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PSpaces
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Open refinements controlled by countably many ordinal ranks

In a P-space, countable common refinements remain open. If every bad local
piece strictly lowers one of countably many monotone ordinal ranks, refinement
through an uncountable regular well-order eventually reaches a good cell at
every point. Selecting the first good cell gives an open partition.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample.OrdinalOpenRefinement

universe u
variable {X : Type u} [TopologicalSpace X]

/-- An open partition represented by the cell containing each point. -/
structure OpenPartition (X : Type u) [TopologicalSpace X] where
  /-- The selected cell. -/
  cell : X → Set X
  /-- Cells are open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- Each point belongs to its own cell. -/
  mem : ∀ x, x ∈ cell x
  /-- Selected cells are equal or disjoint. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)

/-- The distinct cells of an open partition form a locally finite family. -/
theorem OpenPartition.locallyFinite_cells (p : OpenPartition X) :
    LocallyFinite (fun U : range p.cell ↦ U.val) := by
  intro x
  refine ⟨p.cell x, (p.isOpen x).mem_nhds (p.mem x), ?_⟩
  apply (finite_singleton (⟨p.cell x, mem_range_self x⟩ : range p.cell)).subset
  intro U hU
  apply mem_singleton_iff.2
  apply Subtype.ext
  obtain ⟨y, hy⟩ := U.property
  rcases p.eq_or_disjoint x y with he | hd
  · exact hy ▸ he.symm
  · have hn : (p.cell y ∩ p.cell x).Nonempty := hy ▸ hU
    obtain ⟨z, hzy, hzx⟩ := hn
    exact False.elim (Set.disjoint_left.1 hd hzx hzy)

/-- The distinct cells cover the whole space. -/
theorem OpenPartition.iUnion_cells (p : OpenPartition X) :
    (⋃ U : range p.cell, U.val) = univ := by
  rw [iUnion_eq_univ_iff]
  intro x
  exact ⟨⟨p.cell x, mem_range_self x⟩, p.mem x⟩

/-- A local partition of an open set whose bad cells lower an ordinal rank. -/
structure LocalRefinement (Good : Set X → Prop) (rank : Set X → ℕ → Ordinal.{u})
    (U : Set X) where
  /-- The selected smaller cell. -/
  cell : U → Set X
  /-- Each smaller cell is open. -/
  isOpen : ∀ x, IsOpen (cell x)
  /-- Each selecting point belongs to its cell. -/
  mem : ∀ x, x.val ∈ cell x
  /-- Each smaller cell lies in the given open set. -/
  subset : ∀ x, cell x ⊆ U
  /-- Selected cells partition the open set. -/
  eq_or_disjoint : ∀ x y, cell x = cell y ∨ Disjoint (cell x) (cell y)
  /-- Bad cells have strictly smaller rank in at least one coordinate. -/
  progress : ∀ x, ¬Good (cell x) → ∃ k, rank (cell x) k < rank U k

/-- The local data sufficient for the transfinite refinement argument. -/
structure Data (X : Type u) [TopologicalSpace X] where
  /-- The desired property of the final cells. -/
  Good : Set X → Prop
  /-- Countably many ordinal ranks. -/
  rank : Set X → ℕ → Ordinal.{u}
  /-- Inclusion cannot increase a rank. -/
  rank_mono : ∀ {U V}, U ⊆ V → ∀ k, rank U k ≤ rank V k
  /-- Every open set has a local refinement with strict progress on bad pieces. -/
  refine : ∀ U, IsOpen U → LocalRefinement Good rank U

variable [PSpace X]

/-- The common refinement of countably many open partitions. -/
def common {κ : Type*} [Countable κ] (p : κ → OpenPartition X) : OpenPartition X where
  cell x := ⋂ i, (p i).cell x
  isOpen x := PSpace.isOpen_iInter _ (fun i ↦ (p i).isOpen x)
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

/-- A common cell lies in every constituent cell. -/
theorem common_subset {κ : Type*} [Countable κ] (p : κ → OpenPartition X) (x : X) (i : κ) :
    (common p).cell x ⊆ (p i).cell x := iInter_subset _ i

variable (D : Data X)

/-- Refine the cell containing a point by its chosen local partition. -/
def refinedCell (p : OpenPartition X) (x : X) : Set X :=
  (D.refine (p.cell x) (p.isOpen x)).cell ⟨x, p.mem x⟩

/-- Local refinement preserves the open-partition structure. -/
def refine (p : OpenPartition X) : OpenPartition X where
  cell := refinedCell D p
  isOpen x := (D.refine (p.cell x) (p.isOpen x)).isOpen _
  mem x := (D.refine (p.cell x) (p.isOpen x)).mem _
  eq_or_disjoint x y := by
    rcases p.eq_or_disjoint x y with he | hd
    · have same {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U = V)
          (a : U) (b : V) :
          (D.refine U hU).cell a = (D.refine V hV).cell b ∨
            Disjoint ((D.refine U hU).cell a) ((D.refine V hV).cell b) := by
        subst V
        exact (D.refine U hU).eq_or_disjoint a b
      exact same (p.isOpen x) (p.isOpen y) he ⟨x, p.mem x⟩ ⟨y, p.mem y⟩
    · exact Or.inr (hd.mono ((D.refine (p.cell x) (p.isOpen x)).subset _)
        ((D.refine (p.cell y) (p.isOpen y)).subset _))

omit [PSpace X] in
/-- Every refined cell lies in its original cell. -/
theorem refine_subset (p : OpenPartition X) (x : X) :
    (refine D p).cell x ⊆ p.cell x :=
  (D.refine (p.cell x) (p.isOpen x)).subset _

omit [PSpace X] in
/-- A bad refined cell strictly lowers one rank. -/
theorem refine_progress (p : OpenPartition X) (x : X)
    (hbad : ¬D.Good ((refine D p).cell x)) :
    ∃ k, D.rank ((refine D p).cell x) k < D.rank (p.cell x) k :=
  (D.refine (p.cell x) (p.isOpen x)).progress _ hbad

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [∀ a : α, Countable (Iio a)]

/-- Intersect all earlier cells and refine, throughout the given well-order. -/
def sequence : α → OpenPartition X :=
  wellFounded_lt.fix fun a prev ↦ refine D
    (common (fun b : Iio a ↦ prev b.val b.property))

/-- The recursion equation for the partitions. -/
theorem sequence_eq (a : α) :
    sequence D a = refine D (common (fun b : Iio a ↦ sequence D b.val)) := by
  rw [sequence, WellFounded.fix_eq]

/-- A later cell is contained in each earlier cell selected by the same point. -/
theorem sequence_subset {a b : α} (hba : b < a) (x : X) :
    (sequence D a).cell x ⊆ (sequence D b).cell x := by
  rw [sequence_eq D a]
  exact (refine_subset D (common (fun c : Iio a ↦ sequence D c.val)) x).trans
    (common_subset (fun c : Iio a ↦ sequence D c.val) x ⟨b, hba⟩)

/-- A bad later cell has strictly smaller rank than an earlier cell in one coordinate. -/
theorem sequence_progress {a b : α} (hba : b < a) (x : X)
    (hbad : ¬D.Good ((sequence D a).cell x)) :
    ∃ k, D.rank ((sequence D a).cell x) k < D.rank ((sequence D b).cell x) k := by
  rw [sequence_eq D a] at hbad ⊢
  obtain ⟨k, hk⟩ := refine_progress D (common (fun c : Iio a ↦ sequence D c.val)) x hbad
  exact ⟨k, hk.trans_le (D.rank_mono
    (common_subset (fun c : Iio a ↦ sequence D c.val) x ⟨b, hba⟩) k)⟩

variable [Nonempty α] [NoMaxOrder α]
variable (hα : ∀ a : ℕ → α, ∃ b, ∀ n, a n < b)

include hα in
/-- Countably many rank minima force an eventually good cell at each point. -/
theorem exists_good_cell (x : X) : ∃ a : α, D.Good ((sequence D a).cell x) := by
  classical
  let rank : α → ℕ → Ordinal.{u} := fun a k ↦ D.rank ((sequence D a).cell x) k
  have minima (k : ℕ) : ∃ a : α, ∀ b, rank a k ≤ rank b k := by
    obtain ⟨v, ⟨a, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      (range (fun a ↦ rank a k)) (range_nonempty _)
    exact ⟨a, fun b ↦ le_of_not_gt (hmin _ (mem_range_self b))⟩
  choose a ha using minima
  obtain ⟨b, hb⟩ := hα a
  obtain ⟨c, hbc⟩ := exists_gt b
  refine ⟨c, ?_⟩
  by_contra hbad
  obtain ⟨k, hk⟩ := sequence_progress D hbc x hbad
  have hba : rank b k ≤ rank (a k) k := D.rank_mono (sequence_subset D (hb k) x) k
  exact hk.not_ge (hba.trans (ha k c))

omit [Nonempty α] [NoMaxOrder α] in
/-- Later cells are nested in or disjoint from earlier cells. -/
theorem sequence_subset_or_disjoint {a b : α} (hab : a ≤ b) (x y : X) :
    (sequence D b).cell y ⊆ (sequence D a).cell x ∨
      Disjoint ((sequence D a).cell x) ((sequence D b).cell y) := by
  have hsub : (sequence D b).cell y ⊆ (sequence D a).cell y := by
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact sequence_subset D hlt y
    · exact subset_rfl
  rcases (sequence D a).eq_or_disjoint x y with he | hd
  · exact Or.inl (he.symm ▸ hsub)
  · exact Or.inr (hd.mono_right hsub)

/-- The first stage at which the selected cell is good. -/
def firstStage (x : X) : α :=
  wellFounded_lt.min {a : α | D.Good ((sequence D a).cell x)} (exists_good_cell D hα x)

/-- The first selected good stage is indeed good. -/
theorem firstStage_good (x : X) : D.Good ((sequence D (firstStage D hα x)).cell x) :=
  wellFounded_lt.min_mem {a : α | D.Good ((sequence D a).cell x)}
    (exists_good_cell D hα x)

/-- A first good stage is no later than any other good stage. -/
theorem firstStage_le {x : X} {a : α} (ha : D.Good ((sequence D a).cell x)) :
    firstStage D hα x ≤ a := WellFoundedLT.min_le ha

/-- First good cells are equal or disjoint. -/
theorem firstCell_eq_or_disjoint (x y : X) :
    (sequence D (firstStage D hα x)).cell x = (sequence D (firstStage D hα y)).cell y ∨
      Disjoint ((sequence D (firstStage D hα x)).cell x)
        ((sequence D (firstStage D hα y)).cell y) := by
  wlog hab : firstStage D hα x ≤ firstStage D hα y generalizing x y
  · rcases this y x (le_of_not_ge hab) with he | hd
    · exact Or.inl he.symm
    · exact Or.inr hd.symm
  rcases sequence_subset_or_disjoint D hab x y with hsub | hd
  · have hy : y ∈ (sequence D (firstStage D hα x)).cell x :=
      hsub ((sequence D (firstStage D hα y)).mem y)
    have he : (sequence D (firstStage D hα x)).cell x =
        (sequence D (firstStage D hα x)).cell y := by
      rcases (sequence D (firstStage D hα x)).eq_or_disjoint x y with he | hd
      · exact he
      · exact False.elim (Set.disjoint_left.1 hd hy ((sequence D _).mem y))
    have hgood : D.Good ((sequence D (firstStage D hα x)).cell y) :=
      he ▸ firstStage_good D hα x
    have hstage := hab.antisymm (firstStage_le D hα hgood)
    exact Or.inl (by simpa only [← hstage] using he)
  · exact Or.inr hd

/-- The first good cells form a disjoint open refinement of the entire space. -/
def goodPartition : OpenPartition X where
  cell x := (sequence D (firstStage D hα x)).cell x
  isOpen x := (sequence D _).isOpen x
  mem x := (sequence D _).mem x
  eq_or_disjoint := firstCell_eq_or_disjoint D hα

/-- Every cell of the final partition has the requested property. -/
theorem goodPartition_good (x : X) : D.Good ((goodPartition D hα).cell x) :=
  firstStage_good D hα x

end TopologyByExample.OrdinalOpenRefinement
