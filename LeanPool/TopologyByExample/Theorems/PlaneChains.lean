/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Closure
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Connected.Clopen

/-!
# Finite open chains and their nested limits

This is preliminary infrastructure for the crooked-chain construction of a
pseudo-arc. It does not assert that a sequence of crooked refinements exists.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set

namespace TopologyByExample.PseudoArcChains

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty finite chain of open sets. Links need not be connected. -/
structure OpenChain (X : Type*) [TopologicalSpace X] where
  /-- The number of links. -/
  length : ℕ
  /-- A chain has at least one link. -/
  length_pos : 0 < length
  /-- The ordered links. -/
  link : Fin length → Set X
  /-- Each link is open. -/
  isOpen_link : ∀ i, IsOpen (link i)
  /-- Exactly equal or adjacent links meet. -/
  inter_nonempty : ∀ i j, (link i ∩ link j).Nonempty ↔
    i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- The union of a chain's links. -/
def OpenChain.support (C : OpenChain X) : Set X := ⋃ i, C.link i

/-- The union of a chain is open, without any connectedness assumption. -/
theorem OpenChain.isOpen_support (C : OpenChain X) : IsOpen C.support :=
  isOpen_iUnion C.isOpen_link

/-- Closure refinement requires every fine link's closure to fit in a coarse link. -/
def OpenChain.ClosureRefines (D C : OpenChain X) : Prop :=
  ∀ j, ∃ i, closure (D.link j) ⊆ C.link i

/-- Finiteness upgrades linkwise closure refinement to refinement of the whole union. -/
theorem OpenChain.ClosureRefines.closure_support_subset {D C : OpenChain X}
    (h : D.ClosureRefines C) : closure D.support ⊆ C.support := by
  rw [OpenChain.support, closure_iUnion_of_finite]
  refine iUnion_subset fun j ↦ ?_
  obtain ⟨i, hi⟩ := h j
  exact hi.trans (subset_iUnion C.link i)

/-- The intersection of the unions of a sequence of chains. -/
def limitSet (C : ℕ → OpenChain X) : Set X := ⋂ n, (C n).support

/-- Closure refinement identifies the open-union intersection with a closed-set intersection. -/
theorem limitSet_eq_iInter_closure (C : ℕ → OpenChain X)
    (h : ∀ n, (C (n + 1)).ClosureRefines (C n)) :
    limitSet C = ⋂ n, closure (C n).support := by
  apply Subset.antisymm
  · exact iInter_mono fun _ ↦ subset_closure
  · intro x hx
    exact mem_iInter.mpr fun n ↦ (h n).closure_support_subset (mem_iInter.mp hx (n + 1))

/-- The limit of closure-refining finite chains is closed. -/
theorem isClosed_limitSet (C : ℕ → OpenChain X)
    (h : ∀ n, (C (n + 1)).ClosureRefines (C n)) : IsClosed (limitSet C) := by
  rw [limitSet_eq_iInter_closure C h]
  exact isClosed_iInter fun _ ↦ isClosed_closure

variable {Y : Type*} [MetricSpace Y]

/-- A strict mesh bound stated directly in terms of distances within each link. -/
def OpenChain.HasMesh (C : OpenChain Y) (ε : ℝ) : Prop :=
  ∀ i, ∀ x ∈ C.link i, ∀ y ∈ C.link i, dist x y < ε

/-- A finite chain with bounded mesh has bounded union. -/
theorem OpenChain.HasMesh.isBounded_support {C : OpenChain Y} {ε : ℝ}
    (h : C.HasMesh ε) : Bornology.IsBounded C.support := by
  apply Bornology.isBounded_iUnion.mpr
  intro i
  exact Metric.isBounded_iff.mpr ⟨ε, fun x hx y hy ↦ (h i x hx y hy).le⟩

/-- In a proper metric space, closure refinement and a bounded first mesh give compactness. -/
theorem isCompact_limitSet [ProperSpace Y] (C : ℕ → OpenChain Y) {ε : ℝ}
    (h : ∀ n, (C (n + 1)).ClosureRefines (C n)) (hmesh : (C 0).HasMesh ε) :
    IsCompact (limitSet C) := by
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_limitSet C h, hmesh.isBounded_support.subset (iInter_subset _ 0)⟩

/-- A point retained by every stage lies in the limit. -/
theorem mem_limitSet {C : ℕ → OpenChain X} {x : X}
    (h : ∀ n, x ∈ (C n).support) : x ∈ limitSet C :=
  mem_iInter.mpr h

/-- Each link of a chain is nonempty. -/
theorem OpenChain.nonempty_link (C : OpenChain X) (i : Fin C.length) :
    (C.link i).Nonempty := by
  simpa using (C.inter_nonempty i i).mpr ⟨by omega, by omega⟩

/-- Small links cannot cross two sets separated by more than the mesh. -/
theorem OpenChain.subset_or_subset_of_small_mesh (C : OpenChain Y) {U V : Set Y}
    {ε : ℝ} (hε : 0 < ε) (hmesh : C.HasMesh ε) (hcover : C.support ⊆ U ∪ V)
    (hsep : ∀ x ∈ U, ∀ y ∈ V, ε ≤ dist x y) : C.support ⊆ U ∨ C.support ⊆ V := by
  have hdisjoint : Disjoint U V := by
    refine disjoint_left.mpr fun x hxU hxV ↦ ?_
    have hle : ε ≤ 0 := by simpa only [dist_self] using hsep x hxU x hxV
    exact hε.not_ge hle
  have hsides (i : Fin C.length) : C.link i ⊆ U ∨ C.link i ⊆ V := by
    obtain ⟨x, hx⟩ := C.nonempty_link i
    rcases hcover (mem_iUnion.mpr ⟨i, hx⟩) with hxU | hxV
    · left
      intro y hy
      rcases hcover (mem_iUnion.mpr ⟨i, hy⟩) with hyU | hyV
      · exact hyU
      · exact ((hmesh i x hx y hy).not_ge (hsep x hxU y hyV)).elim
    · right
      intro y hy
      rcases hcover (mem_iUnion.mpr ⟨i, hy⟩) with hyU | hyV
      · exact ((hmesh i y hy x hx).not_ge (hsep y hyU x hxV)).elim
      · exact hyV
  have propagate (S T : Set Y) (hST : Disjoint S T)
      (hs : ∀ i, C.link i ⊆ S ∨ C.link i ⊆ T)
      (hzero : C.link ⟨0, C.length_pos⟩ ⊆ S) : C.support ⊆ S := by
    have hall (n : ℕ) (hn : n < C.length) : C.link ⟨n, hn⟩ ⊆ S := by
      induction n with
      | zero => exact hzero
      | succ n hi =>
        have hn' : n < C.length := by omega
        rcases hs ⟨n + 1, hn⟩ with hS | hT
        · exact hS
        · obtain ⟨x, hxi, hxj⟩ := (C.inter_nonempty ⟨n, hn'⟩ ⟨n + 1, hn⟩).mpr
            ⟨by simp; omega, by simp⟩
          exact (hST.notMem_of_mem_left (hi hn' hxi) (hT hxj)).elim
    exact iUnion_subset fun i ↦ hall i.val i.isLt
  rcases hsides ⟨0, C.length_pos⟩ with hU | hV
  · exact Or.inl (propagate U V hdisjoint hsides hU)
  · exact Or.inr (propagate V U hdisjoint.symm (fun i ↦ (hsides i).symm) hV)

/-- Shrinking closure-refining chains have preconnected limit, even with disconnected links. -/
theorem isPreconnected_limitSet [ProperSpace Y] (C : ℕ → OpenChain Y) {ε₀ : ℝ}
    (hrefine : ∀ n, (C (n + 1)).ClosureRefines (C n))
    (hbound : (C 0).HasMesh ε₀)
    (hfine : ∀ ε > 0, ∃ N, ∀ n, N ≤ n → (C n).HasMesh ε) :
    IsPreconnected (limitSet C) := by
  classical
  have hclosed := isClosed_limitSet C hrefine
  have hcompact := isCompact_limitSet C hrefine hbound
  have hmono : Antitone (fun n ↦ closure (C n).support) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (hrefine n).closure_support_subset.trans subset_closure
  have hcompact' (n : ℕ) : IsCompact (closure (C n).support) :=
    hbound.isBounded_support.isCompact_closure.of_isClosed_subset isClosed_closure
      (hmono (Nat.zero_le n))
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed).mpr
  intro A B hA hB hcover hAB
  let KA := limitSet C ∩ A
  let KB := limitSet C ∩ B
  have hdisjoint : Disjoint KA KB := hAB.mono inter_subset_right inter_subset_right
  obtain ⟨r, hr, hdis⟩ := hdisjoint.exists_thickenings
    (hcompact.inter_right hA) (hclosed.inter hB)
  let U := Metric.thickening (r / 3) KA
  let V := Metric.thickening (r / 3) KB
  have hthird : 0 < r / 3 := by positivity
  have hthird_le : r / 3 ≤ r := by linarith
  have hU : IsOpen U := Metric.isOpen_thickening
  have hV : IsOpen V := Metric.isOpen_thickening
  have hKA : KA ⊆ U := Metric.self_subset_thickening hthird _
  have hKB : KB ⊆ V := Metric.self_subset_thickening hthird _
  have hUV : Disjoint U V := hdis.mono
    (Metric.thickening_mono hthird_le KA) (Metric.thickening_mono hthird_le KB)
  have hsep : ∀ x ∈ U, ∀ y ∈ V, r / 3 ≤ dist x y := by
    intro x hx y hy
    by_contra! hxy
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
    have hya : dist y a < r := by
      have htri := dist_triangle y x a
      rw [dist_comm y x] at htri
      linarith
    exact hdis.notMem_of_mem_left (Metric.mem_thickening_iff.mpr ⟨a, ha, hya⟩)
      (Metric.thickening_mono hthird_le KB hy)
  have hKU : limitSet C ⊆ U ∪ V := by
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact Or.inl (hKA ⟨hx, hxA⟩)
    · exact Or.inr (hKB ⟨hx, hxB⟩)
  obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact' hmono.directed_ge hcompact'
    (fun _ ↦ isClosed_closure) ((hU.union hV).mem_nhdsSet.mpr
      (by rwa [← limitSet_eq_iInter_closure C hrefine]))
  obtain ⟨M, hM⟩ := hfine (r / 3) hthird
  let n := max N M
  have hCn : (C n).support ⊆ U ∪ V :=
    subset_closure.trans ((hmono (le_max_left N M)).trans hN)
  rcases (C n).subset_or_subset_of_small_mesh hthird
    (hM n (le_max_right N M)) hCn hsep with hside | hside
  · left
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact hxA
    · exact (hUV.notMem_of_mem_left (hside (mem_iInter.mp hx n)) (hKB ⟨hx, hxB⟩)).elim
  · right
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact (hUV.notMem_of_mem_left (hKA ⟨hx, hxA⟩) (hside (mem_iInter.mp hx n))).elim
    · exact hxB

/-- A retained point makes a shrinking closure-refining chain limit connected. -/
theorem isConnected_limitSet [ProperSpace Y] (C : ℕ → OpenChain Y) {ε₀ : ℝ}
    (hrefine : ∀ n, (C (n + 1)).ClosureRefines (C n))
    (hbound : (C 0).HasMesh ε₀)
    (hfine : ∀ ε > 0, ∃ N, ∀ n, N ≤ n → (C n).HasMesh ε)
    {p : Y} (hp : ∀ n, p ∈ (C n).support) : IsConnected (limitSet C) :=
  ⟨⟨p, mem_limitSet hp⟩, isPreconnected_limitSet C hrefine hbound hfine⟩

end TopologyByExample.PseudoArcChains
