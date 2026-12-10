/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Sublattice
public import Mathlib.Order.PrimeIdeal
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Zero-sets and maximal zero-set filters

Zero-sets form a bounded distributive lattice. Maximal proper filters on this
lattice are distinct from arbitrary traces of ordinary ultrafilters.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.ZeroSets

variable {X : Type*} [TopologicalSpace X]

/-- A zero-set is the zero fibre of a continuous real-valued function. -/
def IsZeroSet (s : Set X) : Prop := ∃ f : X → ℝ, Continuous f ∧ f ⁻¹' {0} = s

/-- Zero-sets are closed. -/
theorem IsZeroSet.isClosed {s : Set X} (hs : IsZeroSet s) : IsClosed s := by
  obtain ⟨f, hf, rfl⟩ := hs
  exact isClosed_singleton.preimage hf

/-- The empty set is a zero-set. -/
theorem isZeroSet_empty : IsZeroSet (∅ : Set X) := by
  refine ⟨fun _ ↦ 1, continuous_const, ?_⟩
  ext x
  simp

/-- The whole space is a zero-set. -/
theorem isZeroSet_univ : IsZeroSet (univ : Set X) := by
  refine ⟨fun _ ↦ 0, continuous_const, ?_⟩
  ext x
  simp

/-- The union of two zero-sets is a zero-set. -/
theorem IsZeroSet.union {s t : Set X} (hs : IsZeroSet s) (ht : IsZeroSet t) :
    IsZeroSet (s ∪ t) := by
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨g, hg, rfl⟩ := ht
  refine ⟨fun x ↦ f x * g x, hf.mul hg, ?_⟩
  ext x
  simp [mul_eq_zero]

/-- The intersection of two zero-sets is a zero-set. -/
theorem IsZeroSet.inter {s t : Set X} (hs : IsZeroSet s) (ht : IsZeroSet t) :
    IsZeroSet (s ∩ t) := by
  obtain ⟨f, hf, rfl⟩ := hs
  obtain ⟨g, hg, rfl⟩ := ht
  refine ⟨fun x ↦ f x ^ 2 + g x ^ 2, (hf.pow 2).add (hg.pow 2), ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

/-- Zero-sets are preserved by continuous inverse images. -/
theorem IsZeroSet.preimage {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {s : Set Y} (hs : IsZeroSet s) : IsZeroSet (f ⁻¹' s) := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact ⟨g ∘ f, hg.comp hf, rfl⟩

/-- The sublattice of zero-sets. -/
def zeroSetSublattice (X : Type*) [TopologicalSpace X] : Sublattice (Set X) where
  carrier := {s | IsZeroSet s}
  supClosed' := fun _ hs _ ht ↦ hs.union ht
  infClosed' := fun _ hs _ ht ↦ hs.inter ht

/-- Bundled zero-sets of a space. -/
abbrev ZeroSet (X : Type*) [TopologicalSpace X] := zeroSetSublattice X

namespace ZeroSet

/-- The zero-set represented by a bundled element. -/
theorem isZeroSet (s : ZeroSet X) : IsZeroSet (s : Set X) := s.property

/-- A bundled zero-set is closed. -/
theorem isClosed (s : ZeroSet X) : IsClosed (s : Set X) := (isZeroSet s).isClosed

instance : OrderBot (ZeroSet X) where
  bot := ⟨∅, isZeroSet_empty⟩
  bot_le _ := empty_subset _

instance : OrderTop (ZeroSet X) where
  top := ⟨univ, isZeroSet_univ⟩
  le_top _ := subset_univ _

/-- The underlying set of the bottom zero-set. -/
@[simp] theorem coe_bot : ((⊥ : ZeroSet X) : Set X) = ∅ := rfl

/-- The underlying set of the top zero-set. -/
@[simp] theorem coe_top : ((⊤ : ZeroSet X) : Set X) = univ := rfl

/-- Intersection is the meet of zero-sets. -/
@[simp] theorem coe_inf (s t : ZeroSet X) :
    ((s ⊓ t : ZeroSet X) : Set X) = (s : Set X) ∩ (t : Set X) := rfl

/-- Union is the join of zero-sets. -/
@[simp] theorem coe_sup (s t : ZeroSet X) :
    ((s ⊔ t : ZeroSet X) : Set X) = (s : Set X) ∪ (t : Set X) := rfl

end ZeroSet

/-- The trace of an ordinary filter on the lattice of zero-sets. -/
def trace (F : Filter X) : Order.PFilter (ZeroSet X) :=
  (Order.IsPFilter.of_def (F := {s : ZeroSet X | (s : Set X) ∈ F})
    ⟨⊤, univ_mem⟩
    (fun s hs t ht ↦ ⟨s ⊓ t, inter_mem hs ht, inf_le_left, inf_le_right⟩)
    (fun h hs ↦ mem_of_superset hs h)).toPFilter

/-- Membership in the trace is ordinary filter membership. -/
@[simp] theorem mem_trace (F : Filter X) (s : ZeroSet X) : s ∈ trace F ↔ (s : Set X) ∈ F := Iff.rfl

/-- A nontrivial ordinary filter has a proper zero-set trace. -/
theorem trace_proper (F : Filter X) [NeBot F] : (trace F).dual.IsProper :=
  Order.Ideal.isProper_of_notMem (p := OrderDual.toDual (⊥ : ZeroSet X))
    (by change (∅ : Set X) ∉ F; exact empty_notMem F)

/-- Every proper zero-set filter has a maximal proper extension. -/
theorem exists_maximal_extension (F : Order.PFilter (ZeroSet X)) (hF : F.dual.IsProper) :
    ∃ G : Order.PFilter (ZeroSet X), F ≤ G ∧ G.dual.IsMaximal := by
  obtain ⟨J, hJ, hm⟩ := hF.exists_le_maximal
  exact ⟨⟨J⟩, hJ, hm⟩

/-- A maximal proper filter of zero-sets. -/
abbrev ZUltrafilter (X : Type*) [TopologicalSpace X] :=
  {F : Order.PFilter (ZeroSet X) // F.dual.IsMaximal}

namespace ZUltrafilter

/-- Maximal zero-set filters contain the whole space. -/
theorem top_mem (F : ZUltrafilter X) : (⊤ : ZeroSet X) ∈ F.val := Order.PFilter.top_mem

/-- Maximal zero-set filters omit the empty set. -/
theorem bot_notMem (F : ZUltrafilter X) : (⊥ : ZeroSet X) ∉ F.val :=
  F.property.toIsProper.top_notMem

/-- Maximal zero-set filters are prime for finite unions. -/
theorem sup_mem_iff (F : ZUltrafilter X) (s t : ZeroSet X) :
    s ⊔ t ∈ F.val ↔ s ∈ F.val ∨ t ∈ F.val := by
  let := F.property
  constructor
  · exact Order.Ideal.IsPrime.mem_or_mem (Order.Ideal.IsMaximal.isPrime (I := F.val.dual))
  · rintro (hs | ht)
    · exact Order.PFilter.mem_of_le le_sup_left hs
    · exact Order.PFilter.mem_of_le le_sup_right ht

/-- A zero-set outside a maximal filter is disjoint from some member of that filter. -/
theorem exists_disjoint_of_notMem (F : ZUltrafilter X) {s : ZeroSet X} (hs : s ∉ F.val) :
    ∃ t ∈ F.val, Disjoint (s : Set X) (t : Set X) := by
  let I := F.val.dual
  have hlt : I < I ⊔ Order.Ideal.principal (OrderDual.toDual s) :=
    Order.Ideal.lt_sup_principal_of_notMem hs
  have he := F.property.maximal_proper hlt
  have hm : OrderDual.toDual (⊥ : ZeroSet X) ∈ I ⊔ Order.Ideal.principal (OrderDual.toDual s) := by
    rw [← SetLike.mem_coe, he]
    exact mem_univ _
  obtain ⟨t, ht, u, hu, htu⟩ := Order.Ideal.mem_sup.mp hm
  refine ⟨t, ht, disjoint_left.mpr ?_⟩
  intro x hx hxt
  exact htu ⟨hxt, hu hx⟩

/-- The ordinary filter generated by the zero-sets in a maximal zero-set filter. -/
def toFilter (F : ZUltrafilter X) : Filter X where
  sets := {s | ∃ Z ∈ F.val, (Z : Set X) ⊆ s}
  univ_sets := ⟨⊤, F.top_mem, subset_rfl⟩
  sets_of_superset := by
    rintro s t ⟨Z, hZ, hZs⟩ hst
    exact ⟨Z, hZ, hZs.trans hst⟩
  inter_sets := by
    rintro s t ⟨Z, hZ, hZs⟩ ⟨W, hW, hWt⟩
    exact ⟨Z ⊓ W, Order.PFilter.inf_mem hZ hW, inter_subset_inter hZs hWt⟩

/-- The ordinary generated filter is proper. -/
instance (F : ZUltrafilter X) : NeBot F.toFilter := by
  refine ⟨fun he ↦ ?_⟩
  have hm : (∅ : Set X) ∈ F.toFilter := empty_mem_iff_bot.mpr he
  obtain ⟨Z, hZ, hZe⟩ := hm
  have he : Z = ⊥ := Subtype.ext (hZe.antisymm (empty_subset _))
  exact F.bot_notMem (he ▸ hZ)

/-- Every maximal zero-set filter is exactly the zero-set trace of an ordinary ultrafilter. -/
theorem exists_ultrafilter_trace (F : ZUltrafilter X) :
    ∃ u : Ultrafilter X, ∀ Z : ZeroSet X, (Z : Set X) ∈ u ↔ Z ∈ F.val := by
  let u := Ultrafilter.of F.toFilter
  refine ⟨u, fun Z ↦ ⟨?_, ?_⟩⟩
  · intro hZ
    by_contra hn
    obtain ⟨W, hW, hd⟩ := F.exists_disjoint_of_notMem hn
    have hWu : (W : Set X) ∈ u := Ultrafilter.of_le _ ⟨W, hW, subset_rfl⟩
    exact u.empty_notMem ((disjoint_iff_inter_eq_empty.mp hd) ▸ (inter_mem hZ hWu))
  · intro hZ
    exact Ultrafilter.of_le _ ⟨Z, hZ, subset_rfl⟩

/-- The ordinary ultrafilter used to represent a maximal zero-set filter. -/
def representingUltrafilter (F : ZUltrafilter X) : Ultrafilter X :=
  F.exists_ultrafilter_trace.choose

/-- Representation preserves precisely the zero-set membership data. -/
@[simp] theorem mem_representingUltrafilter (F : ZUltrafilter X) (Z : ZeroSet X) :
    (Z : Set X) ∈ F.representingUltrafilter ↔ Z ∈ F.val :=
  F.exists_ultrafilter_trace.choose_spec Z

/-- The maximal zero-set filter containing all zero-sets through a point. -/
def pure (x : X) : ZUltrafilter X :=
  let h := exists_maximal_extension (trace ((Pure.pure x : Filter X))) (trace_proper _)
  ⟨h.choose, h.choose_spec.2⟩

/-- The zero-set filter of a point consists exactly of zero-sets containing it. -/
@[simp] theorem mem_pure (x : X) (Z : ZeroSet X) : Z ∈ (pure x).val ↔ x ∈ (Z : Set X) := by
  have hle : trace ((Pure.pure x : Filter X)) ≤ (pure x).val :=
    (exists_maximal_extension (trace ((Pure.pure x : Filter X))) (trace_proper _)).choose_spec.1
  constructor
  · intro hZ
    by_contra hx
    obtain ⟨f, hf, he⟩ := Z.property
    have hfx : f x ≠ 0 := by simpa only [← he, mem_preimage, mem_singleton_iff] using hx
    let W : ZeroSet X := ⟨{y | f y = f x}, ⟨fun y ↦ f y - f x,
      hf.sub continuous_const, by ext y; simp [sub_eq_zero]⟩⟩
    have hW : W ∈ (pure x).val := hle (by change f x = f x; rfl)
    have hbot : Z ⊓ W = ⊥ := by
      apply Subtype.ext
      ext y
      constructor
      · rintro ⟨hyZ, hyW⟩
        have hfy : f y = 0 := by simpa only [← he, mem_preimage, mem_singleton_iff] using hyZ
        exact hfx (hyW.symm.trans hfy)
      · exact False.elim
    exact (pure x).bot_notMem (hbot ▸ Order.PFilter.inf_mem hZ hW)
  · exact fun hx ↦ hle hx

end ZUltrafilter
end TopologyByExample.ZeroSets
