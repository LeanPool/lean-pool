/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.OpenProblems.Definitions
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Spaces.OmegaOne

/-!
# Closed `G_δ` sets inside closures of countable sets

A compact Hausdorff space `X` of countable tightness contains a nonempty closed `G_δ` set `H` with
`H ⊆ closure S` for some countable `S` (Juhász; Arhangel'skii). If `X` is moreover homogeneous,
every point lies in such a set.

## Proof

Suppose not. By recursion on `α < ω₁` choose points `x α` and closed `G_δ` sets `H α`: the
intersection `F α = ⋂_{β < α} H β` is a nonempty closed `G_δ` set (a countable intersection of a
decreasing family of nonempty compact sets), so it is not contained in the closure of the countable
set `S α = {x β | β < α}`; pick `x α ∈ F α \ closure (S α)` and let `H α` be `F α` intersected with
a zero set containing `x α` and missing `closure (S α)`. A point `p` in every
`closure {x β | β ≥ α}` lies in `closure (S γ)` for some `γ` by countable tightness, and also in
`H γ`, which misses `closure (S γ)`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Filter Function Topology

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

universe u

section Zero

variable {X : Type u} [TopologicalSpace X]

/-- In a normal `T₁` space, a point outside a closed set `K` lies in a closed `G_δ` set disjoint
from `K`. -/
theorem exists_isClosed_isGδ_mem_disjoint [NormalSpace X] [T1Space X] {x : X} {K : Set X}
    (hK : IsClosed K) (hx : x ∉ K) :
    ∃ Z : Set X, IsClosed Z ∧ IsGδ Z ∧ x ∈ Z ∧ Disjoint Z K := by
  obtain ⟨f, hf0, hf1, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton hK (disjoint_singleton_left.2 hx)
  refine ⟨f ⁻¹' {0}, isClosed_singleton.preimage f.continuous,
    (isClosed_singleton (x := (0 : ℝ))).isGδ.preimage f.continuous, hf0 rfl, ?_⟩
  refine disjoint_left.2 fun y hy hyK ↦ ?_
  have h1 : f y = 1 := hf1 hyK
  have h0 : f y = 0 := hy
  rw [h0] at h1
  exact zero_ne_one h1

end Zero

section Recursion

variable {X : Type} [TopologicalSpace X] [Nonempty X]

open Classical in
/-- One step of the recursion: a point together with a closed `G_δ` set containing it, inside `F`
and disjoint from `closure S`, if there is one. -/
def nextPair (F S : Set X) : X × Set X :=
  if h : ∃ p : X × Set X, p.1 ∈ p.2 ∧ p.2 ⊆ F ∧ IsClosed p.2 ∧ IsGδ p.2 ∧
      Disjoint p.2 (closure S) then h.choose
  else (Classical.arbitrary X, ∅)

/-- The step of the recursion succeeds whenever a suitable pair exists. -/
theorem nextPair_spec {F S : Set X} (h : ∃ p : X × Set X, p.1 ∈ p.2 ∧ p.2 ⊆ F ∧ IsClosed p.2 ∧
      IsGδ p.2 ∧ Disjoint p.2 (closure S)) :
    (nextPair F S).1 ∈ (nextPair F S).2 ∧ (nextPair F S).2 ⊆ F ∧ IsClosed (nextPair F S).2 ∧
      IsGδ (nextPair F S).2 ∧ Disjoint (nextPair F S).2 (closure S) := by
  simp only [nextPair, h, ↓reduceDIte]
  exact h.choose_spec

/-- The recursively chosen pairs `(x α, H α)`, `α < ω₁`. -/
def freePairs (X : Type) [TopologicalSpace X] [Nonempty X] : OmegaOne → X × Set X :=
  wellFounded_lt.fix fun a rec ↦
    nextPair (⋂ b : Iio a, (rec b.val b.prop).2) (range fun b : Iio a ↦ (rec b.val b.prop).1)

/-- The intersection of the earlier sets. -/
def pastInter (a : OmegaOne) : Set X := ⋂ b : Iio a, (freePairs X b.val).2

/-- The earlier points. -/
def pastPoints (a : OmegaOne) : Set X := range fun b : Iio a ↦ (freePairs X b.val).1

/-- The recursion equation for `freePairs`. -/
theorem freePairs_eq (a : OmegaOne) :
    freePairs X a = nextPair (pastInter a) (pastPoints a) := by
  rw [freePairs, wellFounded_lt.fix_eq]
  rfl

/-- Countably many earlier points. -/
theorem countable_pastPoints (a : OmegaOne) : (pastPoints (X := X) a).Countable := by
  have : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
  exact countable_range _

/-- The pairs have the required properties, as long as no nonempty closed `G_δ` set lies in the
closure of a countable set. -/
theorem freePairs_spec [CompactSpace X] [T2Space X]
    (hno : ∀ H : Set X, IsClosed H → IsGδ H → H.Nonempty → ∀ S : Set X, S.Countable →
      ¬ H ⊆ closure S) (a : OmegaOne) :
    (freePairs X a).1 ∈ (freePairs X a).2 ∧ (freePairs X a).2 ⊆ pastInter a ∧
      IsClosed (freePairs X a).2 ∧ IsGδ (freePairs X a).2 ∧
      Disjoint (freePairs X a).2 (closure (pastPoints a)) := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  rw [freePairs_eq]
  apply nextPair_spec
  have hcl : IsClosed (pastInter (X := X) a) := isClosed_iInter fun b ↦ (ih b.val b.prop).2.2.1
  have hGδ : IsGδ (pastInter (X := X) a) := by
    have : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
    exact IsGδ.iInter fun b ↦ (ih b.val b.prop).2.2.2.1
  have hmono : ∀ b c : Iio a, b.val ≤ c.val → (freePairs X c.val).2 ⊆ (freePairs X b.val).2 := by
    intro b c hbc
    rcases hbc.lt_or_eq with hlt | heq
    · exact (ih c.val c.prop).2.1.trans (iInter_subset_of_subset ⟨b.val, hlt⟩ Subset.rfl)
    · rw [heq]
  have hne : (pastInter (X := X) a).Nonempty := by
    rcases isEmpty_or_nonempty (Iio a) with hI | hI
    · simp [pastInter]
    · refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
        (fun b ↦ ⟨_, (ih b.val b.prop).1⟩) (fun b ↦ (ih b.val b.prop).2.2.1.isCompact)
        (fun b ↦ (ih b.val b.prop).2.2.1)
      intro b c
      rcases le_total b.val c.val with h | h
      · exact ⟨c, hmono b c h, Subset.rfl⟩
      · exact ⟨b, Subset.rfl, hmono c b h⟩
  have hnot := hno _ hcl hGδ hne _ (countable_pastPoints a)
  obtain ⟨x, hxF, hxS⟩ := not_subset.1 hnot
  obtain ⟨Z, hZc, hZg, hxZ, hZd⟩ := exists_isClosed_isGδ_mem_disjoint isClosed_closure hxS
  exact ⟨(x, pastInter a ∩ Z), ⟨hxF, hxZ⟩, inter_subset_left, hcl.inter hZc, hGδ.inter hZg,
    hZd.mono_left inter_subset_right⟩

/-- **Juhász's lemma.** A nonempty compact Hausdorff space of countable tightness contains a
nonempty closed `G_δ` set lying in the closure of a countable set. -/
theorem exists_isClosed_isGδ_subset_closure_countable [CompactSpace X] [T2Space X]
    [CountablyTightSpace X] :
    ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ H.Nonempty ∧ ∃ S : Set X, S.Countable ∧
      H ⊆ closure S := by
  by_contra hcon
  have hno : ∀ H : Set X, IsClosed H → IsGδ H → H.Nonempty → ∀ S : Set X, S.Countable →
      ¬ H ⊆ closure S := fun H h1 h2 h3 S hS h4 ↦ hcon ⟨H, h1, h2, h3, S, hS, h4⟩
  have hspec := freePairs_spec hno
  set x : OmegaOne → X := fun a ↦ (freePairs X a).1
  -- the sets decrease
  have hmono : ∀ b c : OmegaOne, b ≤ c → (freePairs X c).2 ⊆ (freePairs X b).2 := by
    intro b c hbc
    rcases hbc.lt_or_eq with hlt | heq
    · exact (hspec c).2.1.trans (iInter_subset_of_subset ⟨b, hlt⟩ Subset.rfl)
    · rw [heq]
  let T : OmegaOne → Set X := fun a ↦ closure (x '' Ici a)
  have hT : (⋂ a, T a).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T ?_
      (fun a ↦ ⟨x a, subset_closure ⟨a, self_mem_Ici, rfl⟩⟩)
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    intro b c
    exact ⟨max b c, closure_mono (image_mono (Ici_subset_Ici.2 (le_max_left _ _))),
      closure_mono (image_mono (Ici_subset_Ici.2 (le_max_right _ _)))⟩
  obtain ⟨p, hp⟩ := hT
  have hp0 : p ∈ closure (range x) :=
    closure_mono (image_subset_range _ _) (mem_iInter.1 hp (Classical.arbitrary _))
  obtain ⟨C, hCx, hCc, hpC⟩ := CountablyTightSpace.out _ p hp0
  have hidx : ∀ c : C, ∃ b, x b = c.val := fun c ↦ hCx c.prop
  choose idx hidx using hidx
  have : Countable C := hCc.to_subtype
  obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable (countable_range idx)
  obtain ⟨γ, hγ⟩ := exists_gt m
  have hCS : C ⊆ pastPoints γ := fun c hc ↦
    ⟨⟨idx ⟨c, hc⟩, (hm ⟨⟨c, hc⟩, rfl⟩).trans_lt hγ⟩, hidx ⟨c, hc⟩⟩
  have hp1 : p ∈ closure (pastPoints γ) := closure_mono hCS hpC
  have hp2 : p ∈ (freePairs X γ).2 := by
    have hTγ : T γ ⊆ (freePairs X γ).2 := by
      refine closure_minimal ?_ (hspec γ).2.2.1
      rintro _ ⟨d, hd, rfl⟩
      exact hmono γ d hd (hspec d).1
    exact hTγ (mem_iInter.1 hp γ)
  exact disjoint_left.1 (hspec γ).2.2.2.2 hp2 hp1

end Recursion

/-- In a homogeneous compact Hausdorff space of countable tightness, every point lies in a closed
`G_δ` set contained in the closure of a countable set. -/
theorem exists_mem_isClosed_isGδ_subset_closure_countable {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [CountablyTightSpace X] (hX : IsHomogeneousSpace X) (z : X) :
    ∃ H : Set X, IsClosed H ∧ IsGδ H ∧ z ∈ H ∧ ∃ S : Set X, S.Countable ∧ H ⊆ closure S := by
  have : Nonempty X := ⟨z⟩
  obtain ⟨H, hHc, hHg, ⟨e, he⟩, S, hS, hHS⟩ :=
    exists_isClosed_isGδ_subset_closure_countable (X := X)
  obtain ⟨h, rfl⟩ := hX e z
  refine ⟨h '' H, ?_, ?_, mem_image_of_mem _ he, h '' S, hS.image _, ?_⟩
  · rw [h.image_eq_preimage_symm]; exact hHc.preimage h.symm.continuous
  · rw [h.image_eq_preimage_symm]; exact hHg.preimage h.symm.continuous
  · rw [← h.image_closure]; exact image_mono hHS

end TopologyByExample.OpenProblems.Solutions.TbeOp0080
