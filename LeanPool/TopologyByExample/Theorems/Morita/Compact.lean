/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.Metrizable.ContinuousMap
public import LeanPool.TopologyByExample.Theorems.Morita.Pairs

/-!
# A compact space satisfying the hypothesis of Morita's conjecture M(b) is metrizable

Write `MoritaBHyp X` for the hypothesis of Morita's conjecture M(b): the product `X × Y` is
normal for every normal `T₁` space `Y` whose products `Y × M` with metrizable spaces `M` are all
normal (we call such `Y` a test space). We prove:

* the hypothesis passes to closed subspaces and, for `T₁` spaces, to the square `X × X`: if `Y`
  is a test space, so is `X × Y`, because `(X × Y) × M` is homeomorphic to `X × (Y × M)` and
  `Y × M` is again a test space;
* a compact Hausdorff space `X` such that every family of open subsets of `X × X` has a countable
  subfamily with the same union is metrizable. The complement of the diagonal is a countable
  union of closed sets `F s` (regularity and the countable-subfamily property); Urysohn functions
  `f s` on `X × X`, vanishing on the diagonal and equal to `1` on `F s`, give a continuous
  injection `x ↦ (s ↦ f s (x, ·))` of `X` into a countable product of the metrizable spaces
  `C(X, ℝ)`, which is an embedding because `X` is compact;
* combining these with the hereditary Lindelöf property of compact spaces `Z` with
  `Z × BingH Omega1` normal (Bing's Example H is a test space), a compact Hausdorff space
  satisfying `MoritaBHyp` is metrizable.

## Main results

* `TopologyByExample.Morita.MoritaBHyp`: the hypothesis of Morita's conjecture M(b).
* `TopologyByExample.Morita.MoritaBHyp.prod_self`, `TopologyByExample.Morita.MoritaBHyp.subtype`.
* `TopologyByExample.Morita.metrizableSpace_of_countable_biUnion_prod`.
* `TopologyByExample.Morita.metrizableSpace_of_compact_of_moritaB_hyp`.

## References

The argument is our own reconstruction of Bing-type product arguments in the style of K. Chiba's
1985 thesis (read for its arguments on products with Bing-type spaces); nothing here is claimed to
be new. This file is used in the proof of Morita's conjecture M(b) (catalogue problem
TBE-OP-0042) in `TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita

/-- The hypothesis of Morita's conjecture M(b) on `X`: `X × Y` is normal for every normal `T₁`
space `Y` whose product with every metrizable space is normal. -/
def MoritaBHyp (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
    (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
    NormalSpace (X × Y)

/-- If all products of `Y` with metrizable spaces are normal, the same holds for `Y × M` with
`M` metrizable. -/
theorem normalSpace_prod_prod_of_metrizable {Y M : Type} [TopologicalSpace Y]
    [TopologicalSpace M] [MetrizableSpace M]
    (hY : ∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M))
    (M' : Type) [TopologicalSpace M'] [MetrizableSpace M'] : NormalSpace ((Y × M) × M') :=
  have := hY (M × M') inferInstance
  (Homeomorph.prodAssoc Y M M').symm.normalSpace

namespace MoritaBHyp

variable {X : Type} [TopologicalSpace X]

/-- If `X` satisfies the hypothesis of M(b) and `Y` is a test space, then all products of
`X × Y` with metrizable spaces are normal. -/
theorem normalSpace_prod_prod (hX : MoritaBHyp X) {Y : Type} [TopologicalSpace Y]
    [T1Space Y]
    (hY : ∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M))
    (M : Type) [TopologicalSpace M] [MetrizableSpace M] : NormalSpace ((X × Y) × M) :=
  have := hX (Y × M) (hY M inferInstance) inferInstance fun M' _ _ ↦
    normalSpace_prod_prod_of_metrizable hY M'
  (Homeomorph.prodAssoc X Y M).symm.normalSpace

/-- For a `T₁` space, the hypothesis of M(b) passes to the square. -/
theorem prod_self [T1Space X] (hX : MoritaBHyp X) : MoritaBHyp (X × X) := by
  intro Y _ hNY hTY hY
  have hXY : NormalSpace (X × Y) := hX Y hNY hTY hY
  have := hX (X × Y) hXY inferInstance fun M _ _ ↦ hX.normalSpace_prod_prod hY M
  exact (Homeomorph.prodAssoc X X Y).symm.normalSpace

/-- The hypothesis of M(b) passes to closed subspaces. -/
theorem subtype (hX : MoritaBHyp X) {K : Set X} (hK : IsClosed K) : MoritaBHyp K := by
  intro Y _ hNY hTY hY
  have := hX Y hNY hTY hY
  exact (hK.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).normalSpace

end MoritaBHyp

/-- A compact Hausdorff space `X` such that every family of open subsets of `X × X` has a
countable subfamily with the same union is metrizable. -/
theorem metrizableSpace_of_countable_biUnion_prod {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X]
    (h : ∀ (ι : Type) (U : ι → Set (X × X)), (∀ i, IsOpen (U i)) →
      ∃ s : Set ι, s.Countable ∧ ⋃ i ∈ s, U i = ⋃ i, U i) : MetrizableSpace X := by
  classical
  let O : Set (X × X) := (diagonal X)ᶜ
  have hO : IsOpen O := isClosed_diagonal.isOpen_compl
  have hF : ∀ w : O, ∃ t ∈ 𝓝 (w : X × X), IsClosed t ∧ t ⊆ O := fun w ↦
    exists_mem_nhds_isClosed_subset (hO.mem_nhds w.property)
  choose F hFw hFc hFO using hF
  obtain ⟨s, hs, hsU⟩ := h O (fun w ↦ interior (F w)) fun _ ↦ isOpen_interior
  have hcov : ∀ x y : X, x ≠ y → ∃ w ∈ s, (x, y) ∈ F w := by
    intro x y hxy
    have hmem : (x, y) ∈ ⋃ w : O, interior (F w) :=
      mem_iUnion.2 ⟨⟨(x, y), hxy⟩, mem_interior_iff_mem_nhds.2 (hFw ⟨(x, y), hxy⟩)⟩
    rw [← hsU] at hmem
    obtain ⟨w, hw, hxyw⟩ := mem_iUnion₂.1 hmem
    exact ⟨w, hw, interior_subset hxyw⟩
  have hf : ∀ w : O, ∃ f : C(X × X, ℝ), EqOn f 0 (diagonal X) ∧ EqOn f 1 (F w) := by
    intro w
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_diagonal (hFc w)
      (disjoint_compl_right.mono_right (hFO w))
    exact ⟨f, hf0, hf1⟩
  choose f hf0 hf1 using hf
  have := hs.to_subtype
  let G : X → (s → C(X, ℝ)) := fun x w ↦ (f w).curry x
  have hG : Continuous G := continuous_pi fun w ↦ (f w).curry.continuous
  have hGi : Function.Injective G := by
    intro x y hxy
    by_contra hne
    obtain ⟨w, hw, hxyw⟩ := hcov x y hne
    have he := congrArg (fun φ : s → C(X, ℝ) ↦ φ ⟨w, hw⟩ y) hxy
    have h1 : f w (x, y) = 1 := hf1 w hxyw
    have h0 : f w (y, y) = 0 := hf0 w (mem_diagonal y)
    simp only [G, ContinuousMap.curry_apply] at he
    rw [h1, h0] at he
    exact one_ne_zero he
  exact (hG.isClosedEmbedding hGi).isEmbedding.metrizableSpace

/-- **A compact Hausdorff space satisfying the hypothesis of M(b) is metrizable.** -/
theorem metrizableSpace_of_compact_of_moritaB_hyp {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hX : MoritaBHyp X) : MetrizableSpace X := by
  have hN : NormalSpace ((X × X) × BingH Omega1) :=
    hX.prod_self (BingH Omega1) inferInstance inferInstance fun M _ _ ↦
      BingH.normalSpace_prod_metrizable M
  exact metrizableSpace_of_countable_biUnion_prod fun _ U hU ↦
    exists_countable_biUnion_eq_iUnion hN U hU

end TopologyByExample.Morita
