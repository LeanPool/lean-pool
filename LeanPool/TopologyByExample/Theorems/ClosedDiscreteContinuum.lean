/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Separation.NotNormal
public import LeanPool.TopologyByExample.Theorems.CountableExtent
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Closed discrete sets of the cardinality of the continuum

We consider spaces with a closed discrete subset of cardinality at least `𝔠`, stated as
`∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s`, and record Jones's lemma in the form of
implications: such a space, if separable, is neither normal nor countably paracompact; and it does
not have countable extent, since `𝔠` is uncountable.

## Main statements

* `TopologyByExample.not_normalSpace_of_exists_closed_discrete_continuum_le`,
  `TopologyByExample.not_countablyParacompactSpace_of_exists_closed_discrete_continuum_le`: Jones's
  lemma, for normality and for countable paracompactness.
* `TopologyByExample.not_countableExtent_of_exists_closed_discrete_continuum_le`: such a space does
  not have countable extent.
* `TopologyByExample.Homeomorph.exists_closed_discrete_continuum_le_iff`: the property is
  invariant under homeomorphism.

## Tags

Jones's lemma, closed discrete set, continuum, normal, countably paracompact, extent

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Jones's lemma.** A separable space with a closed discrete subset of cardinality at least
`𝔠` is not normal. -/
theorem not_normalSpace_of_exists_closed_discrete_continuum_le [SeparableSpace X]
    (h : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) : ¬NormalSpace X := by
  obtain ⟨s, hs, hd, hmk⟩ := h
  have := hd.to_subtype
  exact hs.not_normal_of_continuum_le_mk hmk

/-- **Jones's lemma** for countable paracompactness. A separable space with a closed discrete
subset of cardinality at least `𝔠` is not countably paracompact. -/
theorem not_countablyParacompactSpace_of_exists_closed_discrete_continuum_le [SeparableSpace X]
    (h : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) : ¬CountablyParacompactSpace X := by
  obtain ⟨s, hs, hd, hmk⟩ := h
  have := hd.to_subtype
  exact hs.not_countablyParacompactSpace_of_continuum_le_mk hmk

/-- A space with a closed discrete subset of cardinality at least `𝔠` does not have countable
extent: that subset is uncountable and has no accumulation point. -/
theorem not_countableExtent_of_exists_closed_discrete_continuum_le
    (h : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) :
    ¬∀ s : Set X, ¬s.Countable → ∃ x, AccPt x (𝓟 s) := by
  obtain ⟨s, hs, hd, hmk⟩ := h
  intro hX
  have hc := countableExtent_iff.1 hX s hs hd
  rw [← le_aleph0_iff_set_countable] at hc
  exact (aleph0_lt_continuum.trans_le hmk).not_ge hc

namespace Homeomorph

private theorem exists_closed_discrete_continuum_le_of (e : X ≃ₜ Y)
    (h : ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) :
    ∃ s : Set Y, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  obtain ⟨s, hs, hd, hmk⟩ := h
  refine ⟨e '' s, e.isClosed_image.2 hs, hd.image e.isInducing, ?_⟩
  rw [← Cardinal.lift_le.{u}, lift_continuum, mk_image_eq_lift _ _ e.injective,
    ← lift_continuum.{v, u}, Cardinal.lift_le]
  exact hmk

/-- Having a closed discrete subset of cardinality at least `𝔠` is invariant under
homeomorphism. -/
theorem exists_closed_discrete_continuum_le_iff (e : X ≃ₜ Y) :
    (∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) ↔
      ∃ s : Set Y, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s :=
  ⟨exists_closed_discrete_continuum_le_of e, exists_closed_discrete_continuum_le_of e.symm⟩

end Homeomorph

end TopologyByExample
