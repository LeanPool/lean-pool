/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.HurewiczBasic
public import LeanPool.TopologyByExample.Theorems.Morita.HurewiczScheme

/-!
# A Hurewicz-type theorem for complete metric spaces

A complete metric space which is not σ-locally compact (not a countable union of closed
locally compact subspaces) contains a closed copy of the Baire space `ℕ → ℕ`
(`TopologyByExample.Morita.exists_isClosedEmbedding_baire_of_not_isSigmaLocallyCompact`).

The proof, our own reconstruction of the classical argument (a Hurewicz-type dichotomy), splits
`X` into the open set `lcRegion X` of points having a σ-locally compact closed ball around them,
which is itself σ-locally compact (`TopologyByExample.Morita.sigmaLC_lcRegion`, via
paracompactness of metric spaces), and its complement `K`. If `K` is empty, `X` is σ-locally
compact. Otherwise `K` is a nonempty closed nowhere locally compact set
(`TopologyByExample.Morita.not_isCompact_inter_closedBall`), and a Cantor scheme in `K`
(`TopologyByExample.Morita.HurewiczScheme.exists_isClosedEmbedding`) gives the embedding.

No source for this argument was read; the theorem is in the spirit of Hurewicz's classical
theorem that a Polish space which is not `σ`-compact contains a closed copy of the irrationals.
This file is part of the infrastructure for Morita's implication M(b) ⇒ M(c)
(`TopologyByExample.OpenProblems.Solutions.Morita.BImpliesC`), which yields M(c) (catalogue
problem TBE-OP-0066) from the proof of M(b) in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`. Not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology Metric

namespace TopologyByExample.Morita

/-- **Hurewicz-type theorem.** A complete metric space that is not σ-locally compact contains a
closed copy of the Baire space. -/
theorem exists_isClosedEmbedding_baire_of_not_isSigmaLocallyCompact
    {X : Type*} [MetricSpace X] [CompleteSpace X] (h : ¬ IsSigmaLocallyCompact X) :
    ∃ e : (ℕ → ℕ) → X, IsClosedEmbedding e := by
  rcases ((lcRegion X)ᶜ).eq_empty_or_nonempty with hK | ⟨x₀, hx₀⟩
  · rw [compl_empty_iff] at hK
    exact absurd (isSigmaLocallyCompact_iff.2 (hK ▸ sigmaLC_lcRegion)) h
  · exact HurewiczScheme.exists_isClosedEmbedding isOpen_lcRegion.isClosed_compl
      (fun x hx r hr => not_isCompact_inter_closedBall hx hr) hx₀

/-- Equivalently: a complete metric space with no closed copy of the Baire space is
σ-locally compact. -/
theorem isSigmaLocallyCompact_of_forall_not_isClosedEmbedding
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : ∀ e : (ℕ → ℕ) → X, ¬ IsClosedEmbedding e) : IsSigmaLocallyCompact X := by
  by_contra h'
  obtain ⟨e, he⟩ := exists_isClosedEmbedding_baire_of_not_isSigmaLocallyCompact h'
  exact h e he

end TopologyByExample.Morita
