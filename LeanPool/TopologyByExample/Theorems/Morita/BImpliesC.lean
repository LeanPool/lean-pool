/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Reduction
public import LeanPool.TopologyByExample.Theorems.Morita.Hurewicz
public import LeanPool.TopologyByExample.Theorems.Morita.MichaelType

/-!
# Morita's conjecture M(b) implies M(c)

Morita's conjecture M(b) says that a normal `T₁` space `X` is metrizable whenever `X × Y` is
normal for every normal `T₁` space `Y` whose products with all metrizable spaces are normal; his
conjecture M(c) says that a normal `T₁` space `X` is metrizable and `σ`-locally compact whenever
`X × Y` is normal for every normal `T₁` countably paracompact space `Y`. This file proves, with no
hypotheses, that the statement `OpenProblems.SetTheoreticFlagship.MoritaConjectureB` implies the
statement `OpenProblems.SetTheoreticFlagship.MoritaConjectureC`
(`TopologyByExample.Morita.moritaConjectureC_of_moritaConjectureB`).

It discharges the two hypotheses of
`TopologyByExample.Morita.moritaConjectureC_of_moritaConjectureB_of_hyps`
(`TopologyByExample.OpenProblems.Solutions.Morita.Reduction`): `MichaelTypeHyp` by the generalised
Michael line of `TopologyByExample.OpenProblems.Solutions.Morita.MichaelType`, and `HurewiczHyp`
by the Hurewicz-type theorem of `TopologyByExample.OpenProblems.Solutions.Morita.Hurewicz`.

## Main results

* `TopologyByExample.Morita.michaelTypeHyp`: the hypothesis `MichaelTypeHyp` holds.
* `TopologyByExample.Morita.hurewiczHyp`: the hypothesis `HurewiczHyp` holds.
* `TopologyByExample.Morita.moritaConjectureC_of_moritaConjectureB`: M(b) implies M(c).

## Status and sources

This file does not prove M(b) itself. M(b) (catalogue problem TBE-OP-0042) is proved in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`, following Chiba, Przymusiński
and Rudin (1986) and Balogh (2001), and combined there with this implication to give M(c)
(TBE-OP-0066).

M. E. Rudin (*Some conjectures*, in Open Problems in Topology, 1990, Ch. 10, p. 189; read)
reports that Morita proved that M(c) follows from M(b). Morita's paper was not read, and the
argument formalized here is our own reconstruction, through a generalised Michael line and a
Hurewicz-type closed embedding of the Baire space; it may well differ from Morita's. Kurosaki's
exposition of Balogh's technique for constructing spaces was also read; it does not treat this
implication. The papers of Chiba, Przymusiński and Rudin (1986) and of Balogh (2001), on M(b)
itself, were read later for the proof of M(b); this file does not use them. Not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.Morita

/-- The generalised Michael line witnesses `MichaelTypeHyp`. -/
theorem michaelTypeHyp : MichaelTypeHyp := by
  intro M _ A hA
  exact ⟨MichaelType M A, inferInstance, MichaelType.normalSpace A, MichaelType.t1Space,
    MichaelType.countablyParacompactSpace A, MichaelType.not_normalSpace_prod A hA⟩

/-- The Hurewicz-type theorem witnesses `HurewiczHyp`. -/
theorem hurewiczHyp : HurewiczHyp := fun _ _ _ h ↦
  exists_isClosedEmbedding_baire_of_not_isSigmaLocallyCompact h

/-- Morita's conjecture M(b) implies his conjecture M(c). This does not prove either
conjecture. -/
theorem moritaConjectureC_of_moritaConjectureB
    (hB : OpenProblems.SetTheoreticFlagship.MoritaConjectureB) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureC :=
  moritaConjectureC_of_moritaConjectureB_of_hyps michaelTypeHyp hurewiczHyp hB

end TopologyByExample.Morita
