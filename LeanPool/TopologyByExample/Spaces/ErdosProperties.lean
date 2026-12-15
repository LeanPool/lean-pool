/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ErdosClopen
public import LeanPool.TopologyByExample.Spaces.ErdosCardinality

/-!
# Chart properties of Erdős space

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology
namespace TopologyByExample.ErdosSpace

/-- Erdős space has no isolated point. -/
theorem not_hasIsolatedPoint : ¬HasIsolatedPoint ErdosSpace := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_isOpen_singleton
  exact not_isOpen_singleton x hx

/-- Erdős space fails to be of second category. -/
theorem not_secondCategory : ¬¬IsMeagre (univ : Set ErdosSpace) :=
  not_not_intro isMeagre_univ

end TopologyByExample.ErdosSpace
