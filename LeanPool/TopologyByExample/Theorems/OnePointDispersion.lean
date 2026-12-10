/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Dispersion at infinity in a one-point compactification

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology
open scoped OnePoint

namespace TopologyByExample

/-- A connected one-point compactification of a totally disconnected space has a dispersion
point at infinity. -/
theorem hasDispersionPoint_onePoint {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace (OnePoint X)] [TotallyDisconnectedSpace X] :
    HasDispersionPoint (OnePoint X) :=
  { ‹PreconnectedSpace (OnePoint X)› with exists_point := ⟨∞, by
      rw [OnePoint.compl_infty]
      exact OnePoint.isOpenEmbedding_coe.isEmbedding.isTotallyDisconnected_range.mpr
        inferInstance⟩ }

end TopologyByExample
