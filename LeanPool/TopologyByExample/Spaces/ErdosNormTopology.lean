/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CompleteErdos
public import LeanPool.TopologyByExample.Theorems.HilbertNormGraph

/-!
# Recovering norm convergence from coordinates and norms in ℓ²

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace TopologyByExample.CompleteErdos

/-- In real ℓ², coordinate convergence and convergence of norms imply norm convergence. -/
theorem tendsto_of_coordinates_and_norm {ι : Type*} {l : Filter ι}
    (u : ι → Ambient) (x : Ambient)
    (h : ∀ i, Tendsto (fun n ↦ u n i) l (𝓝 (x i)))
    (hn : Tendsto (fun n ↦ ‖u n‖) l (𝓝 ‖x‖)) : Tendsto u l (𝓝 x) :=
  HilbertNormGraph.tendsto_of_coordinates_norm h hn

end TopologyByExample.CompleteErdos
