/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot

/-! # Theorem 1.1 and the zero-area statement, CONDITIONAL on the cited theorems -/

@[expose] public section

open Set Filter Topology

namespace MLC

/-- `M` is locally connected at `c`, as defined in Section 3. -/
def LCAt (c : M) : Prop := ∀ U ∈ 𝓝 c, ∃ V ∈ 𝓝 c, V ⊆ U ∧ IsConnected V

theorem locallyConnected_of_forall (h : ∀ c, LCAt c) : LocallyConnectedSpace M := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro c U hU
  obtain ⟨V, hV, hVU, hc⟩ := h c U hU
  exact ⟨V, hV, hc.isPreconnected, hVU⟩

end MLC
