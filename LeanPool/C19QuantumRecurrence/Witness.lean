/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Dephasing

/-! # Joint nonzero, freely evolving infinite-lattice witness -/

@[expose] public section

open Ehrenfest Filter
open scoped Topology

namespace C19Recurrence

/-- At a specific stable native timestep the same initial packet has positive
mass, follows the exact transverse centered recurrence, and loses overlap. -/
theorem native_infinite_dephasing_witness :
    ∃ (h : ℝ) (F : Spectrum), StableStep h ∧
      0 < mass (packetAt h F 0) ∧
      (∀ n s, packetAt h F (n + 2) s =
        transverseStep h (packetAt h F n) (packetAt h F (n + 1)) s) ∧
      Tendsto (infiniteOverlap h F) atTop (𝓝 0) := by
  have hs : StableStep (1 / 25) := step_stable_small (1 / 25) (by norm_num) le_rfl
  exact ⟨1 / 25, dephasingSpectrum hs, hs, infinite_packet_mass_positive hs,
    fun n s => packet_recurrence (1 / 25) (dephasingSpectrum hs) hs n s,
    infinite_overlap_tendsto_zero hs⟩

end C19Recurrence
