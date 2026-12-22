/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Directions

/-! Sharp total spin variance for finite packet windows. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open C19Heisenberg

variable (p : Packet) (G : SpinField)

theorem sharp_sum (hn : 0 < intensity p.s G) :
    1/2 ≤ sigma p G 0 ^ 2 + sigma p G 1 ^ 2 + sigma p G 2 ^ 2 := by
  simp only [← var_window p G hn]
  exact total_bound p.s G (by rwa [power_window])

theorem both_attain_sum (i : Fin 2) :
    let H := restPacket p (basis i)
    sigma p H 0 ^ 2 + sigma p H 1 ^ 2 + sigma p H 2 ^ 2 = 1/2 := by
  obtain ⟨_, ha, hb, hc, _⟩ := both_spins p i
  dsimp only
  rw [ha, hb, hc]
  norm_num

end C19Pauli
