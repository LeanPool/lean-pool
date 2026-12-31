/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.NativeTick

/-! # Exact inversion and closure of the Wigner update -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

/-- Recover a spatial beat coefficient by Fourier averaging the Wigner readout. -/
def recoverBeat (W : Site L → Site L → ℂ) (k q : Site L) : ℂ :=
  (∑ x, conj (torusChar L (q + q) x) * W x k) / Fintype.card (Site L)

/-- Fourier extraction truly recovers every native coherence. This excludes
aliasing between relative labels when the side length is odd. -/
theorem recoverBeat_synthBeat (ho : Odd L) (B : Site L → Site L → ℂ) (k q : Site L) :
    recoverBeat L (synthBeat L B) k q = B k q := by
  classical
  unfold recoverBeat synthBeat
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (r x : Site L) :
      conj (torusChar L (q + q) x) * (torusChar L (r + r) x * B k r) =
        torusChar L ((r + r) - (q + q)) x * B k r := by
    rw [character_sub_label]
    ring
  simp_rw [he, ← Finset.sum_mul, character_sum, sub_eq_zero,
    (doubling_injective L ho).eq_iff, ite_mul, zero_mul]
  have hN : (Fintype.card (Site L) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_ite_eq']
  rw [mul_comm]
  exact mul_div_cancel_right₀ _ hN

theorem recoverBeat_wigner (ho : Odd L) (a : PacketMode L → ℂ) (j : Fin 2) (k q : Site L) :
    recoverBeat L (wigner L a j) k q = coherence L a j k q :=
  recoverBeat_synthBeat L ho (coherence L a j) k q

/-- Advancement at any fixed multiplier, acting on the site readout alone. -/
def phaseSpaceStep (weight : Site L → Site L → ℂ) (W : Site L → Site L → ℂ) :
    Site L → Site L → ℂ :=
  synthBeat L (fun k q => weight k q * recoverBeat L W k q)

/-- The exact one-tick rule for native positive-frequency packet data acts on its
Wigner readout: invert in position, multiply each beat by its native phase, and reconstruct. -/
theorem wigner_closed_native_tick (ho : Odd L) (h : ℝ) (a : PacketMode L → ℂ)
    (n : ℕ) (j : Fin 2) (x k : Site L) :
    wigner L (modeAt h (packetRates L) a (n + 1)) j x k =
      ∑ q, torusChar L (q + q) x *
        (beat L h k q * recoverBeat L (wigner L (modeAt h (packetRates L) a n) j) k q) := by
  change _ = phaseSpaceStep L (beat L h)
    (wigner L (modeAt h (packetRates L) a n) j) x k
  simp only [phaseSpaceStep, synthBeat, recoverBeat_wigner L ho]
  exact wigner_native_tick L h a n j x k

end
end C19Wigner
