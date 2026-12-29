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

/-- Synthesize the site readout of a general array of spectral coherences. -/
def synthBeat (B : Site L → Site L → ℂ) (x k : Site L) : ℂ :=
  ∑ q, torusChar L (q + q) x * B k q

omit [NeZero L] in
theorem doubling_injective (ho : Odd L) : Function.Injective (fun q : Site L => q + q) :=
  Function.LeftInverse.injective (halve_double L ho)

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

/-- The exact one-tick rule acts on Wigner data alone: invert in position,
multiply each beat by its native phase, and reconstruct. -/
theorem wigner_closed_native_tick (ho : Odd L) (h : ℝ) (a : PacketMode L → ℂ)
    (n : ℕ) (j : Fin 2) (x k : Site L) :
    wigner L (modeAt h (packetRates L) a (n + 1)) j x k =
      ∑ q, torusChar L (q + q) x *
        (beat L h k q * recoverBeat L (wigner L (modeAt h (packetRates L) a n) j) k q) := by
  simp_rw [recoverBeat_wigner L ho]
  exact wigner_native_tick L h a n j x k

private theorem character_both_neg (k x : Site L) :
    torusChar L (-k) (-x) = torusChar L k x := by
  simp [torusChar]

private theorem kernel_character (k q x y : Site L) :
    torusChar L (k + k) y * torusChar L (q + q) x =
      torusChar L (k + q) (x + y) * conj (torusChar L (k - q) (x - y)) := by
  have ha : k + q + (k - q) = k + k := by abel
  have hb : k + q + -(k - q) = q + q := by abel
  calc
    _ = (torusChar L (k + q) y * torusChar L (k - q) y) *
        (torusChar L (k + q) x * torusChar L (-(k - q)) x) := by
      rw [← character_add_label, ← character_add_label, ha, hb]
    _ = _ := by
      rw [character_conj_label, sub_eq_add_neg x y, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul, character_both_neg]
      ring

/-- The inverse momentum Fourier transform of Wigner data yields the literal
two-point matter kernel at the specified site midpoint. -/
theorem wigner_site_kernel (ho : Odd L) (a : PacketMode L → ℂ)
    (j : Fin 2) (x y : Site L) :
    ∑ k, torusChar L (k + k) y * wigner L a j x k =
      synthesis L a j (x + y) * conj (synthesis L a j (x - y)) := by
  unfold wigner coherence
  simp_rw [Finset.mul_sum]
  let f (p : Site L × Site L) :=
    (torusChar L p.1 (x + y) * a (p.1,j)) * conj (torusChar L p.2 (x - y) * a (p.2,j))
  let g (p : Site L × Site L) := torusChar L (p.1 + p.1) y *
    (torusChar L (p.2 + p.2) x * (a (p.1 + p.2,j) * conj (a (p.1 - p.2,j))))
  change (∑ k, ∑ q, g (k,q)) = _
  rw [← Fintype.sum_prod_type g]
  have hh : (∑ p, g p) = ∑ p, f p := by
    refine Fintype.sum_equiv (endpoints L ho) _ _ (fun p => ?_)
    change g p = (torusChar L (p.1 + p.2) (x + y) * a (p.1 + p.2,j)) *
      conj (torusChar L (p.1 - p.2) (x - y) * a (p.1 - p.2,j))
    unfold g
    rw [← mul_assoc, kernel_character L, map_mul]
    ring
  rw [hh, Fintype.sum_prod_type]
  unfold f synthesis
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]

end
end C19Wigner
