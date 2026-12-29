/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Readout
public import LeanPool.C19QuantumSpeedLimit.Band

/-! # Exact free Wigner evolution at the native centered tick -/

@[expose] public section

open C19Core.CoarseGraining LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

noncomputable section

variable (L : ℕ) [NeZero L]

/-- The committed-step root of one native momentum mode. -/
def root (h : ℝ) (k : Site L) : ℂ := harmonicPhaseStep h (modalRate L k)

/-- The Wigner beat multiplier, fixed by the two actual native eigenphases. -/
def beat (h : ℝ) (k q : Site L) : ℂ := root L h (k + q) * conj (root L h (k - q))

/-- The two-point spectral readout of one native layer. -/
def beatAt (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) (j : Fin 2) (k q : Site L) : ℂ :=
  coherence L (modeAt h (packetRates L) a n) j k q

omit [NeZero L] in
theorem mode_next (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) (k : Site L) (j : Fin 2) :
    modeAt h (packetRates L) a (n + 1) (k,j) =
      root L h k * modeAt h (packetRates L) a n (k,j) := by
  unfold modeAt root packetRates
  rw [pow_succ']
  ring

omit [NeZero L] in
/-- In mean-momentum Fourier coordinates, every Wigner beat evolves independently. -/
theorem beat_native_tick (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) (j : Fin 2) (k q : Site L) :
    beatAt L h a (n + 1) j k q = beat L h k q * beatAt L h a n j k q := by
  unfold beatAt coherence beat
  rw [mode_next L, mode_next L, map_mul]
  ring

omit [NeZero L] in
theorem root_eq_exp {h : ℝ} (hs : StableBand h) (k : Site L) :
    root L h k = Complex.exp ((tickAngle h (modalRate L k) : ℂ) * I) := by
  unfold root
  exact core_root_eq_exp hs.1.le ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L k))
    (stable_packet_modes L hs (k, 0))

omit [NeZero L] in
/-- The free Wigner shift is the difference of the two native phase angles. -/
theorem beat_eq_exp {h : ℝ} (hs : StableBand h) (k q : Site L) :
    beat L h k q = Complex.exp
      (((tickAngle h (modalRate L (k + q)) - tickAngle h (modalRate L (k - q)) : ℝ) : ℂ) * I) := by
  unfold beat
  rw [root_eq_exp L hs, root_eq_exp L hs, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

omit [NeZero L] in
theorem beat_norm_one {h : ℝ} (hs : StableBand h) (k q : Site L) :
    ‖beat L h k q‖ = 1 := by
  rw [beat_eq_exp L hs, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp

/-- The spatial Wigner readout at the next tick is the inverse beat synthesis
of the current coefficients advanced by the actual C19 multipliers. -/
theorem wigner_native_tick (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ)
    (j : Fin 2) (x k : Site L) :
    wigner L (modeAt h (packetRates L) a (n + 1)) j x k =
      ∑ q, torusChar L (q + q) x * (beat L h k q * beatAt L h a n j k q) := by
  unfold wigner synthBeat
  exact Finset.sum_congr rfl fun q _ =>
    congrArg (torusChar L (q + q) x * ·) (beat_native_tick L h a n j k q)

/-- Both Wigner marginals and the full action-derived first variation apply
to the same finite periodic packet and the same stable centered step. -/
theorem native_wigner_packet (ho : Odd L) {h : ℝ} (hs : StableBand h)
    (a : PacketMode L → ℂ) (n : ℕ) (x : Site L) :
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a n) ε))
      (stateOfLayer (packetLine (packet L h a (n + 1)) ε))
    (∀ j : Fin 2, HasDerivAt (fun ε => (next ε).psi x j.succ) (packet L h a (n + 2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) ∧
    (∀ j : Fin 2, ∑ k, wigner L (modeAt h (packetRates L) a (n + 2)) j x k =
      (normSq (packet L h a (n + 2) j x) : ℂ)) ∧
    (∀ (j : Fin 2) (k : Site L), ∑ y, wigner L (modeAt h (packetRates L) a (n + 2)) j y k =
      (Fintype.card (Site L) : ℂ) * normSq (a (k,j))) := by
  obtain ⟨hψ, hχ⟩ := packet_native_step L h a n (stable_packet_modes L hs) x
  refine ⟨hψ, hχ, fun j => wigner_position_marginal L ho _ j x, fun j k => ?_⟩
  rw [wigner_momentum_marginal L ho,
    mode_weight_conserved h (packetRates L) a (n + 2) (k,j)
      ((by norm_num : (0 : ℝ) ≤ 361).trans (modalRate_lower L k)) (stable_packet_modes L hs (k,j))]

end
end C19Wigner
