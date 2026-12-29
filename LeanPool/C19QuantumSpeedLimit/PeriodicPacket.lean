/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.PeriodicUpdate

/-! # Native, norm-preserving periodic packet histories -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining LeanDirac Complex
open scoped RCLike

noncomputable section

private theorem char_conj_reverse (k : LatticeMomentum) (d : C19Neighbor) :
    star (c19Character k d) = c19Character k (c19Reverse d) := by
  unfold c19Character
  have hphase : c19PhaseAngle k (c19Reverse d) = -c19PhaseAngle k d := by
    unfold c19PhaseAngle
    simp [c19_reverse_coord, ← Finset.sum_neg_distrib]
  rw [hphase, ← starRingEnd_apply, ← Complex.exp_conj]
  congr 1
  simp

/-- The real bond symbol equals the exact force multiplier on a character.
The imaginary terms cancel in reverse-bond pairs, as in LeanDirac's
FinitePeriodicTangent. -/
theorem c19_difference_symbol (k : LatticeMomentum) :
    (c19TransportSymbol k : ℂ) =
      ∑ d : C19Neighbor, (2 * (c19Weight d : ℂ)) * (1 - c19Character k d) := by
  have hunit (d : C19Neighbor) : normSq (c19Character k d) = 1 := by
    rw [Complex.normSq_eq_norm_sq, c19Character, Complex.norm_exp]
    simp
  have hnorm (d : C19Neighbor) :
      (normSq (1 - c19Character k d) : ℂ) =
        (1 - c19Character k d) + (1 - star (c19Character k d)) := by
    have hd := hunit d
    apply Complex.ext <;> simp [Complex.normSq] at hd ⊢
    nlinarith
  have hpairs :
      ∑ d : C19Neighbor, (c19Weight d : ℂ) * (1 - star (c19Character k d)) =
        ∑ d : C19Neighbor, (c19Weight d : ℂ) * (1 - c19Character k d) := by
    let rev : C19Neighbor ≃ C19Neighbor := ⟨c19Reverse, c19Reverse,
      c19_reverse_involutive, c19_reverse_involutive⟩
    apply Fintype.sum_equiv rev
    intro d
    change _ = (c19Weight (c19Reverse d) : ℂ) * (1 - c19Character k (c19Reverse d))
    rw [c19_reverse_weight, char_conj_reverse]
  unfold c19TransportSymbol
  push_cast
  simp_rw [hnorm, mul_add, mul_assoc]
  rw [Finset.sum_add_distrib, hpairs, ← Finset.mul_sum, two_mul]

variable (L : ℕ) [NeZero L]

/-- The literal periodic C19 difference diagonalizes the native synthesis. -/
theorem synthesis_stencil (a : PeriodicCubicSite L × Fin 2 → ℂ)
    (j : Fin 2) (x : PeriodicCubicSite L) :
    spectralRulerForce (periodicC19Geometry L) (synthesis L a j) x =
      ∑ k, torusChar L k x * (-(c19TransportSymbol (momentum L k) : ℂ) * a (k,j)) := by
  unfold spectralRulerForce synthesis
  simp only [periodicC19Geometry, torusChar_neighbor, Complex.real_smul,
    ← Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [c19_difference_symbol, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- A spatial Fourier index paired with a transverse matter polarization. -/
abbrev PacketMode (L : ℕ) := PeriodicCubicSite L × Fin 2

/-- The squared centered phase rate for each polarized Fourier mode. -/
def packetRates : PacketMode L → ℝ := fun k => modalRate L k.1

/-- Selected positive-frequency data on every committed layer. -/
def packet (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) : Fin 2 → PeriodicCubicSite L → ℂ :=
  synthesis L (modeAt h (packetRates L) a n)

theorem packet_recurrence (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ)
    (hs : ∀ k, h ^ 2 * packetRates L k ≤ 4) (j : Fin 2) (x : PeriodicCubicSite L) :
    packet L h a (n+2) j x =
      scalarCenteredStep h (packet L h a n j x) (packet L h a (n+1) j x)
        (transverseForce (periodicC19Geometry L) (packet L h a (n+1) j) x) := by
  unfold scalarCenteredStep transverseForce packet
  rw [synthesis_stencil]
  unfold synthesis
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mode_recurrence h (packetRates L) a n (k,j)
    (by change 0 ≤ modalRate L k; linarith [modalRate_lower L k]) (hs (k,j))]
  unfold packetRates modalRate
  push_cast
  ring

/-- Both components of the periodic packet and the regulator derivative
are governed by the first variation of the native centered map. -/
theorem packet_native_step (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ)
    (hs : ∀ k, h ^ 2 * packetRates L k ≤ 4) (x : PeriodicCubicSite L) :
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a n) ε))
      (stateOfLayer (packetLine (packet L h a (n+1)) ε))
    (∀ j : Fin 2, HasDerivAt (fun ε => (next ε).psi x j.succ) (packet L h a (n+2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) := by
  obtain ⟨hψ,hχ⟩ := transverse_native_step (periodicC19Geometry L) h
    (packet L h a n) (packet L h a (n+1)) x
  exact ⟨fun j => (packet_recurrence L h a n hs j x).symm ▸ hψ j, hχ⟩

/-- The sum of the two spatially averaged component overlaps. -/
def nativeOverlap (a b : Fin 2 → PeriodicCubicSite L → ℂ) : ℂ :=
  ∑ j, ⟪a j, b j⟫ₙ_[ℂ]

theorem packet_native_overlap (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) :
    nativeOverlap L (packet L h a 0) (packet L h a n) =
      tickOverlap h (packetRates L) a n := by
  unfold nativeOverlap packet tickOverlap
  simp_rw [synthesis_parseval, show modeAt h (packetRates L) a 0 = a by funext k; simp [modeAt]]
  rw [Fintype.sum_prod_type_right]

/-- Every normalized periodic packet obeys the orthogonalization speed limit
with its native spatial overlap and modal phase variance. -/
theorem periodic_mandelstam_tamm (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ)
    (hh : 0 < h) (hs : ∀ k, h ^ 2 * packetRates L k ≤ 4)
    (hn : ∑ k, normSq (a k) = 1)
    (hz : nativeOverlap L (packet L h a 0) (packet L h a n) = 0) :
    Real.pi / 2 ≤ ((n : ℝ) * h) *
      Real.sqrt (variance (fun k => normSq (a k)) (fun k => frequency h (packetRates L k))) := by
  rw [packet_native_overlap] at hz
  exact centered_mandelstam_tamm _ _ _ _ hh (fun k => by
    have hk := modalRate_lower L k.1
    change 0 ≤ modalRate L k.1
    linarith) hs hn hz

end

end C19SpeedLimit
