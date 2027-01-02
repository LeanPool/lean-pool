/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Wigner.PacketGrid
public import LeanPool.C19Wigner.Negativity
public import LeanPool.C19Wigner.Overlap
public import LeanPool.C19Wigner.HudsonComparison
meta import LeanPoolLinters.Challenge

/-! # Wigner transport and interference on a cubic lattice -/

challenge_pair

open C19Wigner C19SpeedLimit LeanDirac Complex ComplexConjugate Filter
open scoped Topology RCLike

/-- The exact one-tick Wigner update uses only the current phase-space readout. -/
public theorem problem_wigner_closed_native_tick :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) (h : ℝ) (a : PacketMode L → ℂ) (n : ℕ) (j : Fin 2) (x k
      : Site L),
    wigner L (modeAt h (packetRates L) a (n + 1)) j x k =
      ∑ q, torusChar L (q + q) x *
        (beat L h k q * recoverBeat L (wigner L (modeAt h (packetRates L) a n) j) k q) :=
  C19Wigner.wigner_closed_native_tick

/-- A fixed finite band converges uniformly on bounded slow-time intervals at actual lattice
ticks. -/
public theorem problem_native_wigner_packet_converges :
    ∀ {ι : Type*} [Fintype ι] {h : ℝ} (_ : StableBand h) (p : ι → IntegerMode) (a : ι → ℂ) (T
      : ℝ) {η : ℝ} (_ : 0 < η),
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L →
      ∀ (j : Fin 2) (x k : Site L) (τ : ℝ), 0 ≤ τ → τ ≤ T →
        ‖wigner L (modeAt h (packetRates L) (gridPacket L p a)
            (atTick h (gridSpacing L) τ)) j x k -
          phasePacket a (fun i l => channel L x k (gridLabel L (p i)) (gridLabel L (p l)))
            (fun i => limitRate h (realMode (p i))) τ‖ < η :=
  C19Wigner.native_wigner_packet_converges

/-- An alias-free channel is compared with the translated packet sampled in real coordinates. -/
public theorem problem_native_wigner_sampled_shear :
    ∀ {ι : Type*} [Fintype ι] (L : ℕ) [NeZero L] (ho : Odd L) {h : ℝ} (_ : StableBand h) (p :
      ι → IntegerMode) (a : ι → ℂ) (j : Fin 2) (x s : IntegerMode) (_ : ∀ i l d, |p i d + p l
      d - s d| < (L : ℤ)) {τ T : ℝ} (_ : 0 ≤ τ) (_ : τ ≤ T),
    ‖wigner L (modeAt h (packetRates L) (gridPacket L p a) (atTick h (gridSpacing L) τ))
        j (gridLabel L x) (halve L ho (gridLabel L s)) -
      (∑ i, ∑ l, continuumChannel (p i) (p l) s
        (fun d => gridSpacing L * realMode x d + τ * kineticCoefficient h * realMode s d) *
          (a i * star (a l)))‖ ≤
      T * bandError a (fun i => scaledRate h (gridSpacing L) (realMode (p i)))
          (fun i => limitRate h (realMode (p i))) +
        (h * gridSpacing L ^ 2) * bandTimeWeight a (fun i => limitRate h (realMode (p i))) :=
  C19Wigner.native_wigner_sampled_shear

/-- The normalized Wigner overlap equals the squared spatial overlap of the two matter-wave
components. -/
public theorem problem_phaseSpaceInner_wigner_spatial :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) (a b : PacketMode L → ℂ) (j : Fin 2),
    phaseSpaceInner L (wigner L a j) (wigner L b j) =
      normSq ⟪synthesis L a j, synthesis L b j⟫ₙ_[ℂ] :=
  C19Wigner.phaseSpaceInner_wigner_spatial

/-- Conjugating the beat phase gives a two-sided inverse on synthesized readouts. -/
public theorem problem_phaseSpace_reversal :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) {h : ℝ} (_ : StableBand h) (B : Site L → Site L → ℂ),
    phaseSpaceStep L (fun k q => conj (beat L h k q))
        (phaseSpaceStep L (beat L h) (synthBeat L B)) = synthBeat L B ∧
      phaseSpaceStep L (beat L h)
        (phaseSpaceStep L (fun k q => conj (beat L h k q)) (synthBeat L B)) = synthBeat L B :=
  C19Wigner.phaseSpace_reversal

/-- The squared overlap is conserved during the native tick evolution. -/
public theorem problem_native_wigner_overlap_conserved :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) {h : ℝ} (_ : StableBand h) (a b : PacketMode L → ℂ) (n
      : ℕ) (j : Fin 2),
    phaseSpaceInner L (wigner L (modeAt h (packetRates L) a n) j)
        (wigner L (modeAt h (packetRates L) b n) j) =
      normSq (modalInner L a b j) :=
  C19Wigner.native_wigner_overlap_conserved

/-- Two occupied modes force strictly negative Wigner values at every tick while both
marginals are nonnegative. -/
public theorem problem_native_two_mode_negativity :
    ∀ (L : ℕ) [NeZero L] (ho : Odd L) {h : ℝ} (_ : StableBand h) (p r : Site L) (_ : p ≠ r)
      (u v : ℂ) (_ : u ≠ 0) (_ : v ≠ 0) (n : ℕ) (j : Fin 2),
    let e := modeAt h (packetRates L) (twoMode L p r u v) n
    let k := halve L ho (p+r)
    (∑ x, wigner L e j x k) = 0 ∧
    (∃ x, (wigner L e j x k).re ≤ -(‖u‖ * ‖v‖) / 2 ∧ (wigner L e j x k).re < 0) ∧
    (∀ x, 0 ≤ (∑ k, wigner L e j x k).re) ∧
      (∀ k, 0 ≤ (∑ x, wigner L e j x k).re) :=
  C19Wigner.native_two_mode_negativity

open scoped ComplexOrder

public theorem problem_native_wigner_eq_hudson :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) (a : PacketMode L → ℂ)
      (j : Fin 2) (x k : Site L),
    DiscreteHudson.wigner (synthesis L a j) (k, x) = wigner L a j x k :=
  _root_.C19Wigner.native_wigner_eq_hudson

public theorem problem_native_wigner_nonneg_iff_stabilizer :
    ∀ (L : ℕ) [NeZero L] (_ : Odd L) (a : PacketMode L → ℂ) (j : Fin 2),
    (∀ x k, 0 ≤ wigner L a j x k) ↔
      DiscreteHudson.IsStabilizerState (synthesis L a j) :=
  _root_.C19Wigner.native_wigner_nonneg_iff_stabilizer

public theorem problem_period_three_nonstabilizer :
    ∀ {h : ℝ} (_ : StableBand h),
    ∃ a : PacketMode 3 → ℂ, ∀ n : ℕ,
      ¬ DiscreteHudson.IsStabilizerState
        (synthesis 3 (modeAt h (packetRates 3) a n) 0) :=
  _root_.C19Wigner.period_three_nonstabilizer
