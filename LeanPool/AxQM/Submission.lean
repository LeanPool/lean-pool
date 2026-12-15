/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AxQM.NC.Ch12.Theorem1
public import LeanPool.AxQM.NC.Ch12.Theorem6
public import LeanPool.AxQM.NC.Ch12.Theorem8
public import LeanPool.AxQM.NC.Ch9.Theorem4
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_isGreatest_norm_overlap_purification.{u_1} :
    ∀ {S : AxQM.QSystem.{u_1}} (ρ σ : AxQM.State S),
      IsGreatest
        {r : ℝ |
          ∃ (ψ : AxQM.PureState (S.compose S)) (φ : AxQM.PureState (S.compose S)),
            ψ.toState.reducedLeft = ρ ∧ φ.toState.reducedLeft = σ ∧ r = ‖ψ.overlap φ‖}
        (ρ.fidelity σ) :=
  _root_.AxQM.State.isGreatest_norm_overlap_purification

public theorem problem_holevo_bound.{u_1, u_2} :
    ∀ {Q : AxQM.QSystem.{u_2}} {r : ℕ} [NeZero r] {κ : Type u_1} [Fintype κ]
      (p : κ → ℝ) (hp : ∀ (x : κ), 0 ≤ p x) (hsum : ∑ x : κ, p x = 1) (ρ : κ → AxQM.State Q)
      (m : AxQM.Measurement (Fin r) Q),
      (Real.mutualInfo.{u_1, 0} (ι := κ) (κ := Fin r) fun (xy : κ × Fin r) ↦
          p xy.1 * m.bornProb (ρ xy.1) xy.2) ≤
        (AxQM.State.mix p hp hsum ρ).vonNeumannEntropy -
          ∑ x : κ, p x * (ρ x).vonNeumannEntropy :=
  _root_.AxQM.holevo_bound

public theorem problem_reliablyCompressible_iff_vonNeumannEntropy_lt.{u_1} :
    ∀ {S : AxQM.QSystem.{u_1}} (ρ : AxQM.State S) {R : ℝ},
      0 ≤ R →
        R * Real.log 2 ≠ ρ.vonNeumannEntropy →
          (ρ.ReliablyCompressible R ↔ ρ.vonNeumannEntropy < R * Real.log 2) :=
  _root_.AxQM.State.reliablyCompressible_iff_vonNeumannEntropy_lt

public theorem problem_channelHolevoChi_eq_productStateCapacity.{u_1} :
    ∀ {S : AxQM.QSystem.{u_1}} [Nonempty.{u_1 + 1} (AxQM.State S)]
      (E : AxQM.State S → AxQM.State S),
      AxQM.channelHolevoChi E = AxQM.productStateCapacity E :=
  _root_.AxQM.channelHolevoChi_eq_productStateCapacity
