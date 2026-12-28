/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingSlowWindow
public import LeanPool.SchrodingerPoissonConvergence.SlowLimitReadout

/-! # Uniform native error on a prescribed slow-time interval -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Quantitative conditional convergence to the exact-phase standing
    comparison, on the whole fixed slow horizon `T`. The premises are
    reference preparation and spatial defect bounds only. No future native
    error bounds are assumed. With `eps = delta²` the scaled error is
    `O(delta)` and the reference amplitude can remain fixed. -/
theorem standing_live_scaled_rate (h delta : ℝ) (z w : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (hw : ‖w‖ = 1) (hh : 0 < h) (hhStep : h ≤ 1 / 32) (hd : 0 < delta) (hd₁ : delta ≤ 1)
    (hhd : h ≤ delta ^ 2) (hzPhase : 1 / 2 ≤ z.re) (hzGap : 4 * h ≤ |z.im|)
    (p c : Profile CubicSite) (N : ℕ) {C D A T : ℝ}
    (hC : 0 < C) (hD : D ≤ C * delta ^ 9) (hA : 1 ≤ A) (hAC : A ^ 2 / 2 ≤ C)
    (hwindow : (N : ℝ) * (h * delta ^ 4) ≤ T)
    (hsmall : C * delta ^ 5 * Real.exp (standingWorkRate A * T) ≤ delta ^ 4 / 2000000)
    (hp : SpatialBound 3 p (delta ^ 2 / 4864)) (hp₂ : SpatialBound 2 p 1)
    (hc : ∀ i, ‖c i - 19‖ ≤ delta ^ 4 / 1216)
    (hpFar : Tendsto p cofinite (𝓝 0)) (hcFar : Tendsto c cofinite (𝓝 19))
    (hphase : ‖w - z‖ ≤ h * delta ^ 4 * A) :
    let live := standingLive h w p c
    let ref := standingReference w p c
    (∀ n < N, SlowSpatialReference h (delta ^ 2) ref n D) →
    ∀ n ≤ N + 1, ∀ i,
      ‖((live n).1 i - (ref n).1 i) / (delta : ℂ) ^ 4‖ ≤ 15 * (C * Real.exp (standingWorkRate A *
        T)) * delta ∧
      ‖((live n).2 i - (ref n).2 i) / (delta : ℂ) ^ 4‖ ≤ 15 * (C * Real.exp (standingWorkRate A *
        T)) * delta := by
  intro live ref hRef
  let K := C * delta ^ 5
  let gain := Real.exp (standingWorkRate A * T)
  have hK : 0 < K := mul_pos hC (pow_pos hd _)
  have he : 0 < delta ^ 2 := sq_pos_of_pos hd
  have he₁ : delta ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hd₁ 2
  have hpow : (delta ^ 2) ^ 2 = delta ^ 4 := by ring
  have hbase : (delta ^ 2) ^ 2 * K = C * delta ^ 9 := by dsimp only [K]; ring
  have hmiddle (n : ℕ) : SpatialBound 2 (fun i => centeredAlignedMean z (fun j => (ref j).1) n i -
    (ref (n + 1)).1 i)
      ((delta ^ 2) ^ 2 * K) := by
    rw [hbase]
    exact standing_slow_midpoint_budget h delta A C hh hd hd₁ hhd hAC z w carrier.unit hw hphase p
      c hp₂ n
  have hLinks := standing_live_slow_window h (delta ^ 2) z w mu carrier hw hh hhStep he he₁ hhd
    hzPhase hzGap
    p c N hK (hbase.symm ▸ hD) hA (hpow.symm ▸ hwindow) (hpow.symm ▸ hsmall) hp
    (fun i => hpow.symm ▸ hc i) hpFar hcFar (hpow.symm ▸ hphase) hRef (fun n _ => hmiddle n)
  have hBudget : K * gain = (C * gain) * delta ^ 5 := by dsimp only [K]; ring
  have hlinks n (hn : n ≤ N) : IncomingEnergyBounds h (delta ^ 2) z
      (fun j i => (live j).1 i - (ref j).1 i) (fun j i => (live j).2 i - (ref j).2 i) n ((C *
        gain) * delta ^ 5) := by
    rw [← hBudget]
    exact (hLinks n hn).1
  exact scaled_pair_error_of_links h delta (C * gain) hd (mul_nonneg hC.le (Real.exp_nonneg _))
    z live ref N (standing_live_initial_layers h w p c).1 hlinks

end
end C19SchrodingerPoisson
