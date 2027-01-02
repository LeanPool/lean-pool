/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Energy
public import Mathlib.Analysis.Real.Sqrt

/-!
# Decay of finite-energy sequences

These statements concern counting measure on the integers. Finite energy with respect
to Lebesgue measure alone gives no analogous guarantee about point values.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter
open scoped Topology

variable {V : Type*} {x : DTSignal V}

/-- Two-sided square summability forces decay outside finite sets. -/
theorem HasDTEnergy.tendsto_zero [SeminormedAddCommGroup V] {E : ℝ} (he : HasDTEnergy x E) :
    Tendsto x cofinite (𝓝 0) := by
  have hs : Summable (fun n => ‖x n‖ ^ 2) := HasSum.summable he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.tendsto_cofinite_zero.sqrt

/-- A nonzero periodic sequence cannot have finite total energy. -/
theorem HasDTEnergy.eq_zero_of_periodic [NormedAddCommGroup V] {E : ℝ}
    (he : HasDTEnergy x E) (hp : IsPeriodic x) : x = 0 := by
  obtain ⟨p, hp, h⟩ := hp
  funext n
  have ht : Tendsto (fun k : ℤ => n + k * p) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b - n), eventually_ge_atTop (0 : ℤ)] with k hb hk
    have hkp : k ≤ k * p := le_mul_of_one_le_right hk (by omega)
    omega
  have hx := (he.tendsto_zero.mono_left atTop_le_cofinite).comp ht
  have hw : (x ∘ (fun k : ℤ => n + k * p)) = fun _ => x n := by
    funext k
    exact h.zsmul k n
  rw [hw] at hx
  exact tendsto_nhds_unique tendsto_const_nhds hx

end SignalProcessingLib
