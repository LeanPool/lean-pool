/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.Positivity
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Basic

/-! # Energy -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The dissipated energy of a unit-resistance network. -/
noncomputable def Network.energy [Fintype E] (G : Network V E)
    (u : V → ℝ) : ℝ :=
  ∑ e : E, (G.current u e) ^ 2

/-- Exchange a sum over vertices with a sum over incident edges. -/
private theorem sum_endpoint [Fintype V] [Fintype E] [DecidableEq V]
    (f : E → V) (w : V → ℝ) (j : E → ℝ) :
    (∑ v : V, w v * (∑ e : E, if f e = v then j e else 0)) =
      ∑ e : E, w (f e) * j e := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (f e)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- Discrete integration by parts for unit-resistance networks. -/
theorem Network.sum_mul_divergence [Fintype V] [Fintype E]
    (G : Network V E) (u w : V → ℝ) :
    (∑ v : V, w v * G.divergence u v) =
      ∑ e : E, G.current w e * G.current u e := by
  classical
  simp only [Network.divergence, mul_sub, Finset.sum_sub_distrib]
  rw [sum_endpoint G.tail w (G.current u), sum_endpoint G.head w (G.current u)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold Network.current
  ring

/-- Energy equals the sum of potential times net outgoing current. -/
theorem Network.energy_eq_sum_mul_divergence [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    G.energy u = ∑ v : V, u v * G.divergence u v := by
  simp only [G.sum_mul_divergence u u, Network.energy, pow_two]

/-- Energy is nonnegative. -/
theorem Network.energy_nonneg [Fintype E] (G : Network V E)
    (u : V → ℝ) : 0 ≤ G.energy u := by
  unfold Network.energy
  exact Finset.sum_nonneg (fun e _ => sq_nonneg (G.current u e))

/-- Zero energy is equivalent to zero current on every edge. -/
theorem Network.energy_eq_zero_iff [Fintype E] (G : Network V E)
    (u : V → ℝ) : G.energy u = 0 ↔ ∀ e : E, G.current u e = 0 := by
  classical
  constructor
  · intro h e
    have hb : (G.current u e) ^ 2 ≤ G.energy u := by
      unfold Network.energy
      exact Finset.single_le_sum (fun i _ => sq_nonneg (G.current u i))
        (Finset.mem_univ e)
    rw [h] at hb
    by_contra hn
    have hp : 0 < (G.current u e) ^ 2 := by positivity
    exact (not_lt_of_ge hb) hp
  · intro h
    simp [Network.energy, h]

end Theorie.Reseaux
