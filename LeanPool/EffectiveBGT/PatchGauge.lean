/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchBall

/-! Discretize the chart at a prescribed resolution. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths
open scoped Pointwise

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ : ℝ} {N : ℕ} (P : Patch R ρ H)

open Classical in
/-- The finite quotient balls obtained by dividing each integer radius by `N`. -/
def gauge (p : 0 < N) : Gauge P.W N where
  B i := P.ball ((i : ℝ) / N)
  mono := by
    intro i j h
    exact P.mono (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))
  unit := P.unit (by positivity)
  inv := by
    intro i x hi hx
    exact P.inv hx ((div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr (by simpa using hi))
  mul := by
    intro i j x y h hx hy
    have e : (↑(i + 2 * j : ℕ) : ℝ) / N = (i : ℝ) / N + 2 * ((j : ℝ) / N) := by
      push_cast
      ring
    rw [e]
    apply P.join_ball hx hy
    rw [← e]
    exact (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr (by rw [one_mul]; exact_mod_cast h)
  comm := by
    intro i x y h hx hy
    have e := div_self (by positivity : (N : ℝ) ≠ 0)
    rw [e] at hx
    have a := P.bracket hx hy le_rfl
      ((div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr (by simpa using h))
    rwa [one_mul] at a
  free := by
    intro g h
    apply P.free
    intro n
    simpa [div_self (by positivity : (N : ℝ) ≠ 0)] using h n

open Classical in
theorem gauge_top (p : 0 < N) : (P.gauge p).B N = P.ball 1 := by
  change P.ball ((N : ℝ) / N) = _
  rw [div_self (by positivity : (N : ℝ) ≠ 0)]

open Classical in
theorem gauge_one (p : 0 < N) : (P.gauge p).B 1 = P.ball (1 / N) := by
  change P.ball ((↑(1 : ℕ) : ℝ) / N) = _
  rw [Nat.cast_one]

end BGT.Layers.Patch
