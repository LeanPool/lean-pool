/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.AreaMap

/-! # A quadratic polynomial with a parabolic cycle has no other non-repelling cycle

Proved from the flower theorem: the critical orbit converges to the parabolic cycle, and then the
proof of `AMap.repelling` applies.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace MLC.AMap
open MLC.Vertex

end MLC.AMap

namespace MLC.RootMap
open MLC.Delay MLC.FinOrb MLC.Centers

/-- the parabolic case, from the flower theorem -/
theorem oneCycle_par (hF : Flower) {c α ξ : ℂ} {nm k : ℕ} (hα : IsCycle c nm α ξ) (hk : 0 < k)
    (hξ : IsPrimitiveRoot ξ k)
    {x : ℂ} {l : ℕ} (hl : 0 < l) (hx : (f c)^[l] x = x) (hd : ‖deriv (f c)^[l] x‖ ≤ 1) : ∃ i, x =
        (f c)^[i] α := by
  obtain ⟨x₀, χ, R, m, w₀, D⟩ := exists_dyn hF hα hk hξ rfl
  have key : ∀ (y : ℂ) (r : ℕ), 0 < r → (f c)^[r] y = y → ‖deriv (f c)^[r] y‖ ≤ 1 → ∃ i, (f c)^[i]
      x₀ = y := fun y r hr hy h => by
    by_contra! hne
    exact absurd (AMap.repellingP D.pos hr D.fix ⟨0, by simpa using D.lim⟩ hy hne) (not_lt.2 h)
  obtain ⟨a, ha⟩ := key α nm hα.pos hα.fix (by rw [hα.mult, hξ.norm'_eq_one hk.ne'])
  obtain ⟨b, hb⟩ := key x l hl hx hd
  -- from α = f^a x₀ and x = f^b x₀ to x = f^i α
  refine ⟨nm * k * a - a + b, ?_⟩
  have h1 : a ≤ nm * k * a := Nat.le_mul_of_pos_left _ D.pos
  rw [← ha, ← Function.iterate_add_apply, show nm * k * a - a + b + a = b + nm * k * a by omega,
      Function.iterate_add_apply,
    Function.iterate_mul, Function.iterate_fixed D.fix, hb]

/-- **`OneCycle` holds** -/
theorem oneCycle (hF : Flower) : OneCycle := fun _ _ _ _ _ hα hk hξ _ _ hl hx hd =>
  oneCycle_par hF hα hk hξ hl hx hd

end MLC.RootMap
