/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Cover
public import LeanPool.OrdinaryChowla.LocalLift.Orbit

/-! # The zero-dimensional leaf in the lift induction -/

@[expose] public section
noncomputable section
open Chowla.Law Chowla.LocalLift
namespace Chowla.LocalSieve

variable {G J X : Type*} [Group G] [Group J]
  {D : Orbit G J X} {g : G} {A : Transport.Action G}
  {P N Q H H₀ : ℕ} {T C : ℝ}

/-- A preassigned lift of g read on every prime progression is the only
possible local lift when the trajectory projection is injective. -/
theorem Uniform.terminal (h : J) (hh : D.π h = g) (inj : Function.Injective D.π)
    (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val + p.val * i))
    (u : Uniform P N Q T D.d (D.read h)) :
    (D.problem A g N Q).Holds (primes P) N (1 / T) (1 / T) := by
  rw [one_div]
  exact Orbit.terminal h hh inj B nat res u

theorem terminal_of_code (hP : 200 ^ 4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hH : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code D.d C (2 * (1 / (8 * (Q : ℝ) * T))))
    (h : J) (hh : D.π h = g) (inj : Function.Injective D.π) (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val + p.val * i)) :
    (D.problem A g (P * H) Q).Holds (primes P) (P * H) (1 / T) (1 / T) :=
  (uniform_of_code hP h₀ hp hH hQ hT hs c (D.read h)).terminal h hh inj B nat res

end Chowla.LocalSieve
