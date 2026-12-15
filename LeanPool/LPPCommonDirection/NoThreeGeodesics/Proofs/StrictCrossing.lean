/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.AntidiagonalLevel
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.IsDownRightNondecreasing
import Mathlib.Tactic

/-!
# Strict crossing of down-right monotone functions

Opposite strict changes between ordered lattice levels force simultaneous strict increases on
two specified edges. This is the deterministic crossing statement of Lemma 5.2 of *Geodesics
with a common direction in the planar corner growth model*.
-/

@[expose] public section

namespace LPP.NoThreeGeodesics

open LPPDifferentiability

private theorem downRight_level_mono (f : Lattice → ℝ)
    (hf : IsDownRightNondecreasing f) {x y : Lattice}
    (hlevel : antidiagonalLevel x = antidiagonalLevel y)
    (hfirst : x.1 ≤ y.1) : f x ≤ f y := by
  -- Compare consecutive vertices on this level by an east edge and a south edge.
  have hlevel' : x.1 + x.2 = y.1 + y.2 := hlevel
  let n : ℕ := (y.1 - x.1).toNat
  have hn : (n : ℤ) = y.1 - x.1 := by
    dsimp [n]
    exact Int.toNat_of_nonneg (by omega)
  have hstep : ∀ k : ℕ,
      f (x + ((k : ℤ), -(k : ℤ))) ≤
        f (x + (((Nat.succ k : ℕ) : ℤ), -((Nat.succ k : ℕ) : ℤ))) := by
    intro k
    let a : Lattice := x + ((k : ℤ), -(k : ℤ))
    have heast := (hf a).1
    have hsouth := (hf (a + e₁)).2
    have hcoords : a + e₁ - e₂ =
        x + (((Nat.succ k : ℕ) : ℤ), -((Nat.succ k : ℕ) : ℤ)) := by
      ext <;> simp [a, latticeEast, latticeNorth, Nat.cast_succ] <;> omega
    calc
      f (x + ((k : ℤ), -(k : ℤ))) = f a := rfl
      _ ≤ f (a + e₁) := heast
      _ ≤ f (a + e₁ - e₂) := hsouth
      _ = f (x + (((Nat.succ k : ℕ) : ℤ), -((Nat.succ k : ℕ) : ℤ))) :=
        congrArg f hcoords
  have hiter : ∀ k : ℕ, f x ≤ f (x + ((k : ℤ), -(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
        have hzero : x + ((0 : ℤ), -(0 : ℤ)) = x := by ext <;> simp
        simpa only [Nat.cast_zero] using le_of_eq (congrArg f hzero).symm
    | succ k ih => exact ih.trans (hstep k)
  have hendpoint : x + ((n : ℤ), -(n : ℤ)) = y := by
    ext
    · change x.1 + (n : ℤ) = y.1
      omega
    · change x.2 + -(n : ℤ) = y.2
      omega
  simpa only [hendpoint] using hiter n

/--
Lemma 5.2, `eq:cross`: opposite strict changes across ordered levels force a strict increase on
each of the two specified edges.
-/
theorem Proof.exists_strict_crossing (φ ψ : Lattice → ℝ)
    (hφ : IsDownRightNondecreasing φ) (hψ : IsDownRightNondecreasing ψ)
    (h : ∃ u y : Lattice,
      antidiagonalLevel u < antidiagonalLevel y ∧ φ u < φ y ∧ ψ y < ψ u) :
    ∃ z : Lattice, φ (z - e₁) < φ z ∧ ψ z < ψ (z - e₂) := by
  have hφlevel : ∀ {x y : Lattice},
      antidiagonalLevel x = antidiagonalLevel y → x.1 ≤ y.1 → φ x ≤ φ y := by
    intro x y hlevel hfirst
    exact downRight_level_mono φ hφ hlevel hfirst
  have hψlevel : ∀ {x y : Lattice},
      antidiagonalLevel x = antidiagonalLevel y → x.1 ≤ y.1 → ψ x ≤ ψ y := by
    intro x y hlevel hfirst
    exact downRight_level_mono ψ hψ hlevel hfirst
  have construction : ∀ n : ℕ, ∀ u w : Lattice,
      ∀ y : Lattice,
      antidiagonalLevel w = antidiagonalLevel u + n →
      φ u < φ y → ψ y < ψ u →
      φ y ≤ φ w → ψ w ≤ ψ y →
      ∃ z : Lattice, φ (z - e₁) < φ z ∧ ψ z < ψ (z - e₂) := by
    -- Keep both values on the same sides of their original endpoint values.
    intro n
    induction n with
    | zero =>
        intro u w y hlevel hφuy hψyu hφyw hψwy
        -- At one level, the two strict inequalities demand opposite coordinate orders.
        have hwu : antidiagonalLevel w = antidiagonalLevel u := by omega
        have hfirst : u.1 < w.1 := by
          by_contra hnot
          have hmono := hφlevel hwu (by omega)
          linarith [hφuy, hφyw]
        have hsecond : w.1 < u.1 := by
          by_contra hnot
          have hmono := hψlevel hwu.symm (by omega)
          linarith [hψyu, hψwy]
        omega
    | succ n ih =>
        intro u w y hlevel hφuy hψyu hφyw hψwy
        by_cases hφedge : φ (w - e₁) < φ w
        · by_cases hψedge : ψ w < ψ (w - e₂)
          · exact ⟨w, hφedge, hψedge⟩
          · -- A failed south strict inequality allows a south step.
            have hψweak : ψ w ≤ ψ (w - e₂) := (hψ w).2
            have hψeq : ψ (w - e₂) = ψ w := le_antisymm (not_lt.mp hψedge) hψweak
            have hlevel' : antidiagonalLevel (w - e₂) = antidiagonalLevel u + n := by
              simp [antidiagonalLevel, latticeNorth] at hlevel ⊢
              omega
            have hφyw' : φ y ≤ φ (w - e₂) := hφyw.trans (hφ w).2
            have hψw'y : ψ (w - e₂) ≤ ψ y := by rw [hψeq]; exact hψwy
            exact ih u (w - e₂) y hlevel' hφuy hψyu hφyw' hψw'y
        · -- A failed west strict inequality allows a west step.
          have hφweak : φ (w - e₁) ≤ φ w := by
            simpa [latticeEast] using (hφ (w - e₁)).1
          have hφeq : φ (w - e₁) = φ w := le_antisymm hφweak (le_of_not_gt hφedge)
          have hlevel' : antidiagonalLevel (w - e₁) = antidiagonalLevel u + n := by
            simp [antidiagonalLevel, latticeEast] at hlevel ⊢
            omega
          have hψweak : ψ (w - e₁) ≤ ψ w := by
            simpa [latticeEast] using (hψ (w - e₁)).1
          have hφyw' : φ y ≤ φ (w - e₁) := by rw [hφeq]; exact hφyw
          have hψw'y : ψ (w - e₁) ≤ ψ y := hψweak.trans hψwy
          exact ih u (w - e₁) y hlevel' hφuy hψyu hφyw' hψw'y
  -- Start at y and keep both function bounds while descending through the levels.
  obtain ⟨u, y, hlevel, hφuy, hψyu⟩ := h
  let n : ℕ := (antidiagonalLevel y - antidiagonalLevel u).toNat
  have hn : (n : ℤ) = antidiagonalLevel y - antidiagonalLevel u := by
    dsimp [n]
    exact Int.toNat_of_nonneg (by omega)
  have hlevel' : antidiagonalLevel y = antidiagonalLevel u + n := by omega
  exact construction n u y y hlevel' hφuy hψyu le_rfl le_rfl

end LPP.NoThreeGeodesics
