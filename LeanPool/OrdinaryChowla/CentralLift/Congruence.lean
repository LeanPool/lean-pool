/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! # Simultaneous central congruences at a lifting prime

A coefficient in this file is an integer in the variable Mt. The
constant term is unrestricted. Passing to Mp therefore asks precisely
for divisibility of the i-th coefficient by p^i in positive degrees.
-/

@[expose] public section
namespace Chowla.CentralLift

/-- Integer coefficient sequences indexed by the polynomial degree. -/
abbrev Coeff := ℕ → ℤ

/-- Coefficient sequence after scaling the polynomial variable by `a`. -/
def shift (a : ℕ) (D : Coeff) : Coeff := fun i => (a : ℤ) ^ i * D i

/-- Each coefficient of degree `1 ≤ i ≤ d` is divisible by `p^i`. -/
def Level (d p : ℕ) (D : Coeff) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → (p : ℤ) ^ i ∣ D i

/-- Vanishing of all coefficients above degree `d`. -/
def Degree (d : ℕ) (D : Coeff) : Prop := ∀ i, d < i → D i = 0

variable {p q r s d : ℕ} {A B D : Coeff}

lemma Level.add (h : Level d p A) (h' : Level d p B) : Level d p (A + B) :=
  fun i hi hd => dvd_add (h i hi hd) (h' i hi hd)

lemma Level.sub (h : Level d p A) (h' : Level d p B) : Level d p (A - B) :=
  fun i hi hd => dvd_sub (h i hi hd) (h' i hi hd)

lemma Level.scale (h : Level d p A) (r : ℕ) : Level d p (shift r A) :=
  fun i hi hd => dvd_mul_of_dvd_right (h i hi hd) _

lemma Level.cancel (h : Level d p (shift r A)) (hcop : Nat.Coprime r p) :
    Level d p A := by
  intro i hi hd
  obtain ⟨k, hk⟩ := h i hi hd
  change (r : ℤ) ^ i * A i = (p : ℤ) ^ i * k at hk
  let a := (r ^ i).gcdA (p ^ i)
  let b := (r ^ i).gcdB (p ^ i)
  have hbez : (r : ℤ) ^ i * a + (p : ℤ) ^ i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a * k + b * A i, ?_⟩
  linear_combination a * hk - A i * hbez

/-- A single right correction for every admissible branch. Repeated labels
and even distinct comparisons at the same branch are allowed. -/
theorem simultaneous (d p : ℕ) (R : ℕ → Coeff → Prop)
    (hcop : ∀ r A, R r A → Nat.Coprime r p)
    (hcompat : ∀ r A, R r A → ∀ s B, R s B →
      Level d p (shift r B - shift s A)) :
    ∃ τ : Coeff, Degree d τ ∧ ∀ r A, R r A → Level d p (A + shift r τ) := by
  classical
  by_cases h : ∃ r A, R r A
  · obtain ⟨r, A, hA⟩ := h
    let inv (i : ℕ) := (r ^ i).gcdA (p ^ i)
    let τ : Coeff := fun i => if i ≤ d then -(inv i) * A i else 0
    have hτ : Level d p (A + shift r τ) := by
      intro i hi hd
      have hbez : (r : ℤ) ^ i * inv i + (p : ℤ) ^ i * (r ^ i).gcdB (p ^ i) = 1 := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
          ((hcop r A hA).pow i i).gcd_eq_one, Int.natCast_one]
      refine ⟨(r ^ i).gcdB (p ^ i) * A i, ?_⟩
      simp only [Pi.add_apply, shift, τ, ite_eq_left hd]
      linear_combination -A i * hbez
    refine ⟨τ, fun i hi => ite_eq_right (not_le.mpr hi), ?_⟩
    intro s B hB
    apply Level.cancel (r := r) _ (hcop r A hA)
    have he : shift r (B + shift s τ) =
        (shift r B - shift s A) + shift s (A + shift r τ) := by
      funext i
      simp only [shift, Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (hcompat r A hA s B hB).add (hτ.scale s)
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun r A hA => (h ⟨r, A, hA⟩).elim⟩

/-- The three-link comparison promotes a prescribed edge to the next level. -/
theorem correct_edge {k : ℕ} {τ σ : Coeff} (hcop : Nat.Coprime r k)
    (h : Level d k (shift r D - shift q A + shift p B))
    (hx : Level d k (A + shift r τ)) (hy : Level d k (B + shift r σ)) :
    Level d k (D + shift q τ - shift p σ) := by
  apply Level.cancel (r := r) _ hcop
  have he : shift r (D + shift q τ - shift p σ) =
      (shift r D - shift q A + shift p B) + shift q (A + shift r τ) -
        shift p (B + shift r σ) := by
    funext i
    simp only [shift, Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact (h.add (hx.scale q)).sub (hy.scale p)

end Chowla.CentralLift
