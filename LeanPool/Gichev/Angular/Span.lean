/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Solid
import Mathlib.Tactic.FinCases

/-! Every homogeneous ternary polynomial is a linear combination of
ρᵇ Zʲ times a real solid mode, where ρ = X² + Y² + Z². -/

@[expose] public section
noncomputable section
open Real MvPolynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

/-- A solid angular mode multiplied by powers of height and squared radius. -/
def atom (m j b : ℕ) (a : Coeff) : R := rho ^ b * (z ^ j * solid m a)

theorem atom_degree (m j b : ℕ) (a : Coeff) : (atom m j b a).IsHomogeneous (m + j + 2 * b) := by
  have h := (rho_degree.pow b).mul ((isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) j).mul
    (solid_degree m a))
  rw [show 2 * b + (j + m) = m + j + 2 * b by omega] at h
  exact h

/-- The real span of all degree-n products of a solid mode, a height power and a radial power. -/
def span (n : ℕ) : Submodule ℝ R :=
  Submodule.span ℝ {p | ∃ m j b a, m + j + 2 * b = n ∧ p = atom m j b a}

theorem atom_mem {n : ℕ} (m j b : ℕ) (a : Coeff) (h : m + j + 2 * b = n) :
    atom m j b a ∈ span n :=
  Submodule.subset_span ⟨m, j, b, a, h, rfl⟩

theorem half_mem {p : R} {n : ℕ} (hp : 2 * p ∈ span n) : p ∈ span n := by
  have h := (span n).smul_mem (1 / 2 : ℝ) hp
  rw [smul_eq_C_mul, ← mul_assoc, ← map_ofNat (C : ℝ →+* R) 2, ← map_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul] at h
  exact h

theorem atom_x (m j b : ℕ) (a : Coeff) :
    atom m j b a * x ∈ span (m + j + 2 * b + 1) := by
  cases m with
  | zero =>
    have he : atom 0 j b a * x = atom 1 j b ⟨a.a, 0⟩ := by
      simp only [atom, solid_succ, solid_zero, turn, map_zero]
      ring
    rw [he]; exact atom_mem _ _ _ _ (by omega)
  | succ m =>
    have he : 2 * (atom (m + 1) j b a * x) =
        atom (m + 2) j b a + atom m j (b + 1) a - atom m (j + 2) b a := by
      simp only [atom, solid_succ, twice, pow_succ]
      unfold rho
      ring
    apply half_mem
    rw [he]
    exact (span _).sub_mem ((span _).add_mem (atom_mem _ _ _ _ (by omega))
      (atom_mem _ _ _ _ (by omega))) (atom_mem _ _ _ _ (by omega))

theorem atom_y (m j b : ℕ) (a : Coeff) :
    atom m j b a * y ∈ span (m + j + 2 * b + 1) := by
  cases m with
  | zero =>
    have he : atom 0 j b a * y = atom 1 j b ⟨0, a.a⟩ := by
      simp only [atom, solid_succ, solid_zero, turn, map_zero]
      ring
    rw [he]; exact atom_mem _ _ _ _ (by omega)
  | succ m =>
    have he : 2 * (atom (m + 1) j b a * y) =
        atom m j (b + 1) (turn a) - atom m (j + 2) b (turn a) - atom (m + 2) j b (turn a) := by
      simp only [atom, solid_succ, twice, pow_succ]
      unfold rho
      ring
    apply half_mem
    rw [he]
    exact (span _).sub_mem ((span _).sub_mem (atom_mem _ _ _ _ (by omega))
      (atom_mem _ _ _ _ (by omega))) (atom_mem _ _ _ _ (by omega))

theorem atom_z (m j b : ℕ) (a : Coeff) :
    atom m j b a * z ∈ span (m + j + 2 * b + 1) := by
  have he : atom m j b a * z = atom m (j + 1) b a := by unfold atom; rw [pow_succ]; ring
  rw [he]; exact atom_mem _ _ _ _ (by omega)

theorem span_X {n : ℕ} {p : R} (hp : p ∈ span n) (i : Fin 3) :
    p * X i ∈ span (n + 1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, j, b, a, rfl, rfl⟩ := hp
    fin_cases i
    · exact atom_x _ _ _ _
    · exact atom_y _ _ _ _
    · exact atom_z _ _ _ _
  | zero => rw [zero_mul]; exact (span _).zero_mem
  | add p q _ _ hp hq => rw [add_mul]; exact (span _).add_mem hp hq
  | smul r p _ hp => rw [smul_mul_assoc]; exact (span _).smul_mem r hp

theorem span_pow {n : ℕ} {p : R} (hp : p ∈ span n) (i : Fin 3) (k : ℕ) :
    p * X i ^ k ∈ span (n + k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact span_X ih i

theorem span_all {n : ℕ} {p : R} (hp : p.IsHomogeneous n) : p ∈ span n := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro u hu
  have he := hp.degree_eq_sum_deg_support hu
  rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three] at he
  have hc : C (p.coeff u) ∈ span 0 := by
    simpa [atom, solid_zero] using atom_mem 0 0 0 ⟨p.coeff u, 0⟩ rfl
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, he,
    ← mul_assoc, ← mul_assoc]
  simpa only [zero_add] using span_pow (span_pow (span_pow hc 0 (u 0)) 1 (u 1)) 2 (u 2)

end ForgetDB.Harmonics.Angular.Cartesian
