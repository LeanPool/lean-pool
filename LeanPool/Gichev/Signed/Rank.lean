/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Signs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Positive squares in a product of real and complex factors

One real coordinate of every complex factor suffices as a constraint.
The choice of coordinate depends only on the functional at 1. This also
covers a degenerate factor.
-/

@[expose] public section

open Finset Module
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- Kill one coordinate to make the value on squares nonpositive. -/
def axis (F : ℂ →ₗ[ℝ] ℝ) : ℂ →ₗ[ℝ] ℝ :=
  if 0 ≤ F 1 then Complex.reLm else Complex.imLm

theorem axis_nonpos (F : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (h : axis F z = 0) : F (z ^ 2) ≤ 0 := by
  unfold axis at h
  split at h
  · next hf =>
      change z.re = 0 at h
      have he : z ^ 2 = (-(z.im ^ 2)) • (1 : ℂ) := by
        apply Complex.ext <;> simp [pow_two, h]
      rw [he, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hf
  · next hf =>
      change z.im = 0 at h
      have he : z ^ 2 = (z.re ^ 2) • (1 : ℂ) := by
        apply Complex.ext <;> simp [pow_two, h]
      rw [he, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_le.mp hf).le

variable {V A R C : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup A] [Module ℝ A] [Fintype R] [Fintype C]

/-- Restricting to the positive real coefficients and one axis per
complex pair gives an injection on every positive subspace. -/
theorem rank_bound (u : R → V →ₗ[ℝ] ℝ) (v : C → V →ₗ[ℝ] ℂ)
    (c : R → ℝ) (F : C → ℂ →ₗ[ℝ] ℝ)
    (h : ∀ a : V, a ≠ 0 →
      0 < (∑ q, c q * (u q a) ^ 2) + ∑ j, F j ((v j a) ^ 2)) :
    finrank ℝ V ≤ Fintype.card {q : R // 0 < c q} + Fintype.card C := by
  let T := (LinearMap.pi (fun q : {q : R // 0 < c q} => u q.val)).prod
    (LinearMap.pi (fun j => (axis (F j)).comp (v j)))
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro a ha
    by_contra hn
    apply (h a hn).not_ge
    apply add_nonpos
    · apply sum_nonpos
      intro q _
      by_cases hp : 0 < c q
      · have he : u q a = 0 := congrFun (congrArg Prod.fst ha) ⟨q, hp⟩
        simp [he]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (sq_nonneg _)
    · apply sum_nonpos
      intro j _
      exact axis_nonpos _ _ (congrFun (congrArg Prod.snd ha) j)
  simpa only [finrank_prod, finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The factor count is the dimension of the quotient algebra, with
two real dimensions for each conjugate pair. -/
theorem factor_count (e : A ≃ₗ[ℝ] (R → ℝ) × (C → ℂ)) :
    finrank ℝ A = Fintype.card R + 2 * Fintype.card C := by
  rw [e.finrank_eq, finrank_prod, finrank_pi, finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm]

/-- A real vector space with one real coordinate per index in `R` and one complex coordinate per
index in `C`. -/
abbrev Factors (R C : Type) := (R → ℝ) × (C → ℂ)

/-- The restriction of `L` to the complex factor indexed by `j`, viewed as a real linear map. -/
def atComplex [DecidableEq C] (L : Factors R C →ₗ[ℝ] ℝ) (j : C) : ℂ →ₗ[ℝ] ℝ :=
  L.comp ((LinearMap.inr ℝ (R → ℝ) (C → ℂ)).comp (LinearMap.single ℝ (fun _ => ℂ) j))

/-- If the divided determinant evaluates to J at its root and zero
elsewhere, its moment divided by J is exactly the coefficient of evaluation. -/
theorem expand [DecidableEq R] [DecidableEq C] (L : Factors R C →ₗ[ℝ] ℝ)
    (J : R → ℝ) (hj : ∀ q, J q ≠ 0) (x : R → ℝ) (y : C → ℂ) :
    L (x, y) = (∑ q, (L (Pi.single q (J q), 0) / J q) * x q) +
      ∑ j, atComplex L j (y j) := by
  let G := L.comp (LinearMap.inl ℝ (R → ℝ) (C → ℂ))
  let H := L.comp (LinearMap.inr ℝ (R → ℝ) (C → ℂ))
  have he : L (x, y) = G x + H y := by
    change L (x, y) = L (x, 0) + L (0, y)
    rw [← map_add]
    simp
  rw [he, ← univ_sum_single x, ← univ_sum_single y, map_sum, map_sum,
    univ_sum_single x, univ_sum_single y]
  congr 1
  apply sum_congr rfl
  intro q _
  let f := G.comp (LinearMap.single ℝ (fun _ => ℝ) q)
  change f (x q) = f (J q) / J q * x q
  have heq (r : ℝ) : f r = r * f 1 := by simpa using f.map_smul r (1 : ℝ)
  rw [heq (x q), heq (J q), mul_comm (J q), mul_div_cancel_right₀ _ (hj q), mul_comm]

omit [Fintype C] in
/-- A lower bound for the positive index of the product pairing.
Here V is the space of test forms, A the fixed quotient space and square
the map reducing squares in a regular fiber. -/
theorem inertia [Finite C] [DecidableEq R] (n : ℕ) (e : A ≃ₗ[ℝ] Factors R C)
    (u : R → V →ₗ[ℝ] ℝ) (v : C → V →ₗ[ℝ] ℂ)
    (square : V → A) (B : R → A) (L : A →ₗ[ℝ] ℝ) (J : R → ℝ)
    (hV : 2 * finrank ℝ V = n * (n + 1)) (hA : finrank ℝ A = n * n)
    (hs : ∀ a, e (square a) = (fun q => (u q a) ^ 2, fun j => (v j a) ^ 2))
    (hB : ∀ q, e (B q) = (Pi.single q (J q), 0)) (hj : ∀ q, J q ≠ 0)
    (hp : ∀ a, a ≠ 0 → 0 < L (square a)) (hb : ∀ q, L (B q) ≠ 0) :
    (n : ℤ) ≤ ∑ q, sgn (L (B q) / J q) := by
  let := Fintype.ofFinite C
  classical
  let D := L.comp e.symm.toLinearMap
  have he (a : A) : D (e a) = L a := by simp [D]
  have hc (q : R) : D (Pi.single q (J q), 0) = L (B q) := by rw [← hB, he]
  have hr : finrank ℝ V ≤ Fintype.card {q : R // 0 < L (B q) / J q} + Fintype.card C := by
    refine rank_bound u v (fun q => L (B q) / J q) (atComplex D) ?_
    intro a ha
    have hh := hp a ha
    rw [← he, hs, expand D J hj] at hh
    simpa only [hc] using hh
  have hdim := factor_count e
  rw [Nat.mul_add, Nat.mul_one] at hV
  rw [signature_card _ (fun q => div_ne_zero (hb q) (hj q))]
  omega

end ForgetDB.Harmonics.Signed
