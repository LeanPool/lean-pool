/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Truncated exponentials of polynomials

The truncated exponential `truncExp M F = ∑_{p ≤ M} F^p / p!`, and the predicate `IsHigh m F`:
all monomials of `F` have total degree at least `m`. Up to such high-degree terms, truncated
exponentials of polynomials without terms of degree `< 2` are multiplicative
(`isHigh_truncExp_add`). For polynomials `u_j` in variables `x`, and their copies `u_j(y)` in
disjoint variables `y`, this expands `exp(Q(x) + Q(y) + ∑_j a_j u_j(x) u_j(y))` as
`∑_β (∏_j a_j^{β_j} / β_j!) U_β(x) U_β(y)` with `U_β = exp(Q) ∏_j u_j^{β_j}`
(`isHigh_truncExp_bilin`).
-/

@[expose] public section

namespace SoS.Gaussian

open MvPolynomial Finset
open scoped Nat

section IsHigh

variable {σ τ K : Type*} [CommRing K] {m n : ℕ} {F G : MvPolynomial σ K}

/-- All monomials of `F` have total degree at least `m`. -/
def IsHigh (m : ℕ) (F : MvPolynomial σ K) : Prop :=
  ∀ γ : σ →₀ ℕ, γ.degree < m → F.coeff γ = 0

theorem isHigh_zero (m : ℕ) : IsHigh m (0 : MvPolynomial σ K) := fun _ _ ↦ by simp

theorem isHigh_zero_left (F : MvPolynomial σ K) : IsHigh 0 F :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem isHigh_X (v : σ) : IsHigh 1 (X v : MvPolynomial σ K) := fun γ hγ ↦ by
  classical
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hγ
  simp [coeff_X, hγ, eq_comm (a := (0 : σ →₀ ℕ))]

theorem isHigh_of_isHomogeneous (hF : F.IsHomogeneous m) : IsHigh m F :=
  fun _ hγ ↦ hF.coeff_eq_zero hγ.ne

namespace IsHigh

theorem mono (hF : IsHigh m F) (h : n ≤ m) : IsHigh n F :=
  fun γ hγ ↦ hF γ (hγ.trans_le h)

theorem add (hF : IsHigh m F) (hG : IsHigh m G) : IsHigh m (F + G) :=
  fun γ hγ ↦ by simp [hF γ hγ, hG γ hγ]

theorem neg (hF : IsHigh m F) : IsHigh m (-F) :=
  fun γ hγ ↦ by simp [hF γ hγ]

theorem sub (hF : IsHigh m F) (hG : IsHigh m G) : IsHigh m (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

theorem sum {J : Type*} {t : Finset J} {F : J → MvPolynomial σ K}
    (h : ∀ j ∈ t, IsHigh m (F j)) : IsHigh m (∑ j ∈ t, F j) :=
  fun γ hγ ↦ by
    rw [coeff_sum]
    exact sum_eq_zero fun j hj ↦ h j hj γ hγ

theorem mul (hF : IsHigh m F) (hG : IsHigh n G) : IsHigh (m + n) (F * G) := fun γ hγ ↦ by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun x hx ↦ ?_
  have hdeg : x.1.degree + x.2.degree = γ.degree := by
    rw [← map_add, (mem_antidiagonal.1 hx)]
  rcases lt_or_ge x.1.degree m with h | h
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem mul_left (G : MvPolynomial σ K) (hF : IsHigh m F) : IsHigh m (G * F) := by
  simpa using (isHigh_zero_left G).mul hF

theorem mul_right (G : MvPolynomial σ K) (hF : IsHigh m F) : IsHigh m (F * G) := by
  rw [mul_comm]
  exact hF.mul_left G

theorem pow (hF : IsHigh m F) (p : ℕ) : IsHigh (m * p) (F ^ p) := by
  induction p with
  | zero => exact isHigh_zero_left _
  | succ p ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hF

theorem smul {S : Type*} [SMulZeroClass S K] (r : S) (hF : IsHigh m F) : IsHigh m (r • F) :=
  fun γ hγ ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hF γ hγ, smul_zero]

theorem rename (f : σ → τ) (hF : IsHigh m F) : IsHigh m (rename f F) := fun γ hγ ↦
  coeff_rename_eq_zero f F γ fun u hu ↦ hF u (by rwa [← Finsupp.degree_mapDomain f, hu])

end IsHigh

/-- The ideal of polynomials all of whose monomials have total degree at least `m`. -/
def highIdeal (σ K : Type*) [CommRing K] (m : ℕ) : Ideal (MvPolynomial σ K) where
  carrier := {F | IsHigh m F}
  add_mem' := IsHigh.add
  zero_mem' := isHigh_zero m
  smul_mem' c _ h := h.mul_left c

theorem mem_highIdeal : F ∈ highIdeal σ K m ↔ IsHigh m F := Iff.rfl

end IsHigh

section TruncExp

/-- The exponential `∑_{p ≤ M} F^p / p!` truncated at order `M`. -/
noncomputable def truncExp {L : Type*} [Semiring L] [Module ℝ L] (M : ℕ) (F : L) : L :=
  ∑ p ∈ range (M + 1), (p ! : ℝ)⁻¹ • F ^ p

theorem truncExp_zero {L : Type*} [Semiring L] [Module ℝ L] (M : ℕ) :
    truncExp M (0 : L) = 1 := by
  rw [truncExp, sum_range_succ', sum_eq_zero fun p _ ↦ by rw [zero_pow p.succ_ne_zero, smul_zero]]
  simp

theorem map_truncExp {L L' : Type*} [Semiring L] [Semiring L'] [Algebra ℝ L] [Algebra ℝ L']
    (f : L →ₐ[ℝ] L') (M : ℕ) (F : L) : f (truncExp M F) = truncExp M (f F) := by
  simp only [truncExp, map_sum, map_smul, map_pow]

theorem map_truncExp_algebraMap {σ L : Type*} [CommRing L] [Algebra ℝ L] (M : ℕ)
    (F : MvPolynomial σ ℝ) :
    map (algebraMap ℝ L) (truncExp M F) = truncExp M (map (algebraMap ℝ L) F) :=
  map_truncExp (mapAlgHom (Algebra.ofId ℝ L)) M F

variable {σ τ K : Type*} [CommRing K] [Algebra ℝ K]

theorem rename_truncExp (f : σ → τ) (M : ℕ) (F : MvPolynomial σ K) :
    rename f (truncExp M F) = truncExp M (rename f F) :=
  map_truncExp ((rename f).restrictScalars ℝ) M F

/-- **Truncated exponentials are multiplicative** up to monomials of degree `≥ 2M + 2`, for
polynomials without monomials of degree `< 2`. -/
theorem isHigh_truncExp_add (M : ℕ) {F G : MvPolynomial σ K} (hF : IsHigh 2 F)
    (hG : IsHigh 2 G) :
    IsHigh (2 * M + 2) (truncExp M (F + G) - truncExp M F * truncExp M G) := by
  let : Module ℚ (MvPolynomial σ K ⧸ highIdeal σ K (2 * M + 2)) :=
    Module.compHom _ (algebraMap ℚ ℝ)
  let π := Ideal.Quotient.mkₐ ℝ (highIdeal σ K (2 * M + 2))
  have hexp (H : MvPolynomial σ K) (hH : IsHigh 2 H) :
      π (truncExp M H) = IsNilpotent.exp (π H) ∧ IsNilpotent (π H) := by
    have h0 : π H ^ (M + 1) = 0 := by
      rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_highIdeal]
      exact (hH.pow (M + 1)).mono (by omega)
    refine ⟨?_, M + 1, h0⟩
    rw [IsNilpotent.exp_eq_sum h0, map_truncExp, truncExp]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [show (p ! : ℚ)⁻¹ • π H ^ p = algebraMap ℚ ℝ (p ! : ℚ)⁻¹ • π H ^ p from rfl]
    simp
  obtain ⟨h₁, -⟩ := hexp _ (hF.add hG)
  obtain ⟨h₂, n₂⟩ := hexp _ hF
  obtain ⟨h₃, n₃⟩ := hexp _ hG
  have h : π (truncExp M (F + G)) = π (truncExp M F * truncExp M G) := by
    rw [map_mul, h₁, h₂, h₃, map_add, IsNilpotent.exp_add_of_commute (Commute.all _ _) n₂ n₃]
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h
  exact h

/-- Truncated exponentials of finite sums are products, up to monomials of degree `≥ 2M + 2`. -/
theorem isHigh_truncExp_sum (M : ℕ) {J : Type*} (t : Finset J) {F : J → MvPolynomial σ K}
    (hF : ∀ j ∈ t, IsHigh 2 (F j)) :
    IsHigh (2 * M + 2) (truncExp M (∑ j ∈ t, F j) - ∏ j ∈ t, truncExp M (F j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [truncExp_zero] using isHigh_zero _
  | insert a t ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h := isHigh_truncExp_add M (hF a (mem_insert_self a t))
      (IsHigh.sum fun j hj ↦ hF j (mem_insert_of_mem hj))
    have h' := (ih fun j hj ↦ hF j (mem_insert_of_mem hj)).mul_left (truncExp M (F a))
    convert h.add h' using 1
    ring

end TruncExp

section Bilin

variable {W V K : Type*} [CommRing K] (ex ey : W → V)

/-- The symmetric sum `∑_{j ∈ t} b_j u_j(x) u_j(y)`, where `u(x) = rename ex u` and
`u(y) = rename ey u`. -/
noncomputable def bilin {J : Type*} (t : Finset J) (b : J → K) (u : J → MvPolynomial W K) :
    MvPolynomial V K :=
  ∑ j ∈ t, C (b j) * (rename ex (u j) * rename ey (u j))

theorem bilin_mul_bilin {J J' : Type*} (t : Finset J) (b : J → K) (u : J → MvPolynomial W K)
    (t' : Finset J') (b' : J' → K) (u' : J' → MvPolynomial W K) :
    bilin ex ey t b u * bilin ex ey t' b' u' =
      bilin ex ey (t ×ˢ t') (fun j ↦ b j.1 * b' j.2) (fun j ↦ u j.1 * u' j.2) := by
  rw [bilin, bilin, bilin, sum_mul_sum, sum_product]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ ?_
  simp only [map_mul]
  ring

theorem prod_bilin {J κ : Type*} [Fintype J] [DecidableEq J] (t : Finset κ) (b : J → κ → K)
    (u : J → κ → MvPolynomial W K) :
    ∏ j, bilin ex ey t (b j) (u j) =
      bilin ex ey (Fintype.piFinset fun _ : J ↦ t) (fun β ↦ ∏ j, b j (β j))
        (fun β ↦ ∏ j, u j (β j)) := by
  simp only [bilin, prod_univ_sum, map_prod, prod_mul_distrib]

variable [Algebra ℝ K]

theorem truncExp_C_mul (M : ℕ) (a : K) (u : MvPolynomial W K) :
    truncExp M (C a * (rename ex u * rename ey u)) =
      bilin ex ey (range (M + 1)) (fun p ↦ (p ! : ℝ)⁻¹ • a ^ p) (fun p ↦ u ^ p) := by
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_pow]
  ring

/-- **Expansion of the exponential** of `Q(x) + Q(y) + ∑_j a_j u_j(x) u_j(y)`, up to monomials of
degree `≥ 2M + 2`, as `∑_β (∏_j a_j^{β_j} / β_j!) U_β(x) U_β(y)` with
`U_β = exp(Q) ∏_j u_j^{β_j}`. -/
theorem isHigh_truncExp_bilin (M : ℕ) {Q : MvPolynomial W K} (hQ : IsHigh 2 Q) {J : Type*}
    [Fintype J] [DecidableEq J] (a : J → K) {u : J → MvPolynomial W K}
    (hu : ∀ j, IsHigh 1 (u j)) :
    IsHigh (2 * M + 2)
      (truncExp M (rename ex Q + rename ey Q + bilin ex ey univ a u) -
        bilin ex ey (Fintype.piFinset fun _ : J ↦ range (M + 1))
          (fun β ↦ ∏ j, ((β j)! : ℝ)⁻¹ • a j ^ β j)
          (fun β ↦ truncExp M Q * ∏ j, u j ^ β j)) := by
  have hb : ∀ j ∈ (univ : Finset J), IsHigh 2 (C (a j) * (rename ex (u j) * rename ey (u j))) :=
    fun j _ ↦ (((hu j).rename ex).mul ((hu j).rename ey)).mul_left _
  have h₁ := isHigh_truncExp_add M ((hQ.rename ex).add (hQ.rename ey)) (IsHigh.sum hb)
  have h₂ := ((isHigh_truncExp_add M (hQ.rename ex) (hQ.rename ey)).mul_right
    (truncExp M (bilin ex ey univ a u)))
  have h₃ := ((isHigh_truncExp_sum M univ hb).mul_left
    (truncExp M (rename ex Q) * truncExp M (rename ey Q)))
  have key : truncExp M (rename ex Q) * truncExp M (rename ey Q) *
      ∏ j, truncExp M (C (a j) * (rename ex (u j) * rename ey (u j))) =
      bilin ex ey (Fintype.piFinset fun _ : J ↦ range (M + 1))
        (fun β ↦ ∏ j, ((β j)! : ℝ)⁻¹ • a j ^ β j) (fun β ↦ truncExp M Q * ∏ j, u j ^ β j) := by
    simp_rw [truncExp_C_mul, prod_bilin, bilin, mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, map_mul, rename_truncExp, rename_truncExp]
    ring
  rw [← key]
  convert h₁.add (h₂.add h₃) using 1
  rw [bilin]
  ring

end Bilin

end SoS.Gaussian
