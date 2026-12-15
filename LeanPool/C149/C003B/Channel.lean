/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic

/-!
# Finite-dimensional partial trace and endpoint channel
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix

namespace C003B

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- System partial trace, with helper indices first. -/
def partialTrace (H : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑ a, H (i, a) (j, a)

/-- Embed a helper matrix by tensoring with the system identity. -/
def lift (τ : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.kronecker τ (1 : Matrix κ κ ℂ)

/-- The actual endpoint channel at system dimension `card κ`. -/
noncomputable def endpoint (H : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ((Fintype.card κ : ℂ) ^ 2 - 1)⁻¹ •
    ((Fintype.card κ : ℂ) • lift (partialTrace H) - H)

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_apply (H : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    partialTrace H i j = ∑ a, H (i, a) (j, a) := rfl

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_zero : partialTrace (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext i j; simp [partialTrace]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_add (H K : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace (H + K) = partialTrace H + partialTrace K := by
  ext i j; simp [partialTrace, Finset.sum_add_distrib]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_sub (H K : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace (H - K) = partialTrace H - partialTrace K := by
  ext i j; simp [partialTrace, Finset.sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_smul (z : ℂ) (H : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace (z • H) = z • partialTrace H := by
  ext i j; simp [partialTrace, Finset.mul_sum]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem partialTrace_conjTranspose (H : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace Hᴴ = (partialTrace H)ᴴ := by
  ext i j; simp [partialTrace, Matrix.conjTranspose_apply]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem partialTrace_isHermitian {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.IsHermitian) : (partialTrace H).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [← partialTrace_conjTranspose, hH]

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem partialTrace_posSemidef {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.PosSemidef) : (partialTrace H).PosSemidef := by
  have h := Matrix.posSemidef_sum Finset.univ
    (fun a _ => hH.submatrix (fun i : ι => (i, a)))
  convert h using 1
  ext i j; simp [partialTrace, Matrix.sum_apply]

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem partialTrace_trace (H : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix.trace (partialTrace H) = Matrix.trace H := by
  simp [Matrix.trace, partialTrace, Fintype.sum_prod_type]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_apply (τ : Matrix ι ι ℂ) (i j : ι) (a b : κ) :
    lift τ (i,a) (j,b) = τ i j * (if a = b then 1 else 0) := by
  simp [lift, Matrix.one_apply]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_zero : lift (0 : Matrix ι ι ℂ) = (0 : Matrix (ι × κ) (ι × κ) ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩; simp

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_add (τ υ : Matrix ι ι ℂ) :
    lift (τ + υ) = (lift τ : Matrix (ι × κ) (ι × κ) ℂ) + lift υ := by
  simp [lift, Matrix.add_kronecker]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_sub (τ υ : Matrix ι ι ℂ) :
    lift (τ - υ) = (lift τ : Matrix (ι × κ) (ι × κ) ℂ) - lift υ := by
  ext ⟨i,a⟩ ⟨j,b⟩; by_cases hab : a = b <;> simp [hab]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_smul (z : ℂ) (τ : Matrix ι ι ℂ) :
    lift (z • τ) = z • (lift τ : Matrix (ι × κ) (ι × κ) ℂ) := by
  simp [lift, Matrix.smul_kronecker]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem lift_conjTranspose (τ : Matrix ι ι ℂ) :
    (lift τ : Matrix (ι × κ) (ι × κ) ℂ)ᴴ = lift τᴴ := by
  simp [lift, Matrix.conjTranspose_kronecker]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem lift_posSemidef {τ : Matrix ι ι ℂ} (hτ : τ.PosSemidef) :
    (lift τ : Matrix (ι × κ) (ι × κ) ℂ).PosSemidef := by
  exact hτ.kronecker Matrix.PosSemidef.one

omit [DecidableEq ι] in
@[simp] theorem lift_trace (τ : Matrix ι ι ℂ) :
    Matrix.trace (lift τ : Matrix (ι × κ) (ι × κ) ℂ) =
    (Fintype.card κ : ℂ) * Matrix.trace τ := by
  simp [lift, Matrix.trace_kronecker, mul_comm]

/-- A system matrix unit tensored with the helper identity. -/
def unitLift (a b : κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.kronecker (1 : Matrix ι ι ℂ) (Matrix.single a b 1)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem unitLift_apply (a b : κ) (i j : ι) (c e : κ) :
    unitLift (ι := ι) a b (i,c) (j,e) = if i = j ∧ c = a ∧ e = b then 1 else 0 := by
  by_cases hij : i = j <;> by_cases hca : c = a <;> by_cases heb : e = b <;>
    simp [unitLift, Matrix.single, hij, hca, heb, eq_comm] <;> aesop

omit [Fintype ι] [Fintype κ] in
@[simp] theorem unitLift_conjTranspose (a b : κ) :
    (unitLift (ι := ι) a b : Matrix (ι × κ) (ι × κ) ℂ)ᴴ = unitLift (ι := ι) b a := by
  ext ⟨i,c⟩ ⟨j,e⟩
  simp only [Matrix.conjTranspose_apply, unitLift_apply]
  split_ifs <;> simp_all

@[simp] theorem unitLift_mul_apply (a b : κ) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (i j : ι) (c e : κ) :
    (unitLift (ι := ι) a b * H) (i,c) (j,e) = if c = a then H (i,b) (j,e) else 0 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, unitLift_apply, ite_and, eq_comm]

@[simp] theorem mul_unitLift_apply (a b : κ) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (i j : ι) (c e : κ) :
    (H * unitLift (ι := ι) a b) (i,c) (j,e) = if e = b then H (i,c) (j,a) else 0 := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, unitLift_apply, ite_and, eq_comm]

theorem unitLift_conjugate_apply (a b : κ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) (c e : κ) :
    (unitLift (ι := ι) a b * H * (unitLift (ι := ι) a b)ᴴ) (i,c) (j,e) =
    if c = a ∧ e = a then H (i,b) (j,b) else 0 := by
  rw [unitLift_conjTranspose, mul_unitLift_apply, unitLift_mul_apply]
  split_ifs <;> simp_all

omit [Fintype ι] in
@[simp] theorem sum_unitLift_diagonal :
    (∑ a : κ, unitLift (ι := ι) a a : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
  ext ⟨i,c⟩ ⟨j,e⟩
  simp [Matrix.sum_apply, unitLift_apply, Matrix.one_apply, ite_and, Prod.ext_iff, eq_comm]

theorem sum_unitLift_conjugate (H : Matrix (ι × κ) (ι × κ) ℂ) :
    (∑ a : κ, ∑ b : κ, unitLift (ι := ι) a b * H * (unitLift (ι := ι) a b)ᴴ) =
      lift (partialTrace H) := by
  ext ⟨i,c⟩ ⟨j,e⟩
  simp only [Matrix.sum_apply, unitLift_conjugate_apply, lift_apply]
  by_cases hce : c = e
  · subst e; simp [partialTrace]
  · simp [ite_and, hce, eq_comm, partialTrace]


/-- Centered matrix-unit Kraus operators. Their sum gives the reduction map. -/
def centeredKraus (a b : κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  (Fintype.card κ : ℂ) • unitLift (ι := ι) a b - if a = b then 1 else 0

theorem centeredKraus_conjugate (a b : κ) (H : Matrix (ι × κ) (ι × κ) ℂ) :
    centeredKraus (ι := ι) a b * H * (centeredKraus (ι := ι) a b)ᴴ =
    (Fintype.card κ : ℂ)^2 • (unitLift (ι := ι) a b * H * (unitLift (ι := ι) a b)ᴴ) -
    (Fintype.card κ : ℂ) • (if a = b then
      unitLift (ι := ι) a b * H + H * (unitLift (ι := ι) a b)ᴴ else 0) +
    if a = b then H else 0 := by
  by_cases hab : a = b
  · simp [centeredKraus, hab, Matrix.conjTranspose_smul, sub_mul, mul_sub,
      pow_two]
    module
  · simp [centeredKraus, hab, Matrix.conjTranspose_smul,
      smul_smul, pow_two]

theorem centeredKraus_sum (H : Matrix (ι × κ) (ι × κ) ℂ) :
    (∑ a : κ, ∑ b : κ, centeredKraus (ι := ι) a b * H * (centeredKraus (ι := ι) a b)ᴴ) =
    (Fintype.card κ : ℂ) • ((Fintype.card κ : ℂ) • lift (partialTrace H) - H) := by
  simp_rw [centeredKraus_conjugate]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_unitLift_conjugate]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
    unitLift_conjTranspose, sum_unitLift_diagonal, Matrix.one_mul, Matrix.mul_one,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, pow_two]
  module


omit [DecidableEq ι] [Fintype ι] in
/-- Universal reduction inequality, proved from an explicit finite Kraus sum. -/
theorem reduction_posSemidef [Finite ι] {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.PosSemidef) (hd : 0 < Fintype.card κ) :
    ((Fintype.card κ : ℂ) • lift (partialTrace H) - H).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have hsum : (∑ a : κ, ∑ b : κ,
      centeredKraus (ι := ι) a b * H * (centeredKraus (ι := ι) a b)ᴴ).PosSemidef := by
    apply Matrix.posSemidef_sum Finset.univ
    intro a _
    apply Matrix.posSemidef_sum Finset.univ
    intro b _
    exact hH.mul_mul_conjTranspose_same _
  rw [centeredKraus_sum] at hsum
  have hd0 : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hinv : 0 ≤ (Fintype.card κ : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  simpa only [smul_smul, inv_mul_cancel₀ hd0, one_smul] using hsum.smul hinv

omit [DecidableEq ι] [Fintype ι] in
theorem reduction_le [Finite ι] {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.PosSemidef) (hd : 0 < Fintype.card κ) :
    H ≤ (Fintype.card κ : ℂ) • lift (partialTrace H) := by
  classical
  let _ := Fintype.ofFinite ι
  exact reduction_posSemidef hH hd

omit [DecidableEq κ] in
theorem denominator_pos (hd : 2 ≤ Fintype.card κ) :
    0 < (Fintype.card κ : ℝ)^2 - 1 := by
  have hd' : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hd
  nlinarith

omit [DecidableEq κ] in
theorem denominator_ne_zero (hd : 2 ≤ Fintype.card κ) :
    (Fintype.card κ : ℂ)^2 - 1 ≠ 0 := by
  classical
  have h := ne_of_gt (denominator_pos hd)
  exact_mod_cast h

omit [DecidableEq ι] [Fintype ι] in
/-- Positivity holds for each arbitrary finite helper amplification. -/
theorem endpoint_posSemidef [Finite ι] {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.PosSemidef) (hd : 2 ≤ Fintype.card κ) : (endpoint H).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  unfold endpoint
  apply (reduction_posSemidef hH (by omega)).smul
  have hq : 0 ≤ ((Fintype.card κ : ℝ)^2 - 1)⁻¹ :=
    inv_nonneg.mpr (denominator_pos hd).le
  simpa only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_one] using Complex.zero_le_real.mpr hq

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem endpoint_zero : endpoint (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  simp [endpoint]

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem endpoint_add (H K : Matrix (ι × κ) (ι × κ) ℂ) :
    endpoint (H + K) = endpoint H + endpoint K := by
  simp only [endpoint, partialTrace_add, lift_add, smul_add]
  module

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem endpoint_sub (H K : Matrix (ι × κ) (ι × κ) ℂ) :
    endpoint (H - K) = endpoint H - endpoint K := by
  simp only [endpoint, partialTrace_sub, lift_sub, smul_sub]
  module

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem endpoint_smul (z : ℂ) (H : Matrix (ι × κ) (ι × κ) ℂ) :
    endpoint (z • H) = z • endpoint H := by
  simp only [endpoint, partialTrace_smul, lift_smul, smul_sub, smul_smul]
  module

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem endpoint_conjTranspose (H : Matrix (ι × κ) (ι × κ) ℂ) :
    (endpoint H)ᴴ = endpoint Hᴴ := by
  simp [endpoint, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]

omit [DecidableEq ι] [Fintype ι] in
theorem endpoint_isHermitian {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.IsHermitian) : (endpoint H).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [endpoint_conjTranspose, hH]

omit [Fintype ι] in
@[simp] theorem partialTrace_one :
    partialTrace (1 : Matrix (ι × κ) (ι × κ) ℂ) = (Fintype.card κ : ℂ) • 1 := by
  ext i j
  simp [partialTrace, Matrix.one_apply, Prod.ext_iff]

omit [Fintype ι] [Fintype κ] in
@[simp] theorem lift_one :
    (lift (1 : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
  simp [lift]

omit [Fintype ι] in
theorem endpoint_one (hd : 2 ≤ Fintype.card κ) :
    endpoint (1 : Matrix (ι × κ) (ι × κ) ℂ) = 1 := by
  simp only [endpoint, partialTrace_one, lift_smul, lift_one, smul_smul]
  have heq : ((Fintype.card κ : ℂ) * Fintype.card κ) •
      (1 : Matrix (ι × κ) (ι × κ) ℂ) - 1 =
      ((Fintype.card κ : ℂ)^2 - 1) • 1 := by module
  rw [heq, smul_smul, inv_mul_cancel₀ (denominator_ne_zero hd), one_smul]

omit [Fintype ι] in
theorem endpoint_identity_smul (hd : 2 ≤ Fintype.card κ) (z : ℂ) :
    endpoint (z • (1 : Matrix (ι × κ) (ι × κ) ℂ)) = z • 1 := by
  rw [endpoint_smul, endpoint_one hd]

omit [DecidableEq ι] in
theorem endpoint_trace (hd : 2 ≤ Fintype.card κ) (H : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix.trace (endpoint H) = Matrix.trace H := by
  classical
  simp only [endpoint, Matrix.trace_smul, Matrix.trace_sub, lift_trace, partialTrace_trace,
    smul_eq_mul]
  field_simp [denominator_ne_zero hd]

omit [DecidableEq ι] [Fintype ι] in
/-- On helper-null perturbations the actual channel is exactly multiplication by `-1/q`. -/
theorem endpoint_helper_null (X : Matrix (ι × κ) (ι × κ) ℂ) (hX : partialTrace X = 0) :
    endpoint X = -((Fintype.card κ : ℂ)^2 - 1)⁻¹ • X := by
  simp [endpoint, hX, neg_smul]


omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem partialTrace_lift (τ : Matrix ι ι ℂ) :
    partialTrace (lift τ : Matrix (ι × κ) (ι × κ) ℂ) = (Fintype.card κ : ℂ) • τ := by
  ext i j
  simp [partialTrace, lift_apply, mul_comm]

omit [DecidableEq ι] [Fintype ι] in
theorem endpoint_partialTrace (hd : 2 ≤ Fintype.card κ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) : partialTrace (endpoint H) = partialTrace H := by
  simp only [endpoint, partialTrace_smul, partialTrace_sub, partialTrace_lift, smul_smul]
  have heq : ((Fintype.card κ : ℂ) * Fintype.card κ) • partialTrace H - partialTrace H =
      ((Fintype.card κ : ℂ)^2 - 1) • partialTrace H := by module
  rw [heq, smul_smul, inv_mul_cancel₀ (denominator_ne_zero hd), one_smul]

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

omit [DecidableEq ι] [DecidableEq ν] [Fintype ν] in
theorem helperTensor_mul_apply (S : Matrix ν ι ℂ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) (u : ν) (j : ι) (a b : κ) :
    ((S ⊗ₖ (1 : Matrix κ κ ℂ)) * H) (u,a) (j,b) =
      ∑ i, S u i * H (i,a) (j,b) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq ν] [Fintype ν] in
theorem mul_helperTensor_apply (S : Matrix ι ν ℂ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) (v : ν) (a b : κ) :
    (H * (S ⊗ₖ (1 : Matrix κ κ ℂ))) (i,a) (v,b) =
      ∑ j, H (i,a) (j,b) * S j v := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]

omit [DecidableEq ι] [DecidableEq ν] [Fintype ν] in
theorem partialTrace_helper_congruence (S : Matrix ν ι ℂ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace ((S ⊗ₖ (1 : Matrix κ κ ℂ)) * H * (S ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      S * partialTrace H * Sᴴ := by
  ext u v
  simp only [partialTrace, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

omit [DecidableEq ι] [DecidableEq ν] [Fintype ν] in
theorem lift_helper_congruence (S : Matrix ν ι ℂ) (τ : Matrix ι ι ℂ) :
    (lift (S * τ * Sᴴ) : Matrix (ν × κ) (ν × κ) ℂ) =
      (S ⊗ₖ (1 : Matrix κ κ ℂ)) * lift τ * (S ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
  simp [lift, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

omit [DecidableEq ι] [DecidableEq ν] [Fintype ν] in
theorem endpoint_helper_congruence [Finite ν] (S : Matrix ν ι ℂ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) :
    endpoint ((S ⊗ₖ (1 : Matrix κ κ ℂ)) * H * (S ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      (S ⊗ₖ (1 : Matrix κ κ ℂ)) * endpoint H * (S ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := by
  classical
  let _ := Fintype.ofFinite ν
  simp only [endpoint, partialTrace_helper_congruence, lift_helper_congruence,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq ι] [Fintype ι] in
/-- Equal-helper affine pencils preserve the exact helper-null decomposition for every real t. -/
theorem endpoint_equalHelper_pencil (A B : Matrix (ι × κ) (ι × κ) ℂ)
    (hAB : partialTrace A = partialTrace B) (t : ℝ) :
    endpoint (A - (t : ℂ) • B) =
      -((Fintype.card κ : ℂ)^2 - 1)⁻¹ • (A - B) +
      (1 - (t : ℂ)) • endpoint B := by
  have hnull : partialTrace (A - B) = 0 := by simp [hAB]
  have hpencil : A - (t : ℂ) • B = (A - B) + (1 - (t : ℂ)) • B := by module
  rw [hpencil, endpoint_add, endpoint_smul, endpoint_helper_null _ hnull]


omit [DecidableEq ι] [Fintype ι] in
theorem endpoint_mono [Finite ι] (hd : 2 ≤ Fintype.card κ)
    {H K : Matrix (ι × κ) (ι × κ) ℂ} (hHK : H ≤ K) : endpoint H ≤ endpoint K := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Matrix.le_iff, ← endpoint_sub]
  exact endpoint_posSemidef hHK hd

omit [DecidableEq ι] [Fintype ι] in
theorem endpoint_continuous : Continuous (endpoint :
    Matrix (ι × κ) (ι × κ) ℂ → Matrix (ι × κ) (ι × κ) ℂ) := by
  unfold endpoint partialTrace lift Matrix.kronecker Matrix.kroneckerMap
  fun_prop

/-- A genuine finite-dimensional positive-definite lower bound, including empty indices. -/
theorem posDef_exists_pos_lower {n : Type*} [DecidableEq n] [Finite n]
    {H : Matrix n n ℂ} (hH : H.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (ε : ℂ) • (1 : Matrix n n ℂ) ≤ H := by
  let _ := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hn | hn
  · let _ := hn
    refine ⟨1, by norm_num, ?_⟩
    exact le_of_eq (Subsingleton.elim _ _)
  · let _ := hn
    obtain ⟨ε, hε, hle⟩ := (CFC.exists_pos_algebraMap_le_iff H hH.isHermitian).2
      (fun x hx => hH.isStrictlyPositive.spectrum_pos hx)
    refine ⟨ε, hε, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hle
    have heq : (ε : ℂ) • (1 : Matrix n n ℂ) = ε • (1 : Matrix n n ℂ) :=
      IsScalarTower.algebraMap_smul ℂ ε _
    rw [heq]
    exact hle

omit [DecidableEq ι] [Fintype ι] in
/-- Positive definite matrices remain positive definite by the proved uniform lower bound. -/
theorem endpoint_posDef [Finite ι] {H : Matrix (ι × κ) (ι × κ) ℂ}
    (hH : H.PosDef) (hd : 2 ≤ Fintype.card κ) : (endpoint H).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨ε, hε, hlower⟩ := posDef_exists_pos_lower hH
  have hout : (ε : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) ≤ endpoint H := by
    simpa only [endpoint_identity_smul hd] using endpoint_mono hd hlower
  have hεc : (0 : ℂ) < ε := Complex.zero_lt_real.mpr hε
  have hidentity : ((ε : ℂ) • (1 : Matrix (ι × κ) (ι × κ) ℂ)).PosDef :=
    Matrix.PosDef.one.smul hεc
  have hdiff : (endpoint H - (ε : ℂ) • 1).PosSemidef := hout
  have hsum := hidentity.add_posSemidef hdiff
  simpa only [add_sub_cancel] using hsum

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
/-- The product marginal identity used for helper rank-one sectors. -/
theorem partialTrace_kronecker (τ : Matrix ι ι ℂ) (α : Matrix κ κ ℂ) :
    partialTrace (τ ⊗ₖ α) = Matrix.trace α • τ := by
  ext i j
  simp [partialTrace, Matrix.trace, Finset.mul_sum, mul_comm]

omit [DecidableEq ι] [Fintype ι] in
/-- Actual channel formula on every product operator, hence on helper rank-one sectors. -/
theorem endpoint_kronecker (τ : Matrix ι ι ℂ) (α : Matrix κ κ ℂ) :
    endpoint (τ ⊗ₖ α) = τ ⊗ₖ
      (((Fintype.card κ : ℂ)^2 - 1)⁻¹ •
        ((Fintype.card κ : ℂ) • (Matrix.trace α • (1 : Matrix κ κ ℂ)) - α)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [endpoint, partialTrace_kronecker, lift_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply]
  ring

omit [DecidableEq ι] in
theorem lift_mul (τ υ : Matrix ι ι ℂ) :
    (lift τ : Matrix (ι × κ) (ι × κ) ℂ) * lift υ = lift (τ * υ) := by
  simp [lift, ← Matrix.mul_kronecker_mul]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem lift_isHermitian {τ : Matrix ι ι ℂ} (hτ : τ.IsHermitian) :
    (lift τ : Matrix (ι × κ) (ι × κ) ℂ).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [lift_conjTranspose, hτ]

omit [DecidableEq ι] in
theorem partialTrace_helper_projection (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (H : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTrace (lift P * H * lift P) = P * partialTrace H * P := by
  classical
  have h := partialTrace_helper_congruence P H
  simpa only [lift, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hP.eq] using h

/-- Marginal block decomposition for any helper projection commuting with the marginal. -/
theorem partialTrace_projection_split (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPid : P * P = P) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (hcomm : P * partialTrace H = partialTrace H * P) :
    partialTrace H = partialTrace (lift P * H * lift P) +
      partialTrace (lift (1 - P) * H * lift (1 - P)) := by
  rw [partialTrace_helper_projection P hP H,
    partialTrace_helper_projection (1 - P) (Matrix.isHermitian_one.sub hP) H]
  have hcomp : P * partialTrace H * P = P * partialTrace H := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hPid]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomp, ← hcomm]
  abel

/-- The cross block has zero helper marginal under the actual commuting-projector condition. -/
theorem partialTrace_projection_cross (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPid : P * P = P) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (hcomm : P * partialTrace H = partialTrace H * P) :
    partialTrace (H - lift P * H * lift P - lift (1 - P) * H * lift (1 - P)) = 0 := by
  simp only [partialTrace_sub]
  rw [partialTrace_projection_split P hP hPid H hcomm]
  abel

/-- Exact endpoint action on helper cross blocks. -/
theorem endpoint_projection_cross (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPid : P * P = P) (H : Matrix (ι × κ) (ι × κ) ℂ)
    (hcomm : P * partialTrace H = partialTrace H * P) :
    endpoint (H - lift P * H * lift P - lift (1 - P) * H * lift (1 - P)) =
      -((Fintype.card κ : ℂ)^2 - 1)⁻¹ •
        (H - lift P * H * lift P - lift (1 - P) * H * lift (1 - P)) :=
  endpoint_helper_null _ (partialTrace_projection_cross P hP hPid H hcomm)

/-- An explicit Kraus certificate for the actual endpoint at every helper size. -/
theorem endpoint_kraus (hd : 2 ≤ Fintype.card κ)
    (H : Matrix (ι × κ) (ι × κ) ℂ) :
    endpoint H =
      ((Fintype.card κ : ℂ) * ((Fintype.card κ : ℂ)^2 - 1))⁻¹ •
        (∑ a : κ, ∑ b : κ, centeredKraus (ι := ι) a b * H * (centeredKraus (ι := ι) a b)ᴴ) := by
  rw [centeredKraus_sum, smul_smul]
  unfold endpoint
  congr 1
  have hd0 : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card κ ≠ 0)
  field_simp [hd0, denominator_ne_zero hd]

/-- A complex rank-one fixture with nonreal helper marginal, to certify index order. -/
def complexFixtureVector (i : Fin 2 × Fin 2) : ℂ :=
  if i.1 = 0 ∧ i.2 = 1 then Complex.I else 1

/-- Positive rank-one matrix used to check the complex partial-trace convention. -/
def complexFixture : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec complexFixtureVector (star complexFixtureVector)

theorem complexFixture_posSemidef : complexFixture.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem complexFixture_marginal_offdiag : partialTrace complexFixture 0 1 = 1 + Complex.I := by
  norm_num [partialTrace, complexFixture, complexFixtureVector, Matrix.vecMulVec,
    Fin.sum_univ_succ, Complex.star_def]

theorem complexFixture_endpoint_entry :
    endpoint complexFixture (0,0) (1,0) = (1 + 2 * Complex.I) / 3 := by
  norm_num [endpoint, partialTrace, lift, complexFixture, complexFixtureVector,
    Matrix.vecMulVec, Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply,
    Fin.sum_univ_succ, Complex.star_def]
  ring

theorem complexFixture_endpoint_posSemidef : (endpoint complexFixture).PosSemidef :=
  endpoint_posSemidef complexFixture_posSemidef (by decide)


end C003B
