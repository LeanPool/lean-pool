/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Orders and residue representatives at places
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace Place

variable {F : Type} [Field F] [Algebra K F] (P : Place F) {x y : F}

attribute [simp] ord_zero ord_algebraMap

@[ext (iff := false)] theorem ext {P Q : Place F} (h : ∀ z, P.ord z = Q.ord z) :
    P = Q := by
  cases P; cases Q
  congr
  exact funext h

@[simp] theorem ord_one : P.ord 1 = 0 := by simpa using P.ord_algebraMap 1


theorem ord_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    P.ord (algebraMap K F a * x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [P.ord_mul ((map_ne_zero _).mpr ha) h, P.ord_algebraMap, zero_add]

theorem ord_smul {a : K} (ha : a ≠ 0) (x : F) : P.ord (a • x) = P.ord x := by
  simpa only [Algebra.smul_def] using P.ord_C_mul ha x

@[simp] theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  simpa using P.ord_C_mul (a := -1) (by simp) x

@[simp] theorem ord_inv (x : F) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this
  omega

theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]

theorem ord_pow (x : F) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, P.ord_mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

theorem ord_zpow (x : F) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  cases n with
  | ofNat n => simpa using P.ord_pow x n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow, ← neg_mul]; rfl

theorem ne_zero_of_ord_ne (h : P.ord x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h P.ord_zero

theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ P.ord x = n := by
  obtain ⟨t, ht⟩ := P.exists_ord_one
  have ht' : t ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  exact ⟨t ^ n, zpow_ne_zero _ ht', by rw [ord_zpow, ht, mul_one]⟩

theorem min_ord_sub_le (h : x - y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [ord_neg] using P.min_ord_le h

theorem add_ne_zero_of_ord_ne (h : P.ord x ≠ P.ord y) : x + y ≠ 0 := by
  intro h0
  exact h (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])

theorem ord_add_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x + y) = P.ord x := by
  have := P.min_ord_le (P.add_ne_zero_of_ord_ne hlt.ne)
  have hx' : x + y - y ≠ 0 := by simpa using hx
  have h := P.min_ord_sub_le hx'
  rw [add_sub_cancel_right] at h
  omega

theorem ord_sub_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x - y) = P.ord x := by
  rw [sub_eq_add_neg]
  exact P.ord_add_of_lt hx (by rwa [ord_neg])

theorem ord_add_eq_min (hx : x ≠ 0) (hy : y ≠ 0) (h : P.ord x ≠ P.ord y) :
    P.ord (x + y) = min (P.ord x) (P.ord y) := by
  rcases h.lt_or_gt with h | h
  · rw [P.ord_add_of_lt hx h, min_eq_left h.le]
  · rw [add_comm, P.ord_add_of_lt hy h, min_eq_right h.le]

/-! ## Valuation ring -/

theorem reg_zero : P.Reg 0 := P.ord_zero.ge

theorem reg_algebraMap (a : K) : P.Reg (algebraMap K F a) :=
  (P.ord_algebraMap a).ge

theorem reg_one : P.Reg 1 := P.ord_one.ge


theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact le_trans (le_min hx hy) (P.min_ord_le h)

theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  rw [Reg, P.ord_mul h1 h2]
  exact add_nonneg hx hy

theorem reg_neg : P.Reg (-x) ↔ P.Reg x := by simp [Reg]

theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x - y) := by
  rw [sub_eq_add_neg]
  exact P.reg_add hx (P.reg_neg.mpr hy)

theorem reg_inv_iff : P.Reg x⁻¹ ↔ P.ord x ≤ 0 := by simp [Reg]

theorem reg_div_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.Reg (x / y) ↔ P.ord y ≤ P.ord x := by
  rw [Reg, P.ord_div hx hy, sub_nonneg]

/-- Ring of functions regular here. -/
def O : Subalgebra K F where
  carrier := {x | P.Reg x}
  zero_mem' := P.reg_zero
  one_mem' := P.reg_one
  mul_mem' := P.reg_mul
  add_mem' := P.reg_add
  algebraMap_mem' := P.reg_algebraMap

/-- The valuation subring of functions regular at the place. -/
def valSub : ValuationSubring F where
  toSubring := P.O.toSubring
  mem_or_inv_mem' x := (le_total 0 (P.ord x)).imp id P.reg_inv_iff.mpr

theorem mem_O : x ∈ P.O ↔ P.Reg x := .rfl

theorem mem_valSub : x ∈ P.valSub ↔ P.Reg x := .rfl

theorem valSub_ne_top : P.valSub ≠ ⊤ := by
  obtain ⟨z, -, hz⟩ := P.exists_ord_eq (-1)
  intro h
  have : z ∈ P.valSub := by rw [h]; trivial
  rw [mem_valSub, Reg, hz] at this
  omega

theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x ^ n) :=
  P.O.pow_mem hx n

theorem reg_aeval (hx : P.Reg x) (p : Polynomial K) : P.Reg (Polynomial.aeval x p) :=
  (Algebra.adjoin_le <| Set.singleton_subset_iff.mpr (P.mem_O.mpr hx))
    (Polynomial.aeval_mem_adjoin_singleton K x)

variable {ι : Type*}

theorem reg_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.Reg (∑ i ∈ s, f i) := P.O.sum_mem hf


theorem reg_of_isIntegral {S : Subalgebra K F} (h : S ≤ P.O) (hx : IsIntegral S x) :
    P.Reg x := by
  have hint : IsIntegral P.O x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap P.O F) hx
  change IsIntegral P.valSub x at hint
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact u.property


/-! ## Vanishing and residue -/

@[simp] theorem van_zero : P.Van 0 := .inl rfl

theorem van_iff (hx : x ≠ 0) : P.Van x ↔ 0 < P.ord x :=
  or_iff_right hx

theorem reg_of_van (hx : P.Van x) : P.Reg x := by
  rcases hx with rfl | hx
  · exact P.reg_zero
  exact hx.le

theorem van_add (hx : P.Van x) (hy : P.Van y) : P.Van (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h : x + y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min ((P.van_iff hx0).mp hx) ((P.van_iff hy0).mp hy))
    (P.min_ord_le h))

theorem van_mul (hx : P.Reg x) (hy : P.Van y) : P.Van (x * y) := by
  by_cases h : x * y = 0
  · exact .inl h
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine .inr ?_
  rw [P.ord_mul hx' hy']
  exact add_pos_of_nonneg_of_pos hx ((P.van_iff hy').mp hy)

@[simp] theorem van_neg : P.Van (-x) ↔ P.Van x := by simp [Van]

theorem van_sub (hx : P.Van x) (hy : P.Van y) : P.Van (x - y) := by
  rw [sub_eq_add_neg]
  exact P.van_add hx (P.van_neg.mpr hy)


variable {a : K}

@[simp] theorem van_algebraMap : P.Van (algebraMap K F a) ↔ a = 0 := by simp [Van]

theorem reg_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.Reg x := by
  simpa using P.reg_add (P.reg_of_van h) (P.reg_algebraMap a)

theorem res_eq_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.res x = a := by
  have h' : P.Van (x - algebraMap K F (P.res x)) := by
    rw [res, ite_eq_left (P.reg_of_van_sub h)]
    exact Classical.epsilon_spec (p := fun b => P.Van (x - algebraMap K F b)) ⟨a, h⟩
  rw [← sub_eq_zero, ← P.van_algebraMap, map_sub]
  simpa using P.van_sub h h'

@[simp] theorem res_algebraMap (a : K) : P.res (algebraMap K F a) = a :=
  P.res_eq_of_van_sub (by simp)

@[simp] theorem res_zero : P.res 0 = 0 := by simpa using P.res_algebraMap 0

@[simp] theorem res_one : P.res 1 = 1 := by simpa using P.res_algebraMap 1

theorem value_eq_some (hx : P.Reg x) : P.value x = some (P.res x) :=
  ite_eq_left hx

@[simp] theorem value_eq_none_iff : P.value x = none ↔ P.ord x < 0 := by
  simp [value]

theorem value_eq_some_iff : P.value x = some a ↔ P.Reg x ∧ P.res x = a := by
  by_cases h : 0 ≤ P.ord x <;> simp [value, Reg, h]


@[simp] theorem value_algebraMap (a : K) : P.value (algebraMap K F a) = some a := by
  simp [value_eq_some_iff]

theorem res_eq_zero_of_not_reg (hx : ¬ P.Reg x) : P.res x = 0 := ite_eq_right hx

theorem reg_of_res_ne (hx : P.res x ≠ 0) : P.Reg x :=
  of_not_not fun h => hx (P.res_eq_zero_of_not_reg h)

end Place

namespace Place

variable {F : Type} [Field F] [Algebra K F]

theorem ext_of_reg_imp {P Q : Place F} (h : ∀ z, P.Reg z → Q.Reg z) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq 1
  have scale (z : F) : Q.ord z = P.ord z * Q.ord t := by
    by_cases hz : z = 0
    · simp [hz]
    let y := z / (t ^ P.ord z)
    have htz := zpow_ne_zero (P.ord z) ht0
    have py : P.ord y = 0 := by
      rw [show y = _ / _ from rfl, P.ord_div hz htz, ord_zpow, ht, mul_one, sub_self]
    have qy := le_antisymm (Q.reg_inv_iff.mp (h _ (P.reg_inv_iff.mpr py.le))) (h _ py.ge)
    unfold y at qy
    rw [Q.ord_div hz htz, ord_zpow, sub_eq_zero] at qy
    exact qy
  obtain ⟨u, hu⟩ := Q.exists_ord_one
  have htq : Q.ord t = 1 := by
    have hd : Q.ord t ∣ 1 := ⟨P.ord u, by rw [mul_comm, ← scale, hu]⟩
    have hq : 0 ≤ Q.ord t := h _ (by rw [Reg, ht]; decide)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hh | hh <;> omega
  exact ext fun z => by rw [scale z, htq, mul_one]

end Place

end OAI.NumberTheory.Vojta.Unbounded.Four
