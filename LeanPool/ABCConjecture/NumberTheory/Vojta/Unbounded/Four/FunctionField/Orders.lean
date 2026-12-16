/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.PlaceOrder
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.PrimeIdealValuation

/-!
# Residue maps for places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace Place

variable {F : Type} [Field F] [Algebra K F] (P : Place F) {x y : F} {a : K}

variable [IsCurve F]

theorem van_sub_res (hx : P.Reg x) : P.Van (x - algebraMap K F (P.res x)) := by
  rw [res, ite_eq_left hx]
  exact Classical.epsilon_spec (PlaceTheory.residue P hx)

theorem res_eq_iff (hx : P.Reg x) :
    P.res x = a ↔ P.Van (x - algebraMap K F a) :=
  ⟨by rintro rfl; exact P.van_sub_res hx, P.res_eq_of_van_sub⟩

theorem value_eq_iff_van :
    P.value x = some a ↔ P.Van (x - algebraMap K F a) := by
  rw [value_eq_some_iff]
  exact ⟨fun ⟨hx,h⟩ => (P.res_eq_iff hx).mp h,
    fun h => ⟨P.reg_of_van_sub h, P.res_eq_of_van_sub h⟩⟩

theorem res_eq_zero_iff (hx : P.Reg x) : P.res x = 0 ↔ P.Van x := by
  rw [P.res_eq_iff hx, map_zero, sub_zero]

theorem res_add (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x + y) = P.res x + P.res y := by
  apply P.res_eq_of_van_sub
  rw [map_add, add_sub_add_comm]
  exact P.van_add (P.van_sub_res hx) (P.van_sub_res hy)


theorem res_mul (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x * y) = P.res x * P.res y := by
  apply P.res_eq_of_van_sub
  let a := algebraMap K F (P.res x)
  let b := algebraMap K F (P.res y)
  rw [map_mul]
  change P.Van (x * y - a * b)
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact P.van_add (P.van_mul hx (P.van_sub_res hy))
    (P.van_mul (P.reg_algebraMap _) (P.van_sub_res hx))

/-- The residue hom. -/
def resHom : P.O →ₐ[K] K where
  toFun z := P.res z
  map_zero' := P.res_zero
  map_one' := P.res_one
  map_add' z w := P.res_add z.property w.property
  map_mul' z w := P.res_mul z.property w.property
  commutes' := P.res_algebraMap

@[simp] theorem resHom_apply (z : P.O) : P.resHom z = P.res z := rfl

theorem res_ne_zero_iff : P.res x ≠ 0 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  constructor
  · intro h
    have hx := P.reg_of_res_ne h
    rw [Ne, P.res_eq_zero_iff hx, Van, not_or] at h
    exact ⟨h.1, le_antisymm (not_lt.mp h.2) hx⟩
  · rintro ⟨hx, he⟩
    rw [Ne, P.res_eq_zero_iff he.ge, P.van_iff hx, he]
    exact lt_irrefl _

@[simp] theorem res_neg (x : F) : P.res (-x) = -P.res x := by
  by_cases hx : P.Reg x
  · exact map_neg P.resHom ⟨x, hx⟩
  rw [P.res_eq_zero_of_not_reg (mt P.reg_neg.mp hx),
    P.res_eq_zero_of_not_reg hx, neg_zero]

theorem res_sub (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x - y) = P.res x - P.res y :=
  map_sub P.resHom ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem res_inv (x : F) : P.res x⁻¹ = (P.res x)⁻¹ := by
  by_cases hx : P.res x = 0
  · rw [hx, inv_zero]
    by_contra h
    exact ((P.res_ne_zero_iff).mpr (by simpa using P.res_ne_zero_iff.mp h)) hx
  obtain ⟨hx', he⟩ := P.res_ne_zero_iff.mp hx
  apply eq_inv_of_mul_eq_one_left
  rw [← P.res_mul (P.reg_inv_iff.mpr he.le) he.ge, inv_mul_cancel₀ hx', res_one]

theorem res_div (hx : P.Reg x) (hy : P.ord y ≤ 0) :
    P.res (x / y) = P.res x / P.res y := by
  rw [div_eq_mul_inv, P.res_mul hx (P.reg_inv_iff.mpr hy), res_inv, div_eq_mul_inv]

theorem res_pow (x : F) (n : ℕ) : P.res (x ^ n) = P.res x ^ n := by
  by_cases hx : P.Reg x
  · exact map_pow P.resHom ⟨x, hx⟩ n
  rcases n with _ | n
  · simp
  rw [P.res_eq_zero_of_not_reg hx, zero_pow (Nat.succ_ne_zero _)]
  apply P.res_eq_zero_of_not_reg
  rw [Reg, ord_pow, not_le]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos _)) (not_le.mp hx)


theorem res_aeval (hx : P.Reg x) (p : Polynomial K) :
    P.res (Polynomial.aeval x p) = p.eval (P.res x) := by
  let z : P.O := ⟨x, hx⟩
  change P.res (Polynomial.aeval (P.O.val z) p) = _
  rw [Polynomial.aeval_algHom_apply]
  exact (Polynomial.aeval_algHom_apply P.resHom z p).symm

omit [IsCurve F] in
theorem reg_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.Reg (MvPolynomial.aeval f p) := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.Reg (MvPolynomial.aeval (fun i => P.O.val (g i)) p)
  rw [← MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval g p).property

theorem res_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.res (MvPolynomial.aeval f p) = MvPolynomial.eval (P.res ∘ f) p := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.res (MvPolynomial.aeval (fun i => P.O.val (g i)) p) = _
  rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  exact MvPolynomial.comp_aeval_apply g P.resHom p

theorem res_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.res (∑ i ∈ s, f i) = ∑ i ∈ s, P.res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert h, Finset.sum_insert h, P.res_add hi (P.reg_sum hs), ih hs]


end Place

end OAI.NumberTheory.Vojta.Unbounded.Four
