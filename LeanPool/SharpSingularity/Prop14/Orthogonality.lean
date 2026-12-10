/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Prop14.Reduce
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The orthogonality identity (3)

For an integer matrix `A`, a modulus `q ≥ 1` and any weight `g` on `(ℤ/qℤ)^n`,

  `∑_x g(x) 1[A x ≡ 0 (q)] 1[xᵀ A x ≡ 0 (q²)] = q⁻¹ ∑_{k mod q} T_k(A)`,

  `T_k(A) = q^{-n} ∑_{x,y} g(x) e_q(yᵀ A x) e_{q²}(k xᵀ A x)`,

where `xᵀ A x` uses canonical representatives. The `y` sum forces `A x ≡ 0 (q)`, on which
`q ∣ xᵀ A x` and the `k` sum forces the second congruence.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Complex

variable {n : ℕ}

/-- `e_m(t) = exp(2πi t/m)` on `ℤ/mℤ`. -/
noncomputable abbrev eM (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ := ZMod.stdAddChar

/-- The integer quadratic form `xᵀ A x` at canonical representatives. -/
def quadForm (A : Matrix (Fin n) (Fin n) ℤ) {q : ℕ} (x : Fin n → ZMod q) : ℤ :=
  ∑ i, ∑ j, A i j * ((x i).val : ℤ) * ((x j).val : ℤ)

/-- The twisted Fourier form `T_k(A)` of (3), for a fixed matrix. -/
noncomputable def twistSum (A : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) [NeZero q]
    (g : (Fin n → ZMod q) → ℂ) (k : ZMod q) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, g x * eM q (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x)) *
    eM (q ^ 2) (((k.val : ℤ) * quadForm A x : ℤ) : ZMod (q ^ 2))

theorem addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

variable {q : ℕ} [NeZero q]

/-- Orthogonality of characters on `(ℤ/qℤ)^n`. -/
theorem sum_eM_dotProduct (v : Fin n → ZMod q) :
    ∑ y : Fin n → ZMod q, eM q (y ⬝ᵥ v) = if v = 0 then (q : ℂ) ^ n else 0 := by
  classical
  have h1 : ∀ y : Fin n → ZMod q, eM q (y ⬝ᵥ v) = ∏ i, eM q (y i * v i) := by
    intro y
    rw [dotProduct, addChar_map_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i t => eM q (t * v i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  split_ifs with hv
  · simp [hv]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem quadForm_cast (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ZMod q) :
    ((quadForm A x : ℤ) : ZMod q) = x ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x) := by
  unfold quadForm
  simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem dvd_quadForm {A : Matrix (Fin n) (Fin n) ℤ} {x : Fin n → ZMod q}
    (hx : A.map (Int.cast : ℤ → ZMod q) *ᵥ x = 0) : (q : ℤ) ∣ quadForm A x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, quadForm_cast, hx, dotProduct_zero]

/-- The `k` sum: for `q ∣ Q`, `∑_k e_{q²}(k Q) = q 1[q² ∣ Q]`. -/
theorem sum_eM_sq {Q : ℤ} (hQ : (q : ℤ) ∣ Q) :
    ∑ k : ZMod q, eM (q ^ 2) (((k.val : ℤ) * Q : ℤ) : ZMod (q ^ 2)) =
      if ((q : ℤ) ^ 2 ∣ Q) then (q : ℂ) else 0 := by
  classical
  obtain ⟨Q', rfl⟩ := hQ
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h1 : ∀ k : ZMod q, eM (q ^ 2) (((k.val : ℤ) * (q * Q') : ℤ) : ZMod (q ^ 2)) =
      eM q (k * (Q' : ZMod q)) := by
    intro k
    have : k * (Q' : ZMod q) = (((k.val : ℤ) * Q' : ℤ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp
  simp_rw [h1, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hiff : ((q : ℤ) ^ 2 ∣ q * Q') ↔ ((q : ℤ) ∣ Q') := by
    rw [pow_two]; exact mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (NeZero.ne q))
  simp only [hiff]
  split_ifs <;> simp

/-- **The orthogonality identity (3)**, pointwise in the matrix. -/
theorem orthogonality (A : Matrix (Fin n) (Fin n) ℤ) (g : (Fin n → ZMod q) → ℂ) :
    ∑ x, g x * (if A.map (Int.cast : ℤ → ZMod q) *ᵥ x = 0 ∧ (q : ℤ) ^ 2 ∣ quadForm A x
        then 1 else 0) = (q : ℂ)⁻¹ * ∑ k : ZMod q, twistSum A q g k := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold twistSum
  rw [← mul_sum, ← mul_assoc]
  have : ∀ k : ZMod q, ∑ x, ∑ y, g x * eM q (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x)) *
      eM (q ^ 2) (((k.val : ℤ) * quadForm A x : ℤ) : ZMod (q ^ 2)) =
      ∑ x, g x * eM (q ^ 2) (((k.val : ℤ) * quadForm A x : ℤ) : ZMod (q ^ 2)) *
        ∑ y, eM q (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod q) *ᵥ x)) := by
    intro k
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring
  simp_rw [this, sum_eM_dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul, ← mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : A.map (Int.cast : ℤ → ZMod q) *ᵥ x = 0
  · rw [ite_eq_left hx, sum_eM_sq (dvd_quadForm hx)]
    by_cases hQ : (q : ℤ) ^ 2 ∣ quadForm A x
    · rw [ite_eq_left ⟨hx, hQ⟩, ite_eq_left hQ]
      field_simp
    · rw [ite_eq_right (fun h => hQ h.2), ite_eq_right hQ]
      simp
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.1)]
    simp

end SharpSingularity
