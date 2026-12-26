/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.Parameter
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Tactic.Ring

/-!
# The finite field construction

At a site (x, y) with x nonzero, evaluate a binary linear functional at ax + (b − cx)y.
Summing over y leaves only the terms with b = cx.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs
open Finset
noncomputable section
variable {F : Type} [Field F] [Algebra (ZMod 2) F]
variable (L : F →ₗ[ZMod 2] ZMod 2)

/-- Positions are indexed by pairs of field elements with nonzero first entry. -/
abbrev Site (F : Type) [Zero F] := {x : F // x ≠ 0} × F

/-- The binary coordinate at a site for a given parameter triple. -/
def form (v : F × F × F) (p : Site F) :=
  L (v.1 * p.1.val + (v.2.1 - v.2.2 * p.1.val) * p.2)

/-- The linear map sending a parameter triple to its word. -/
def table {n : ℕ} (e : Fin n ≃ Site F) :
    (F × F × F) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v i := form L v (e i)
  map_add' v w := by
    funext i
    simp only [form, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [← L.map_add]
    congr 1
    ring
  map_smul' r v := by
    funext i
    simp only [form, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    rw [← L.map_smul]
    simp only [smul_add, smul_sub, ← smul_mul_assoc]

variable [Fintype F] (nz : ∃ z, L z = 1)
include nz

section
variable [DecidableEq F]

private lemma orth (b : F) :
    ∑ y, sign (L (b * y)) = if b = 0 then (Fintype.card F : ℤ) else 0 := by
  let g : F →+ ZMod 2 := ⟨⟨fun y => L (b * y), by simp⟩, by simp [mul_add]⟩
  have h : (∀ y, g y = 0) ↔ b = 0 := by
    constructor
    · intro e
      by_contra ne
      obtain ⟨z, hz⟩ := nz
      have no : L (b * (b⁻¹ * z)) = 0 := e _
      rw [mul_inv_cancel_left₀ ne, hz] at no
      exact one_ne_zero no
    · rintro rfl y
      change L (0 * y) = 0
      simp
  exact (orthogonal g).trans (by simp only [h])

private lemma inner (a b c x : F) : (∑ y : F, sign (L (a * x + (b - c * x) * y))) =
    if b = c * x then sign (L (a * x)) * (Fintype.card F : ℤ) else 0 := by
  simp only [map_add, sign_add, ← mul_sum, orth L nz, sub_eq_zero, mul_ite, mul_zero]

private lemma express {n : ℕ} (e : Fin n ≃ Site F) (a b c : F) :
    (n : ℤ) - 2 * wt (table L e (a, b, c)) =
      ∑ x ∈ univ.erase (0 : F),
        if b = c * x then sign (L (a * x)) * (Fintype.card F : ℤ) else 0 := by
  have eval (w : Fin n → ZMod 2) : (∑ i, sign (w i)) = (n : ℤ) - 2 * wt w := by
    have bit (i : Fin n) :
        sign (w i) = 1 - (if w i ≠ 0 then 2 else 0 : ℤ) := by
      by_cases h : w i = 0 <;> simp [sign, h]
    simp only [bit, sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, card_univ, Fintype.card_fin, wt]
    ring
  rw [← eval]
  let f (p : Site F) := sign (form L (a, b, c) p)
  change (∑ i, f (e i)) = _
  rw [Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [f, form, inner L nz]
  exact (Finset.sum_subtype (p := fun x : F => x ≠ 0) (univ.erase 0)
    (by simp) (fun x => if b = c * x then sign (L (a * x)) * (Fintype.card F : ℤ) else 0)).symm

private lemma missing (a : F) (ha : a ≠ 0) :
    (∑ x ∈ univ.erase (0 : F), sign (L (a * x))) = -1 := by
  have r := sum_erase_add (f := fun x : F => sign (L (a * x))) univ (mem_univ (0 : F))
  rw [orth L nz, ite_eq_right ha, mul_zero, map_zero] at r
  have z : sign 0 = 1 := by simp [sign]
  rw [z] at r
  omega

end

theorem evaluate {n : ℕ} (e : Fin n ≃ Site F) (a b c : F)
    (ne : (a, b, c) ≠ (0 : F × F × F)) :
    let v := (n : ℤ) - 2 * wt (table L e (a, b, c))
    let t := (Fintype.card F : ℤ)
    v = 0 ∨ v ^ 2 = t ^ 2 := by
  classical
  dsimp only
  rw [express L nz]
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      have ha : a ≠ 0 := fun h => ne (by rw [h]; rfl)
      right
      simp only [zero_mul, ↓reduceIte, ← sum_mul, missing L nz a ha]
      simp
    left
    simp [hb]
  · have eq (x : F) : b = c * x ↔ b / c = x := by
      rw [div_eq_iff hc, mul_comm x]
    simp only [eq, Finset.sum_ite_eq]
    split
    · right
      unfold sign
      split <;> ring
    · exact .inl rfl

theorem realized {n : ℕ} (e : Fin n ≃ Site F) (z : F) (hz : z ≠ 0) :
    let B := fun a b c : F => (n : ℤ) - 2 * wt (table L e (a, b, c))
    B 0 z z = (Fintype.card F : ℤ) ∧ B 0 z 0 = 0 ∧ B z 0 0 = -(Fintype.card F : ℤ) := by
  classical
  dsimp only
  have eq (x : F) : z = z * x ↔ x = 1 := by
    constructor
    · intro h
      apply mul_left_cancel₀ hz
      rw [mul_one]
      exact h.symm
    · rintro rfl
      simp
  rw [express L nz, express L nz, express L nz]
  refine ⟨?_, ?_, ?_⟩
  · simp only [eq, Finset.sum_ite_eq']
    simp [sign]
  · simp [hz]
  · simp only [zero_mul, ↓reduceIte, ← sum_mul, missing L nz z hz]
    simp

omit [Fintype F] in
theorem separate (x : F) (h : ∀ a, L (a * x) = 0) : x = 0 := by
  by_contra ne
  obtain ⟨z, hz⟩ := nz
  have eq := h (z / x)
  rw [div_mul_cancel₀ _ ne, hz] at eq
  exact one_ne_zero eq

theorem table_inj {n : ℕ} (e : Fin n ≃ Site F) (size : Fintype.card F < n) :
    Function.Injective (table L e) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a, b, c⟩ h
  by_contra bad
  have w := evaluate L nz e a b c bad
  rw [h, show wt (0 : Fin n → ZMod 2) = 0 by simp [wt]] at w
  simp only [Nat.cast_zero, mul_zero, sub_zero, sq_eq_sq_iff_eq_or_eq_neg] at w
  omega

end
end LeanPool.ShortBinaryCodes.General.Pairs
