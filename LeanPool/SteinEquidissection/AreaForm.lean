/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool.
The port extracts these declarations into a separate importable module. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-! # The alternating area form on a pair of coordinates -/

@[expose] public section

namespace SteinEquidissection

/-- The standard area form `ω((x₁, y₁), (x₂, y₂)) = x₁ y₂ - x₂ y₁` on `K²`. -/
def areaForm {K : Type*} [CommRing K] (p q : K × K) : K :=
  p.1 * q.2 - q.1 * p.2

variable {K : Type*}

section AreaForm

variable [CommRing K]

theorem areaForm_self (a : K × K) : areaForm a a = 0 := by
  simp only [areaForm]; ring

theorem areaForm_swap (a b : K × K) : areaForm b a = -areaForm a b := by
  simp only [areaForm]; ring

theorem areaForm_zero_left (a : K × K) : areaForm 0 a = 0 := by
  simp [areaForm]

theorem areaForm_zero_right (a : K × K) : areaForm a 0 = 0 := by
  simp [areaForm]

theorem areaForm_neg_left (a b : K × K) : areaForm (-a) b = -areaForm a b := by
  simp only [areaForm, Prod.fst_neg, Prod.snd_neg]; ring

theorem areaForm_neg_right (a b : K × K) : areaForm a (-b) = -areaForm a b := by
  simp only [areaForm, Prod.fst_neg, Prod.snd_neg]; ring

theorem areaForm_add_left (a b c : K × K) : areaForm (a + b) c = areaForm a c + areaForm b c := by
  simp only [areaForm, Prod.fst_add, Prod.snd_add]; ring

theorem areaForm_add_right (a b c : K × K) :
    areaForm a (b + c) = areaForm a b + areaForm a c := by
  simp only [areaForm, Prod.fst_add, Prod.snd_add]; ring

theorem areaForm_sub_left (a b c : K × K) : areaForm (a - b) c = areaForm a c - areaForm b c := by
  simp only [areaForm, Prod.fst_sub, Prod.snd_sub]; ring

theorem areaForm_sub_right (a b c : K × K) :
    areaForm a (b - c) = areaForm a b - areaForm a c := by
  simp only [areaForm, Prod.fst_sub, Prod.snd_sub]; ring

theorem areaForm_smul_left (c : K) (a b : K × K) : areaForm (c • a) b = c * areaForm a b := by
  simp only [areaForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem areaForm_smul_right (c : K) (a b : K × K) : areaForm a (c • b) = c * areaForm a b := by
  simp only [areaForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem areaForm_sum_left {ι : Type*} (s : Finset ι) (x : ι → K × K) (b : K × K) :
    areaForm (∑ i ∈ s, x i) b = ∑ i ∈ s, areaForm (x i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [areaForm_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, areaForm_add_left, ih]

theorem areaForm_sum_right {ι : Type*} (s : Finset ι) (a : K × K) (x : ι → K × K) :
    areaForm a (∑ i ∈ s, x i) = ∑ i ∈ s, areaForm a (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [areaForm_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, areaForm_add_right, ih]

/-- The three-term (Plücker) identity for the area form. -/
theorem areaForm_three_term (a a' w : K × K) :
    areaForm a w • a' = areaForm a' w • a + areaForm a a' • w := by
  ext <;> simp only [areaForm, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] <;> ring

/-- Coordinates in a unimodular basis `a, b`. -/
theorem eq_smul_add_smul_of_areaForm_eq_one {a b : K × K} (hab : areaForm a b = 1) (x : K × K) :
    x = areaForm x b • a + areaForm a x • b := by
  have h1 : areaForm a b • x = areaForm x b • a + areaForm a x • b := by
    ext <;> simp only [areaForm, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] <;> ring
  rwa [hab, one_smul] at h1

/-- The area form in coordinates with respect to a unimodular basis `a, b`. -/
theorem areaForm_eq_of_areaForm_eq_one {a b : K × K} (hab : areaForm a b = 1) (x y : K × K) :
    areaForm x y = areaForm x b * areaForm a y - areaForm a x * areaForm y b := by
  have h : areaForm x y * areaForm a b =
      areaForm x b * areaForm a y - areaForm a x * areaForm y b := by
    simp only [areaForm]; ring
  rwa [hab, mul_one] at h

theorem areaForm_smul_add_smul (a b : K × K) (s t s' t' : K) :
    areaForm (s • a + t • b) (s' • a + t' • b) = (s * t' - t * s') * areaForm a b := by
  simp only [areaForm, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

end AreaForm

end SteinEquidissection
