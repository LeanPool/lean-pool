/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Fourier.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Auxiliary lemmas for `QStab.Fourier.Hypercontractive` (blueprint F4, F5)

Owner: worker W3. Everything lives in the namespace `QStab.HC`.

* Splitting off one coordinate: `ocons`, `E_option`, `T_option` (the cube `Option α → Bool` is
  `Bool × (α → Bool)`); transport along `α ≃ β`: `E_comp_equiv`, `T_comp_equiv`; the empty cube;
  and the induction principle `cube_induction` over finite index types (up to equivalence).
* Polynomial (root-free) forms of Cauchy–Schwarz, Hölder and Minkowski in `L²`, `L³` for `E`.
* The inductive steps `hc4_step`, `hc6_step` of Bonami's inequality: with `h = a + x_new b`,
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequalities
  `E_x (A + σ x B)^4 ≤ (A² + B²)²` (`σ² ≤ 1/3`) and `E_x (A + σ x B)^6 ≤ (A² + B²)³` (`σ² ≤ 1/5`),
  then Minkowski in `L²` (resp. `L³`) and the induction hypothesis; and the resulting
  inequalities `hc4_all`, `hc6_all` for every finite index type.
* Combinatorics for the Gaussian domination of Rademacher moments: the even part of
  `(z + β)^{2k}`, and `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`.
* The semigroup law `T_a T_b = T_{ab}` and the level bound `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²`.
-/

@[expose] public section

namespace QStab

open Finset

open scoped Nat

universe u v

namespace HC

/-! ## Splitting off one coordinate -/

section Split

variable {α : Type u}

/-- Prepend a value `c` for the new coordinate `none` of `Option α`. -/
def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

/-- `(Option α → Bool) ≃ Bool × (α → Bool)`. -/
def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Averaging over `Option α → Bool` = averaging over the new coordinate, then over `α → Bool`. -/
lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

/-- `T_ρ h = T_ρ a + ρ x_new T_ρ b` with `a, b` the two sections of `h` in the new coordinate. -/
lemma T_option (ρ : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T ρ h (ocons c x) = T ρ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
      ρ * sgn c * T ρ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x := by
  unfold T
  rw [sum_cube_option]
  simp only [Fintype.prod_option, ocons_none, ocons_some]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c <;> simp [kfac, sgn] <;> ring

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma T_comp_equiv (e : α ≃ β) (ρ : ℝ) (h : (β → Bool) → ℝ) (x : α → Bool) :
    T ρ (fun y : α → Bool => h (y ∘ e.symm)) x = T ρ h (x ∘ e.symm) := by
  unfold T
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => kfac ρ (x i) (y i))).symm

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

lemma T_of_isEmpty [IsEmpty α] (ρ : ℝ) (h : (α → Bool) → ℝ) (x : α → Bool) : T ρ h x = h x := by
  unfold T
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

end Split

/-- Induction over finite index types (with decidable equality), up to equivalence. -/
theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

/-! ## Cauchy–Schwarz, Hölder and Minkowski for `E` (polynomial forms) -/

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma eq_zero_of_E_nonpos {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : α → Bool) : f x = 0 := by
  by_contra hx
  have hlt : (fun _ => (0 : ℝ)) x < f x := lt_of_le_of_ne (hf x) (Ne.symm hx)
  have := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := f) hf x hlt
  rw [E_const] at this
  linarith

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

lemma E_finset_sum {κ : Type*} (s : Finset κ) (g : κ → (α → Bool) → ℝ) :
    E (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, E (g j) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz for `E`. -/
lemma E_mul_sq_le (u w : (α → Bool) → ℝ) :
    E (fun x => u x * w x) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := by
  unfold E
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Minkowski's inequality in `L²`: `‖u + w‖₂ ≤ ‖u‖₂ + ‖w‖₂` (squared). -/
lemma E_add_sq_le {u w : (α → Bool) → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 2) ≤ P ^ 2) (hw : E (fun x => w x ^ 2) ≤ Q ^ 2) :
    E (fun x => (u x + w x) ^ 2) ≤ (P + Q) ^ 2 := by
  have h1 : E (fun x => (u x + w x) ^ 2) =
      E (fun x => u x ^ 2) + 2 * E (fun x => u x * w x) + E (fun x => w x ^ 2) := by
    rw [show (fun x => (u x + w x) ^ 2) =
      (fun x => u x ^ 2 + 2 * (u x * w x) + w x ^ 2) from funext fun x => by ring,
      E_add, E_add, E_smul]
  have hw0 : 0 ≤ E (fun x => w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have h2 : E (fun x => u x * w x) ^ 2 ≤ (P * Q) ^ 2 := by
    calc _ ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := E_mul_sq_le u w
      _ ≤ P ^ 2 * Q ^ 2 := mul_le_mul hu hw hw0 (sq_nonneg _)
      _ = (P * Q) ^ 2 := by ring
  have h3 : E (fun x => u x * w x) ≤ P * Q := by
    nlinarith [mul_nonneg hP hQ]
  rw [h1]
  nlinarith

/-- Hölder's inequality `E[u² w] ≤ ‖u‖₃² ‖w‖₃` for `u, w ≥ 0`. -/
lemma E_sq_mul_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => u x ^ 2 * w x) ≤ P ^ 2 * Q := by
  rcases hP.eq_or_lt with rfl | hP'
  · have hz : ∀ x, u x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => u x ^ 3) (fun x => pow_nonneg (hu0 x) 3)
        (by simpa using hu) x
      simpa using this
    simp [hz, E_const]
  rcases hQ.eq_or_lt with rfl | hQ'
  · have hz : ∀ x, w x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => w x ^ 3) (fun x => pow_nonneg (hw0 x) 3)
        (by simpa using hw) x
      simpa using this
    simp [hz, E_const]
  -- AM-GM: `3 X² Y ≤ 2 X³ + Y³` with `X = Q u`, `Y = P w`.
  have key : ∀ x, 3 * P * Q ^ 2 * (u x ^ 2 * w x) ≤ 2 * Q ^ 3 * u x ^ 3 + P ^ 3 * w x ^ 3 := by
    intro x
    have hX := mul_nonneg hQ (hu0 x)
    have hY := mul_nonneg hP (hw0 x)
    nlinarith [mul_nonneg (sq_nonneg (Q * u x - P * w x)) (add_nonneg (add_nonneg hX hX) hY)]
  have h1 := E_mono key
  rw [E_smul, E_add, E_smul, E_smul] at h1
  have h2 : 3 * P * Q ^ 2 * E (fun x => u x ^ 2 * w x) ≤ 3 * P * Q ^ 2 * (P ^ 2 * Q) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * Q ^ 3)
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 3)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Minkowski's inequality in `L³`: `‖u + w‖₃ ≤ ‖u‖₃ + ‖w‖₃` (cubed), for `u, w ≥ 0`. -/
lemma E_add_cube_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => (u x + w x) ^ 3) ≤ (P + Q) ^ 3 := by
  have h1 : E (fun x => (u x + w x) ^ 3) = E (fun x => u x ^ 3) +
      3 * E (fun x => u x ^ 2 * w x) + 3 * E (fun x => w x ^ 2 * u x) + E (fun x => w x ^ 3) := by
    rw [show (fun x => (u x + w x) ^ 3) = (fun x => u x ^ 3 + 3 * (u x ^ 2 * w x) +
      3 * (w x ^ 2 * u x) + w x ^ 3) from funext fun x => by ring,
      E_add, E_add, E_add, E_smul, E_smul]
  have h2 := E_sq_mul_le hu0 hw0 hP hQ hu hw
  have h3 := E_sq_mul_le hw0 hu0 hQ hP hw hu
  rw [h1]
  nlinarith

end Ineq

/-! ## Bonami's inequality for `p = 4, 6` -/

section Bonami

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- An even moment of `T_σ h` on `Option α`, split over the new coordinate. -/
lemma E_T_pow_option (σ : ℝ) (h : (Option α → Bool) → ℝ) (n : ℕ) :
    E (fun x => T σ h x ^ n) = E (fun x =>
      ((T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n +
       (T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x -
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  rw [T_option, T_option]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- `‖h‖₂² = ‖a‖₂² + ‖b‖₂²` for the sections `a, b` of `h` in the new coordinate. -/
lemma E_sq_option (h : (Option α → Bool) → ℝ) :
    E (fun x => h x ^ 2) = E (fun x => ((h (ocons true x) + h (ocons false x)) / 2) ^ 2) +
      E (fun x => ((h (ocons true x) - h (ocons false x)) / 2) ^ 2) := by
  rw [E_option, E_half_add, ← E_add]
  congr 1
  funext x
  ring

lemma hc4_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 4) ≤ E (fun x => g x ^ 2) ^ 2)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 2) ≤ E (fun x => a x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 2) = (fun x => T σ a x ^ 4) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 2) ≤ E (fun x => b x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 2) = (fun x => T σ b x ^ 4) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 2) := by
        -- two-point inequality: `A⁴ + 6σ²A²B² + σ⁴B⁴ ≤ (A² + B²)²`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        nlinarith [mul_nonneg (mul_nonneg hA2 hB2) (by linarith : (0 : ℝ) ≤ 2 - 6 * σ ^ 2),
          mul_nonneg (pow_nonneg hB2 2) (by nlinarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 2)]
    _ ≤ _ := E_add_sq_le (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _)
          hA hB

lemma hc6_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 6) ≤ E (fun x => g x ^ 2) ^ 3)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 3) ≤ E (fun x => a x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 3) = (fun x => T σ a x ^ 6) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 3) ≤ E (fun x => b x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 3) = (fun x => T σ b x ^ 6) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 3) := by
        -- two-point inequality: `A⁶ + 15σ²A⁴B² + 15σ⁴A²B⁴ + σ⁶B⁶ ≤ (A² + B²)³`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 25 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 125 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hA2 2) hB2)
            (by linarith : (0 : ℝ) ≤ 3 - 15 * σ ^ 2),
          mul_nonneg (mul_nonneg hA2 (pow_nonneg hB2 2))
            (by linarith : (0 : ℝ) ≤ 3 - 15 * (σ ^ 2) ^ 2),
          mul_nonneg (pow_nonneg hB2 3) (by linarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 3)]
    _ ≤ _ := E_add_cube_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _) hA hB

end Bonami

/-- Bonami's inequality `E (T_σ h)^4 ≤ (E h²)²` for `σ² ≤ 1/3`, on every finite index type. -/
theorem hc4_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 4) = (fun x => T σ h (x ∘ e.symm) ^ 4)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 4), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc4_step hσ ih h

/-- Bonami's inequality `E (T_σ h)^6 ≤ (E h²)³` for `σ² ≤ 1/5`, on every finite index type. -/
theorem hc6_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 6) = (fun x => T σ h (x ∘ e.symm) ^ 6)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 6), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc6_step hσ ih h

/-! ## Semigroup law and the level bound -/

section Semigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The semigroup law `T_a ∘ T_b = T_{ab}`. -/
lemma T_T (a b : ℝ) (h : (ι → Bool) → ℝ) (x : ι → Bool) : T a (T b h) x = T (a * b) h x := by
  rw [fourier_expansion (T a (T b h)) x, fourier_expansion (T (a * b) h) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T, fc_T, mul_pow]
  ring

/-- `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²` for `h` supported on Fourier levels `≥ d` and `τ² ≤ 1`. -/
lemma E_T_sq_le_of_level {τ : ℝ} (hτ : τ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T τ h x ^ 2) ≤ (τ ^ 2) ^ d * E (fun x => h x ^ 2) := by
  rw [show (fun x => T τ h x ^ 2) = (fun x => T τ h x * T τ h x) from funext fun x => by ring,
    show (fun x => h x ^ 2) = (fun x => h x * h x) from funext fun x => by ring,
    plancherel, plancherel, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fc_T]
  by_cases hS : S.card < d
  · rw [hd S hS]
    simp
  · have hp : (τ ^ 2) ^ S.card ≤ (τ ^ 2) ^ d :=
      pow_le_pow_of_le_one (sq_nonneg τ) hτ (not_lt.mp hS)
    calc τ ^ S.card * fc h S * (τ ^ S.card * fc h S) = (τ ^ 2) ^ S.card * (fc h S * fc h S) := by
          rw [← pow_mul, mul_comm 2 S.card, pow_mul]
          ring
      _ ≤ (τ ^ 2) ^ d * (fc h S * fc h S) := mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)

end Semigroup

/-! ## Combinatorics for Rademacher moments -/

section Comb

lemma sum_range_even_odd (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), f m =
      ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f (2 * j)) (k + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ring

/-- The even part of `(z + β)^{2k}`: `((z+β)^{2k} + (z-β)^{2k})/2 = Σ_j C(2k,2j) β^{2j} z^{2k-2j}`.
-/
lemma even_part_pow (z β : ℝ) (k : ℕ) :
    ((z + β) ^ (2 * k) + (z - β) ^ (2 * k)) / 2 =
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z ^ (2 * (k - j)) := by
  have h1 : (z + β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), β ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [add_comm, add_pow]
  have h2 : (z - β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), (-β) ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div, sum_range_even_odd]
  have hodd : ∀ j ∈ range k, (β ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ) + (-β) ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ)) / 2 = 0 := by
    intro j _
    rw [Odd.neg_pow ⟨j, rfl⟩]
    ring
  rw [Finset.sum_eq_zero hodd, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Even.neg_pow ⟨j, by ring⟩, show 2 * k - 2 * j = 2 * (k - j) by omega]
  ring

lemma factorial_two_mul_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `C(2k,2j) (2j-1)!! (2k-2j-1)!! = C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_eq (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ = k.choose j * (2 * k - 1)‼ := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * k by omega)
  rw [show 2 * k - 2 * j = 2 * (k - j) by omega, factorial_two_mul_eq, factorial_two_mul_eq,
    factorial_two_mul_eq] at hfac
  have hk := Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k * j ! * (k - j)! by positivity)
  calc 2 ^ k * j ! * (k - j)! * ((2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼)
      = (2 * k).choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) *
          (2 ^ (k - j) * (k - j)! * (2 * (k - j) - 1)‼) := by rw [hpow]; ring
    _ = 2 ^ k * k ! * (2 * k - 1)‼ := hfac
    _ = 2 ^ k * j ! * (k - j)! * (k.choose j * (2 * k - 1)‼) := by rw [← hk]; ring

/-- The coefficient comparison `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_le (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼ ≤ k.choose j * (2 * k - 1)‼ := by
  rw [← choose_mul_dfac_eq k j hj]
  have h1 : 1 ≤ (2 * j - 1)‼ := Nat.doubleFactorial_pos _
  calc (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼
      = (2 * k).choose (2 * j) * 1 * (2 * (k - j) - 1)‼ := by ring
    _ ≤ (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ := by gcongr

end Comb

section EvenPart

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- `E[((z+β)^{2k} + (z-β)^{2k})/2] = Σ_j C(2k,2j) β^{2j} E z^{2k-2j}`. -/
lemma E_even_part (z : (α → Bool) → ℝ) (β : ℝ) (k : ℕ) :
    E (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) =
      ∑ j ∈ range (k + 1),
        ((2 * k).choose (2 * j) * β ^ (2 * j)) * E (fun x => z x ^ (2 * (k - j))) := by
  rw [show (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) = (fun x =>
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z x ^ (2 * (k - j))) from
      funext fun x => even_part_pow (z x) β k, E_finset_sum]
  simp only [E_smul]

end EvenPart

end HC

end QStab
