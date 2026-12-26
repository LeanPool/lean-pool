/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.CayleyNondiagonalizability.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Quadratic-character calculations over finite fields

Supplies characteristic, counting, and quadratic-character facts for the reduction.
-/

@[expose] public section

namespace Razafimahatratra2612

section FieldPrelims

variable {F : Type*} [Field F] [Fintype F]

lemma card_ge_three {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) : 3 ≤ Fintype.card F := by
  omega

lemma card_odd {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) : Fintype.card F % 2 = 1 := by
  omega

lemma ringChar_ne_two (hq : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

lemma two_ne_zero_of_mod4 (hq : Fintype.card F % 4 = 3) : (2 : F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two hq)

lemma neg_one_ne_one_of_mod4 (hq : Fintype.card F % 4 = 3) : (-1 : F) ≠ 1 :=
  Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two hq)

lemma not_isSquare_neg_one (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) := by
  rw [FiniteField.isSquare_neg_one_iff]
  exact not_not.mpr hq

lemma card_pos_rat {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    (0 : ℚ) < (Fintype.card F : ℚ) := by
  have h3 : 3 ≤ Fintype.card F := card_ge_three hq
  exact_mod_cast (by omega : 0 < Fintype.card F)

lemma card_add_one_ne_zero_rat {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    (Fintype.card F : ℚ) + 1 ≠ 0 := by
  have hpos := card_pos_rat hq
  linarith

lemma card_sub_one_ne_zero_rat {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    (Fintype.card F : ℚ) - 1 ≠ 0 := by
  have h3 : (3 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast card_ge_three hq
  linarith

/-- Rational-valued quadratic character `η : F → {-1, 0, 1}`. -/
noncomputable def eta (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) : ℚ :=
  (quadraticChar F x : ℚ)

variable [DecidableEq F]

lemma eta_zero : eta F 0 = 0 := by
  simp [eta]

lemma eta_one : eta F 1 = 1 := by
  simp [eta]

lemma eta_mul (x y : F) : eta F (x * y) = eta F x * eta F y := by
  simp [eta, map_mul]

lemma eta_eq_one_iff {x : F} (hx : x ≠ 0) : eta F x = 1 ↔ IsSquare x := by
  rw [eta, ← quadraticChar_one_iff_isSquare hx]
  exact_mod_cast Iff.rfl

lemma eta_eq_neg_one_iff {x : F} : eta F x = -1 ↔ ¬ IsSquare x := by
  rw [eta, ← quadraticChar_neg_one_iff_not_isSquare]
  exact_mod_cast Iff.rfl

lemma eta_neg_one (hq : Fintype.card F % 4 = 3) : eta F (-1) = -1 :=
  eta_eq_neg_one_iff.mpr (not_isSquare_neg_one hq)

lemma eta_neg (hq : Fintype.card F % 4 = 3) (x : F) : eta F (-x) = -eta F x := by
  rw [show -x = (-1 : F) * x by ring, eta_mul, eta_neg_one hq]
  ring

lemma eta_sq_of_ne_zero {x : F} (hx : x ≠ 0) : eta F (x ^ 2) = 1 := by
  rw [eta_eq_one_iff (pow_ne_zero 2 hx)]
  exact ⟨x, sq x⟩

lemma eta_sq_eq_one {x : F} (hx : x ≠ 0) : (eta F x) ^ 2 = 1 := by
  rw [sq, ← eta_mul, ← sq, eta_sq_of_ne_zero hx]

lemma eta_inv {x : F} (hx : x ≠ 0) : eta F x⁻¹ = eta F x := by
  have h1 : eta F x * eta F x⁻¹ = 1 := by
    rw [← eta_mul, mul_inv_cancel₀ hx, eta_one]
  have h2 : eta F x * eta F x = 1 := by
    rw [← sq, eta_sq_eq_one hx]
  have hne : eta F x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma eta_div {x y : F} (hy : y ≠ 0) : eta F (x / y) = eta F x * eta F y := by
  rw [div_eq_mul_inv, eta_mul, eta_inv hy]

lemma eta_eq_ite (x : F) :
    eta F x = if x = 0 then 0 else if IsSquare x then 1 else -1 := by
  by_cases hx : x = 0
  · simp [hx, eta_zero]
  · simp only [hx, ↓reduceIte]
    by_cases hs : IsSquare x
    · simp [hs, (eta_eq_one_iff hx).mpr hs]
    · simp [hs, eta_eq_neg_one_iff.mpr hs]

lemma sum_eta_eq_zero (hq : Fintype.card F % 4 = 3) : ∑ x : F, eta F x = 0 := by
  simp only [eta]
  exact_mod_cast quadraticChar_sum_zero (F := F) (ringChar_ne_two hq)

omit [DecidableEq F] in
lemma isSquare_neg_iff (hq : Fintype.card F % 4 = 3) {x : F} (hx : x ≠ 0) :
    IsSquare (-x) ↔ ¬ IsSquare x := by
  classical
  rw [← eta_eq_one_iff (neg_ne_zero.mpr hx), eta_neg hq, neg_eq_iff_eq_neg,
    eta_eq_neg_one_iff]

omit [Fintype F] [DecidableEq F] in
lemma isSquare_mul_sq_iff {a x : F} (ha : a ≠ 0) :
    IsSquare (a ^ 2 * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / a, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [hy]
    field_simp
  · rintro ⟨y, rfl⟩
    exact ⟨a * y, by ring⟩

lemma card_isSquare_nz_and_non (hq : Fintype.card F % 4 = 3) :
    2 * (Finset.univ.filter (fun x : F => x ≠ 0 ∧ IsSquare x)).card = Fintype.card F - 1 ∧
    2 * (Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ IsSquare x)).card = Fintype.card F - 1 := by
  classical
  set S := Finset.univ.filter (fun x : F => x ≠ 0 ∧ IsSquare x)
  set N := Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ IsSquare x)
  have hdisj : Disjoint S N := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h2.2 h1.2
  have hunion : S ∪ N = Finset.univ.erase (0 : F) := by
    ext x
    simp only [S, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    by_cases hs : IsSquare x <;> tauto
  have hsum_card : S.card + N.card = Fintype.card F - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ]
  have hbij : S.card = N.card := by
    refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
    · intro x hx
      simp only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨neg_ne_zero.mpr hx.1, (isSquare_neg_iff hq hx.1).not.mpr (not_not.mpr hx.2)⟩
    · intro x₁ _ x₂ _ h
      exact neg_inj.mp h
    · intro y hy
      simp only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨-y, ⟨neg_ne_zero.mpr hy.1, (isSquare_neg_iff hq hy.1).mpr hy.2⟩, neg_neg y⟩
  omega

lemma card_isSquare_nz_rat (hq : Fintype.card F % 4 = 3) :
    ((Finset.univ.filter (fun x : F => x ≠ 0 ∧ IsSquare x)).card : ℚ) =
      ((Fintype.card F : ℚ) - 1) / 2 := by
  have h := (card_isSquare_nz_and_non hq).1
  have h1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
  have hq' : (2 : ℚ) * ((Finset.univ.filter (fun x : F => x ≠ 0 ∧ IsSquare x)).card : ℚ) =
      (Fintype.card F : ℚ) - 1 := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast [Nat.cast_sub h1] at this
    exact this
  linarith

lemma card_not_isSquare_nz_rat (hq : Fintype.card F % 4 = 3) :
    ((Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ IsSquare x)).card : ℚ) =
      ((Fintype.card F : ℚ) - 1) / 2 := by
  have h := (card_isSquare_nz_and_non hq).2
  have h1 : 1 ≤ Fintype.card F := by have := card_ge_three hq; omega
  have hq' : (2 : ℚ) * ((Finset.univ.filter (fun x : F => x ≠ 0 ∧ ¬ IsSquare x)).card : ℚ) =
      (Fintype.card F : ℚ) - 1 := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast [Nat.cast_sub h1] at this
    exact this
  linarith

/-- Odd-symmetry vanishing of a shifted quadratic character sum when `q ≡ 3 (mod 4)`. -/
lemma sum_eta_odd_shifted (hq : Fintype.card F % 4 = 3) (f : F → F) (z₀ : F)
    (hodd : ∀ w : F, f (z₀ - w) = - f (z₀ + w)) :
    ∑ z : F, eta F (f z) = 0 := by
  have hshift : ∑ z : F, eta F (f z) = ∑ w : F, eta F (f (z₀ + w)) := by
    exact (Equiv.sum_comp (Equiv.addLeft z₀) (fun z => eta F (f z))).symm
  rw [hshift]
  have hneg : ∑ w : F, eta F (f (z₀ + w)) = ∑ w : F, eta F (f (z₀ - w)) := by
    have := Equiv.sum_comp (Equiv.neg F) (fun w => eta F (f (z₀ + w)))
    simpa [sub_eq_add_neg] using this.symm
  have hsum : ∑ w : F, eta F (f (z₀ + w)) = - ∑ w : F, eta F (f (z₀ + w)) := by
    calc ∑ w : F, eta F (f (z₀ + w))
        = ∑ w : F, eta F (f (z₀ - w)) := hneg
      _ = ∑ w : F, eta F (- f (z₀ + w)) := by simp_rw [hodd]
      _ = ∑ w : F, (- eta F (f (z₀ + w))) := by simp_rw [eta_neg hq]
      _ = - ∑ w : F, eta F (f (z₀ + w)) := by rw [Finset.sum_neg_distrib]
  linarith

/-- Relating the count of nonzero squares in a finite family to the quadratic character sum. -/
lemma two_mul_card_sq_eq {α : Type*} (s : Finset α) (r : α → F) :
    2 * ((s.filter (fun p => r p ≠ 0 ∧ IsSquare (r p))).card : ℚ) =
      ((s.filter (fun p => r p ≠ 0)).card : ℚ) + ∑ p ∈ s, eta F (r p) := by
  classical
  have h1 : ((s.filter (fun p => r p ≠ 0 ∧ IsSquare (r p))).card : ℚ) =
      ∑ p ∈ s, if r p ≠ 0 ∧ IsSquare (r p) then (1 : ℚ) else 0 := by
    simp
  have h2 : ((s.filter (fun p => r p ≠ 0)).card : ℚ) =
      ∑ p ∈ s, if r p ≠ 0 then (1 : ℚ) else 0 := by
    rw [Finset.sum_boole]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eta_eq_ite]
  by_cases hr : r p = 0
  · simp [hr]
  · by_cases hs : IsSquare (r p)
    · simp [hr, hs]; ring
    · simp [hr, hs]

/-- The quadratic character at two. -/
noncomputable def eps (F : Type*) [Field F] [Fintype F] [DecidableEq F] : ℚ :=
  eta F 2

lemma eps_sq (hq : Fintype.card F % 4 = 3) : (eps F) ^ 2 = 1 :=
  eta_sq_eq_one (two_ne_zero_of_mod4 hq)

end FieldPrelims

end Razafimahatratra2612

end
