/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.NumberTheory.Modular

/-!
# The conjugacy classes of the elements of finite order of `SL(2, ℤ)`

Let `S = (0, -1; 1, 0)` and `U = TS = (1, -1; 1, 0)`, of orders `4` and `6`. An element of finite
order of `SL(2, ℤ)` other than `±1` is elliptic, so has a fixed point in the upper half-plane, which
can be moved to the closed fundamental domain; it is then `i`, `ρ` or `ρ + 1`, whose stabilisers are
known. So the elements of finite order are `±1` and the conjugates of `S^{±1}`, `U^{±1}`, `U^{±2}`.
The elements `S`, `U`, `U²` are not conjugate to their inverses in `SL(2, ℤ)`, so that these eight
elements represent the eight conjugacy classes of elements of finite order.

## Main results

* `isConj_of_isOfFinOrder`: every element of finite order is conjugate to one of these eight;
* `isConj_S_xor`, `isConj_U_xor`, `isConj_U_sq_xor`: an element of order `4`, `6`, `3` is conjugate
  to exactly one of `S^{±1}`, `U^{±1}`, `U^{±2}`.

## References

* A. Marin, *SL(2, ℤ), les tresses à trois brins, le tore modulaire et Aut⁺(F₂)*, arXiv:2506.19371
  (the same list of representatives, by another proof);
* K. Conrad, *SL₂(ℤ)*, <https://kconrad.math.uconn.edu/blurbs/>, Theorem A.3 (the stabilisers).
-/

@[expose] public section

namespace LeanPool.OutFreeGroupTwo

open Matrix (SpecialLinearGroup)
open ModularGroup (S T)
open scoped MatrixGroups Modular UpperHalfPlane

private lemma mem_center_or_isElliptic {A : SL(2, ℤ)} (h : IsOfFinOrder A) :
    A = 1 ∨ A = -1 ∨ (SpecialLinearGroup.mapGL ℝ A).IsElliptic := by
  have hA : IsOfFinOrder (A : PSL(2, ℤ)) := MonoidHom.isOfFinOrder (QuotientGroup.mk' _) h
  rcases lt_trichotomy (A : Matrix (Fin 2) (Fin 2) ℤ).discr 0 with h1 | h1 | h1
  · refine .inr (.inr ?_)
    have h2 : ((SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr =
        ((A : Matrix (Fin 2) (Fin 2) ℤ).discr : ℝ) := by
      rw [Matrix.discr_fin_two, Matrix.discr_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply,
        A.det_coe]
      simp [Matrix.trace_fin_two]
    change Matrix.discr _ < 0
    rw [h2]
    exact_mod_cast h1
  · by_cases hs : (A : Matrix (Fin 2) (Fin 2) ℤ) ∈ Set.range (Matrix.scalar (Fin 2))
    · have h2 : A ∈ Subgroup.center SL(2, ℤ) := by
        obtain ⟨r, hr⟩ := hs
        refine SpecialLinearGroup.mem_center_iff.2 ⟨r, ?_, hr⟩
        have := A.det_coe
        rw [← hr, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const,
          Finset.card_univ] at this
        exact this
      rw [SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h2
      exact h2.imp_right .inl
    · have h2 : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (A : PSL(2, ℤ)) :=
        (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff A).2 ⟨hs, h1⟩
      exact absurd hA h2.not_isOfFinOrder
  · exact absurd hA (Matrix.ProjectiveSpecialLinearGroup.not_isOfFinOrder_mk_of_isHyperbolic h1)

/-- Every element of finite order of `SL(2, ℤ)` is conjugate to one of `±1`, `S^{±1}`, `U^{±1}`,
`U^{±2}`, where `U = TS`. -/
theorem isConj_of_isOfFinOrder {A : SL(2, ℤ)} (h : IsOfFinOrder A) :
    A = 1 ∨ A = -1 ∨ IsConj A S ∨ IsConj A S⁻¹ ∨ IsConj A (T * S) ∨ IsConj A (T * S)⁻¹ ∨
      IsConj A ((T * S) ^ 2) ∨ IsConj A ((T * S) ^ 2)⁻¹ := by
  rcases mem_center_or_isElliptic h with h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  -- a point of the fundamental domain fixed by a conjugate of `A`
  obtain ⟨z, hz⟩ : ∃ z : ℍ, A • z = z :=
    ⟨_, (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt
      (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp) h1).2 rfl⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hfix : (g * A * g⁻¹) • g • z = g • z := by
    rw [mul_smul, inv_smul_smul, mul_smul, hz]
  have hAB : IsConj A (g * A * g⁻¹) := isConj_iff.2 ⟨g, rfl⟩
  generalize g * A * g⁻¹ = B at hfix hAB
  generalize g • z = w at hfix hg
  have cent : ∀ C : SL(2, ℤ), (∀ k : SL(2, ℤ), k * C = C * k) → IsConj A C → A = C := by
    intro C hC h
    obtain ⟨k, hk⟩ := isConj_iff.1 h
    rw [mul_inv_eq_iff_eq_mul, ← hC] at hk
    exact mul_left_cancel hk
  have hneg : ∀ k : SL(2, ℤ), k * -1 = -1 * k := fun k => by rw [mul_neg_one, neg_one_mul]
  by_cases hI : w = UpperHalfPlane.I
  · rw [hI, ModularGroup.stabilizer_I] at hfix
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfix
    rcases hfix with rfl | rfl | rfl | rfl
    · exact .inl (cent 1 (by simp) hAB)
    · exact .inr (.inl (cent (-1) hneg hAB))
    · exact .inr (.inr (.inl hAB))
    · exact .inr (.inr (.inr (.inl (by rwa [show S⁻¹ = -S by decide]))))
  -- the case of the point `ρ`
  have hρ : ∀ C : SL(2, ℤ), IsConj A C → C • UpperHalfPlane.ρ = UpperHalfPlane.ρ →
      A = 1 ∨ A = -1 ∨ IsConj A S ∨ IsConj A S⁻¹ ∨ IsConj A (T * S) ∨ IsConj A (T * S)⁻¹ ∨
        IsConj A ((T * S) ^ 2) ∨ IsConj A ((T * S) ^ 2)⁻¹ := by
    intro C hC hfix
    have fin : ∀ {E : SL(2, ℤ)}, S⁻¹ * C * S⁻¹⁻¹ = E → IsConj A E := fun h =>
      hC.trans (isConj_iff.2 ⟨S⁻¹, h⟩)
    rw [ModularGroup.stabilizer_ρ] at hfix
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfix
    rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (cent 1 (by simp) hC)
    · exact .inr (.inl (cent (-1) hneg hC))
    · exact .inr (.inr (.inr (.inr (.inl (fin (by decide))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (fin (by decide))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (fin (by decide))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (fin (by decide)))))))
  by_cases h2 : w = UpperHalfPlane.ρ
  · exact hρ B hAB (h2 ▸ hfix)
  by_cases h3 : w = (1 : ℝ) +ᵥ UpperHalfPlane.ρ
  · refine hρ (T⁻¹ * B * T⁻¹⁻¹) (hAB.trans (isConj_iff.2 ⟨T⁻¹, rfl⟩)) ?_
    rw [← UpperHalfPlane.modular_T_smul] at h3
    rw [inv_inv, mul_smul, mul_smul, ← h3, hfix, h3, inv_smul_smul]
  rcases ModularGroup.stabilizer_of_ne hg hfix hI h2 h3 with rfl | rfl
  · exact .inl (cent 1 (by simp) hAB)
  · exact .inr (.inl (cent (-1) hneg hAB))

/-- The first row of the equation `g A = B g`. -/
private lemma entries_of_conj {g A B : SL(2, ℤ)} (h : g * A * g⁻¹ = B) (j : Fin 2) :
    g 0 0 * A 0 j + g 0 1 * A 1 j = B 0 0 * g 0 j + B 0 1 * g 1 j := by
  rw [mul_inv_eq_iff_eq_mul] at h
  have h1 := congrArg (fun M : SL(2, ℤ) => (M : Matrix (Fin 2) (Fin 2) ℤ) 0 j) h
  simpa only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using h1

/-- `S` is not conjugate to its inverse in `SL(2, ℤ)`. -/
lemma not_isConj_S_inv : ¬ IsConj S S⁻¹ := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  have h1 := entries_of_conj hg 0
  have h2 := entries_of_conj hg 1
  have hd := g.det_coe
  rw [show S 0 0 = 0 by decide, show S 1 0 = 1 by decide, show S⁻¹ 0 0 = 0 by decide,
    show S⁻¹ 0 1 = 1 by decide] at h1
  rw [show S 0 1 = -1 by decide, show S 1 1 = 0 by decide, show S⁻¹ 0 0 = 0 by decide,
    show S⁻¹ 0 1 = 1 by decide] at h2
  rw [Matrix.det_fin_two, show g 1 0 = g 0 1 by linarith, show g 1 1 = -g 0 0 by linarith] at hd
  nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 0 1)]

/-- `U = TS` is not conjugate to its inverse in `SL(2, ℤ)`. -/
lemma not_isConj_T_mul_S_inv : ¬ IsConj (T * S) (T * S)⁻¹ := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  have h1 := entries_of_conj hg 0
  have h2 := entries_of_conj hg 1
  have hd := g.det_coe
  rw [show (T * S) 0 0 = 1 by decide, show (T * S) 1 0 = 1 by decide,
    show (T * S)⁻¹ 0 0 = 0 by decide, show (T * S)⁻¹ 0 1 = 1 by decide] at h1
  rw [show (T * S) 0 1 = -1 by decide, show (T * S) 1 1 = 0 by decide,
    show (T * S)⁻¹ 0 0 = 0 by decide, show (T * S)⁻¹ 0 1 = 1 by decide] at h2
  rw [Matrix.det_fin_two, show g 1 0 = g 0 0 + g 0 1 by linarith,
    show g 1 1 = -g 0 0 by linarith] at hd
  nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 0 1), mul_self_nonneg (g 0 0 + g 0 1)]

/-- `U² = (TS)²` is not conjugate to its inverse in `SL(2, ℤ)`. -/
lemma not_isConj_T_mul_S_sq_inv : ¬ IsConj ((T * S) ^ 2) ((T * S) ^ 2)⁻¹ := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  have h1 := entries_of_conj hg 0
  have h2 := entries_of_conj hg 1
  have hd := g.det_coe
  rw [show ((T * S) ^ 2) 0 0 = 0 by decide, show ((T * S) ^ 2) 1 0 = 1 by decide,
    show ((T * S) ^ 2)⁻¹ 0 0 = -1 by decide, show ((T * S) ^ 2)⁻¹ 0 1 = 1 by decide] at h1
  rw [show ((T * S) ^ 2) 0 1 = -1 by decide, show ((T * S) ^ 2) 1 1 = -1 by decide,
    show ((T * S) ^ 2)⁻¹ 0 0 = -1 by decide, show ((T * S) ^ 2)⁻¹ 0 1 = 1 by decide] at h2
  rw [Matrix.det_fin_two, show g 1 0 = g 0 0 + g 0 1 by linarith,
    show g 1 1 = -g 0 0 by linarith] at hd
  nlinarith [mul_self_nonneg (g 0 0), mul_self_nonneg (g 0 1), mul_self_nonneg (g 0 0 + g 0 1)]

private lemma pow_eq_one_of_isConj {A B : SL(2, ℤ)} (h : IsConj A B) (n : ℕ) :
    A ^ n = 1 ↔ B ^ n = 1 := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [conj_pow, conj_eq_one_iff]

/-- An element of order `4` of `SL(2, ℤ)` is conjugate to exactly one of `S`, `S⁻¹`. -/
theorem isConj_S_xor {A : SL(2, ℤ)} (h : orderOf A = 4) : Xor (IsConj A S) (IsConj A S⁻¹) := by
  have h4 : A ^ 4 = 1 := h ▸ pow_orderOf_eq_one A
  have h2 : A ^ 2 ≠ 1 := fun h' => by
    have := orderOf_dvd_of_pow_eq_one h'
    rw [h] at this
    omega
  rw [xor_iff_or_and_not_and]
  refine ⟨?_, fun ⟨h1, h1'⟩ => not_isConj_S_inv (h1.symm.trans h1')⟩
  rcases isConj_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by omega, h4⟩) with
    rfl | rfl | h1 | h1 | h1 | h1 | h1 | h1
  · exact absurd (by decide) h2
  · exact absurd (by decide) h2
  · exact .inl h1
  · exact .inr h1
  all_goals exact absurd ((pow_eq_one_of_isConj h1 4).1 h4) (by decide)

/-- An element of order `6` of `SL(2, ℤ)` is conjugate to exactly one of `U`, `U⁻¹`, where
`U = TS`. -/
theorem isConj_U_xor {A : SL(2, ℤ)} (h : orderOf A = 6) :
    Xor (IsConj A (T * S)) (IsConj A (T * S)⁻¹) := by
  have h6 : A ^ 6 = 1 := h ▸ pow_orderOf_eq_one A
  have hn : ∀ n, 0 < n → n < 6 → A ^ n ≠ 1 := fun n h0 h1 h' =>
    absurd (Nat.le_of_dvd h0 (h ▸ orderOf_dvd_of_pow_eq_one h')) (by omega)
  have h2 := hn 2 (by omega) (by omega)
  have h3 := hn 3 (by omega) (by omega)
  rw [xor_iff_or_and_not_and]
  refine ⟨?_, fun ⟨h1, h1'⟩ => not_isConj_T_mul_S_inv (h1.symm.trans h1')⟩
  rcases isConj_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by omega, h6⟩) with
    rfl | rfl | h1 | h1 | h1 | h1 | h1 | h1
  · exact absurd (by decide) h2
  · exact absurd (by decide) h2
  · exact absurd ((pow_eq_one_of_isConj h1 6).1 h6) (by decide)
  · exact absurd ((pow_eq_one_of_isConj h1 6).1 h6) (by decide)
  · exact .inl h1
  · exact .inr h1
  · exact absurd ((pow_eq_one_of_isConj h1 3).2 (by decide)) h3
  · exact absurd ((pow_eq_one_of_isConj h1 3).2 (by decide)) h3

/-- An element of order `3` of `SL(2, ℤ)` is conjugate to exactly one of `U²`, `U⁻²`, where
`U = TS`. -/
theorem isConj_U_sq_xor {A : SL(2, ℤ)} (h : orderOf A = 3) :
    Xor (IsConj A ((T * S) ^ 2)) (IsConj A ((T * S) ^ 2)⁻¹) := by
  have h3 : A ^ 3 = 1 := h ▸ pow_orderOf_eq_one A
  rw [xor_iff_or_and_not_and]
  refine ⟨?_, fun ⟨h1, h1'⟩ => not_isConj_T_mul_S_sq_inv (h1.symm.trans h1')⟩
  rcases isConj_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨3, by omega, h3⟩) with
    rfl | rfl | h1 | h1 | h1 | h1 | h1 | h1
  · rw [orderOf_one] at h
    omega
  · exact absurd h3 (by decide)
  · exact absurd ((pow_eq_one_of_isConj h1 3).1 h3) (by decide)
  · exact absurd ((pow_eq_one_of_isConj h1 3).1 h3) (by decide)
  · exact absurd ((pow_eq_one_of_isConj h1 3).1 h3) (by decide)
  · exact absurd ((pow_eq_one_of_isConj h1 3).1 h3) (by decide)
  · exact .inl h1
  · exact .inr h1

end LeanPool.OutFreeGroupTwo
