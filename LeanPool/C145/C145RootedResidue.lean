/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C145.C145SmallPhysicalTraceSeparation

/-! The rooted uniform contraction lowers the ordinary numerator degree. -/

@[expose] public section

noncomputable section
namespace C145.H2
open MvPolynomial C145.ThreePlane
open scoped BigOperators
variable {n : ℕ}

private theorem coordinate_zero_of_L (rates : Fin n → ℝ) (i : Fin n)
    (r : Fin 3) (hr : (0 : Fin 3) ≠ r) : degreeOf (0 : Fin 3) (L rates i r) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold L
  exact (degreeOf_prod_le 0 _ _).trans (by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro h hh
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le 0 _ _).trans (by simp [degreeOf_X, hr]))

private theorem coordinate_zero_of_L_sub_le (rates : Fin n → ℝ) (k b : Fin n) :
    degreeOf (0 : Fin 3) (L rates k 0 - L rates b 0) ≤ n - 2 := by
  classical
  by_cases h : k = b
  · subst k
    simp
  let f : Fin n → P3 := fun i => X 0 + C (rates i)
  let s : Finset (Fin n) := (Finset.univ.erase k).erase b
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase k := by simp [Ne.symm h]
  have hk : k ∈ (Finset.univ : Finset (Fin n)).erase b := by simp [h]
  have h₁ : L rates k 0 = f b * ∏ i ∈ s, f i :=
    (Finset.mul_prod_erase _ f hb).symm
  have hErase : ((Finset.univ : Finset (Fin n)).erase b).erase k = s := by
    ext i
    simp only [s, Finset.mem_erase, and_left_comm]
  have h₂ : L rates b 0 = f k * ∏ i ∈ s, f i := by
    change (∏ i ∈ (Finset.univ : Finset (Fin n)).erase b, f i) = _
    simpa only [hErase] using (Finset.mul_prod_erase _ f hk).symm
  have hdiff : f b - f k = C (rates b - rates k) := by
    dsimp only [f]
    rw [add_sub_add_left_eq_sub, map_sub]
  rw [h₁, h₂, ← sub_mul, hdiff]
  calc
    _ ≤ degreeOf (0 : Fin 3) (∏ i ∈ s, f i) := by
      simpa only [degreeOf_C, zero_add] using
        (degreeOf_mul_le (0 : Fin 3) (C (rates b - rates k)) (∏ i ∈ s, f i))
    _ ≤ ∑ i ∈ s, degreeOf (0 : Fin 3) (f i) := degreeOf_prod_le 0 _ _
    _ ≤ ∑ _i ∈ s, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (degreeOf_add_le 0 _ _).trans (by simp)
    _ = n - 2 := by
      simp [s, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ k)]
      omega

private theorem rooted_numerator_substitution (rates : Fin n → ℝ) (E : Tensor n)
    (b : Fin n) (hRows : ∀ i j, ∑ k, E i j k = 0) :
    numerator rates E =
      ∑ i, ∑ j, ∑ k, C (E i j k) * L rates i 1 * L rates j 2 *
        (L rates k 0 - L rates b 0) := by
  classical
  unfold numerator
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hc : (∑ k, C (E i j k) * L rates i 1 * L rates j 2 * L rates b 0) = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, hRows i j]
    simp
  rw [hc, sub_zero]

/-- Uniform contraction in the output mode removes the highest output degree. -/
theorem rooted_numerator_z_degree (rates : Fin n → ℝ) (E : Tensor n)
    (hRows : ∀ i j, ∑ k, E i j k = 0) :
    degreeOf (0 : Fin 3) (numerator rates E) ≤ n - 2 := by
  classical
  by_cases hn : 0 < n
  · rw [rooted_numerator_substitution rates E ⟨0, hn⟩ hRows]
    apply (degreeOf_sum_le 0 _ _).trans (Finset.sup_le ?_)
    intro i hi
    apply (degreeOf_sum_le 0 _ _).trans (Finset.sup_le ?_)
    intro j hj
    apply (degreeOf_sum_le 0 _ _).trans (Finset.sup_le ?_)
    intro k hk
    calc
      _ ≤ degreeOf (0 : Fin 3) (C (E i j k) * L rates i 1 * L rates j 2) +
            degreeOf (0 : Fin 3) (L rates k 0 - L rates ⟨0, hn⟩ 0) := degreeOf_mul_le 0 _ _
      _ ≤ 0 + (n - 2) := by
        apply Nat.add_le_add _ (coordinate_zero_of_L_sub_le rates k ⟨0, hn⟩)
        apply (degreeOf_mul_le 0 _ _).trans
        rw [coordinate_zero_of_L rates j 2 (by decide), add_zero]
        simpa only [degreeOf_C, coordinate_zero_of_L rates i 1 (by decide), add_zero] using
          (degreeOf_mul_le (0 : Fin 3) (C (E i j k)) (L rates i 1))
      _ = n - 2 := Nat.zero_add _
  · have hz : n = 0 := by omega
    subst n
    rw [numerator_n0]
    simp

/-- Symmetry transfers the output-degree cancellation to all three coordinates. -/
theorem rooted_numerator_degree (rates : Fin n → ℝ) (E : Tensor n)
    (hSym : FullSymTensor E) (hRows : ∀ i j, ∑ k, E i j k = 0) (r : Fin 3) :
    degreeOf r (numerator rates E) ≤ n - 2 := by
  let e := Equiv.swap (0 : Fin 3) r
  have hd := degreeOf_rename_of_injective (p := numerator rates E) e.injective 0
  have he : e 0 = r := by simp [e]
  rw [numerator_symmetric rates E hSym e, he] at hd
  rw [hd]
  exact rooted_numerator_z_degree rates E hRows

/-- A rooted, trace-free response residue has zero quotient through five residual modes. -/
theorem rooted_trace_residue_eq_zero
    (a : Fin (n + 1) → ℝ) (rates : Fin n → ℝ)
    (hRates : Function.Injective rates)
    (ha : ∀ j : Fin n, a j.succ ≠ 0) (hn : n ≤ 5)
    (R : P3) (hSym : SymPoly R) (hR : QAdmissible n R)
    (hRows : ∀ i j, ∑ k, Res rates R i j k = 0)
    (hP : tracePolynomial a rates R = 0) : R = 0 := by
  by_cases hn4 : n ≤ 4
  · exact small_trace_quotient_zero a rates hRates ha hn4 R hR hP
  have hn5 : n = 5 := by omega
  subst n
  by_cases hr : R = 0
  · exact hr
  have hF := numerator_res rates hRates R hR
  have hFne : numerator rates (Res rates R) ≠ 0 := by
    rw [hF]
    exact mul_ne_zero xi_ne hr
  have hConst : R = MvPolynomial.C (R.coeff 0) := by
    apply admissible_four_eq_constant
    right
    refine ⟨by decide, ?_⟩
    intro r
    have h := rooted_numerator_degree rates (Res rates R)
      (res_symmetric rates R hSym) hRows r
    rw [factor_degree hF hFne r] at h
    omega
  have hPC : tracePolynomial a rates (MvPolynomial.C (R.coeff 0)) = 0 := by
    rw [← hConst]
    exact hP
  have hk := tracePolynomial_constant_zero a rates hRates ha (by decide) (R.coeff 0) hPC
  rw [hConst, hk, MvPolynomial.C_0]

end C145.H2

end
