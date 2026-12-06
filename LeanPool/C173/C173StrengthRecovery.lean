/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! Finite strength recovery in C173 §3.3 and Appendix A. -/

@[expose] public section

open scoped BigOperators

namespace C173

/-- On a finite set of coefficient values, a nonzero node has an indicator given by a
linear combination of positive powers. This is the interpolation used in Appendix A. -/
theorem exists_groupPowerCoefficients (s : Finset ℝ) {u : ℝ} (hu : u ∈ s)
    (hune : u ≠ 0) :
    ∃ c : ℕ → ℝ, ∀ x ∈ s,
      (∑ k ∈ Finset.range s.card, c k * x ^ (k + 1)) = if x = u then 1 else 0 := by
  classical
  let p := Lagrange.basis s id u
  have hinj : Set.InjOn (id : ℝ → ℝ) s := by
    intro _ _ _ _ h
    exact h
  have hd : p.natDegree + 1 = s.card := by
    rw [show p.natDegree = s.card - 1 from Lagrange.natDegree_basis hinj hu]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, hu⟩)
  refine ⟨fun k ↦ u⁻¹ * p.coeff k, ?_⟩
  intro x hx
  rw [← hd]
  calc
    _ = (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k) * (u⁻¹ * x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only
      rw [pow_succ]
      ac_rfl
    _ = p.eval x * (u⁻¹ * x) := by rw [Polynomial.eval_eq_sum_range]
    _ = _ := by
      by_cases heq : x = u
      · subst x
        have hp : p.eval u = 1 := Lagrange.eval_basis_self hinj hu
        simp [hp, hune]
      · have hp : p.eval x = 0 :=
          Lagrange.eval_basis_of_ne (v := id) (fun he ↦ heq he.symm) hx
        simp [hp, heq]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The same positive-power combination gives a group sum with any site weights. In
Appendix A, the weights `w i = x i ^ 2` give the isolated group quadratic. -/
theorem sum_group_eq_power_combination (a w : ι → ℝ) (s : Finset ℝ) {u : ℝ}
    (ha : ∀ i, a i ∈ s) {d : ℕ} {c : ℕ → ℝ}
    (hc : ∀ x ∈ s, (∑ k ∈ Finset.range d, c k * x ^ (k + 1)) =
      if x = u then 1 else 0) :
    (∑ i, if a i = u then w i else 0) =
      ∑ k ∈ Finset.range d, c k * (∑ i, a i ^ (k + 1) * w i) := by
  classical
  calc
    _ = ∑ i, (∑ k ∈ Finset.range d, c k * a i ^ (k + 1)) * w i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hc _ (ha i)]
      by_cases hi : a i = u <;> simp [hi]
    _ = _ := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

private theorem cast_card_strengthFiber (a : ι → ℝ) (u : ℝ) :
    (Fintype.card { i // a i = u } : ℝ) = ∑ i, if a i = u then 1 else 0 := by
  classical
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

/-- The positive-order power sums determine all nonzero fibers, including multiplicities.
In particular this applies to all coefficients `a i = T ^ 3 * g i ^ 2` in Eq. (14). -/
theorem exists_equiv_of_strengthPowerSums (a : ι → ℝ) (b : κ → ℝ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hsum : ∀ k : ℕ, (∑ i, a i ^ (k + 1)) = ∑ j, b j ^ (k + 1)) :
    ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  classical
  let s := Finset.univ.image a ∪ Finset.univ.image b
  have has (i : ι) : a i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem a (by simp))
  have hbs (j : κ) : b j ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem b (by simp))
  have hcards (u : ℝ) : Fintype.card { i // a i = u } = Fintype.card { j // b j = u } := by
    have hcast : (Fintype.card { i // a i = u } : ℝ) =
        (Fintype.card { j // b j = u } : ℝ) := by
      rw [cast_card_strengthFiber, cast_card_strengthFiber]
      by_cases hu : u ∈ s
      · have hune : u ≠ 0 := by
          rcases Finset.mem_union.mp hu with h | h
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
            exact ha i
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
            exact hb j
        obtain ⟨c, hc⟩ := exists_groupPowerCoefficients s hu hune
        rw [sum_group_eq_power_combination a (fun _ ↦ 1) s has hc,
          sum_group_eq_power_combination b (fun _ ↦ 1) s hbs hc]
        simp only [mul_one, hsum]
      · have hna (i : ι) : a i ≠ u := fun heq ↦ hu (heq ▸ has i)
        have hnb (j : κ) : b j ≠ u := fun heq ↦ hu (heq ▸ hbs j)
        simp [hna, hnb]
    exact Nat.cast_injective hcast
  let e := Equiv.ofFiberEquiv (fun u ↦ Fintype.equivOfCardEq (hcards u))
  exact ⟨e, Equiv.ofFiberEquiv_map _⟩

/-- Once dimension and positive temperature are common, the scalar power sums of
Eq. (14) give one alignment of all positive quartic strengths, with repeats allowed. -/
theorem exists_strengthPermutation_of_scaledSquarePowerSums
    {T : ℝ} (hT : 0 < T) (g g' : ι → ℝ) (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hsum : ∀ k : ℕ, (∑ i, (T ^ 3 * g i ^ 2) ^ (k + 1)) =
      ∑ i, (T ^ 3 * g' i ^ 2) ^ (k + 1)) :
    ∃ σ : Equiv.Perm ι, ∀ i, g' (σ i) = g i := by
  have hT3 : 0 < T ^ 3 := pow_pos hT 3
  obtain ⟨σ, hσ⟩ := exists_equiv_of_strengthPowerSums
    (fun i ↦ T ^ 3 * g i ^ 2) (fun i ↦ T ^ 3 * g' i ^ 2)
    (fun i ↦ (mul_pos hT3 (pow_pos (hg i) 2)).ne')
    (fun i ↦ (mul_pos hT3 (pow_pos (hg' i) 2)).ne') hsum
  exact ⟨σ, fun i ↦ (sq_eq_sq₀ (hg' (σ i)).le (hg i).le).mp
    (mul_left_cancel₀ hT3.ne' (hσ i))⟩

end C173
