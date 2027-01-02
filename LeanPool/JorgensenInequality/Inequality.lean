/-
Copyright (c) 2026 shuxuezhuyi, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: shuxuezhuyi, Michel Hua
-/
module

public import LeanPool.JorgensenInequality.Iteration
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Jørgensen's inequality and Shimizu's lemma

If some iterate `Bₙ` is equal to `A`, going back along the iteration shows that `B` preserves the
set of fixed points of `A` on the Riemann sphere. This gives Jørgensen's inequality
(`one_le_defect`) and Shimizu's lemma (`shimizu`).
-/

@[expose] public section

open Matrix
open scoped MatrixGroups commutatorElement

namespace LeanPool.JorgensenInequality

/-! ### Action on the Riemann sphere -/

/-- In the parabolic case `B` fixes `∞` as soon as one of its iterates does. -/
lemma parabolic_entry {A B : SL(2, ℂ)} (h10 : A 1 0 = 0) (he : A 0 0 = A 1 1) (ht : A 0 1 ≠ 0)
    {n : ℕ} (h : iterate A B n 1 0 = 0) : B 1 0 = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih ?_
    rw [iterate, (step h10 _).2.2.1, he] at h
    simpa [ht] using h

/-- In the diagonal case, if an iterate fixes `0` and `∞` then `B` fixes or exchanges them. -/
lemma diagonal_entry {A B : SL(2, ℂ)} (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) (hd : A 0 0 ≠ A 1 1)
    (ht : A 0 0 + A 1 1 ≠ 0) {n : ℕ} (h : iterate A B n 1 0 = 0 ∧ iterate A B n 0 1 = 0) :
    (B 1 0 = 0 ∧ B 0 1 = 0) ∨ (B 0 0 = 0 ∧ B 1 1 = 0) := by
  have key (M : SL(2, ℂ)) (hM : (M * A * M⁻¹) 1 0 = 0 ∧ (M * A * M⁻¹) 0 1 = 0) :
      (M 1 0 = 0 ∧ M 0 1 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
    have hδ := sub_ne_zero.2 hd
    have hdet := det_eq M
    rw [(step h10 M).2.2.1, (step h10 M).2.1, h01] at hM
    simp only [zero_mul, sub_zero, add_zero, mul_eq_zero, hδ, neg_eq_zero, false_or] at hM
    grind
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    rcases key _ h with h' | h'
    · exact ih h'
    · cases n with
      | zero => exact .inr h'
      | succ m =>
        refine absurd ?_ ht
        have h1 := (step h10 (iterate A B m)).1
        have h2 := (step h10 (iterate A B m)).2.2.2
        have h3 : iterate A B (m + 1) 0 0 + iterate A B (m + 1) 1 1 = A 0 0 + A 1 1 := by
          rw [iterate, h1, h2]; ring
        rw [← h3, h'.1, h'.2, add_zero]

open scoped Pointwise OnePoint in
/-- **Jørgensen's inequality.** Let `A` and `B` be two elements of a discrete subgroup of
`SL(2, ℂ)`. If no set of one or two points of the Riemann sphere is stable under both `A` and `B`,
then `|tr² A - 4| + |tr [A, B] - 2| ≥ 1`. -/
theorem one_le_defect (K : Subgroup SL(2, ℂ)) [DiscreteTopology K] {A B : SL(2, ℂ)}
    (hA : A ∈ K) (hB : B ∈ K)
    (hAB : ∀ s : Set (OnePoint ℂ), s.Nonempty → s.encard ≤ 2 →
      (A : GL (Fin 2) ℂ) • s = s → (B : GL (Fin 2) ℂ) • s ≠ s) : 1 ≤ defect A B := by
  by_contra! h
  -- a set stable under conjugates of `A` and `B` gives one stable under `A` and `B`
  have red (P : SL(2, ℂ)) (s : Set (OnePoint ℂ)) (hs : s.Nonempty) (hc : s.encard ≤ 2)
      (h1 : ((P⁻¹ * A * P : SL(2, ℂ)) : GL (Fin 2) ℂ) • s = s)
      (h2 : ((P⁻¹ * B * P : SL(2, ℂ)) : GL (Fin 2) ℂ) • s = s) : False := by
    have hM (M : SL(2, ℂ)) (hM : ((P⁻¹ * M * P : SL(2, ℂ)) : GL (Fin 2) ℂ) • s = s) :
        (M : GL (Fin 2) ℂ) • (P : GL (Fin 2) ℂ) • s = (P : GL (Fin 2) ℂ) • s := by
      conv_rhs => rw [← hM]
      rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
      congr 2; group
    exact hAB ((P : GL (Fin 2) ℂ) • s) (hs.smul_set) (by rwa [Set.encard_smul_set]) (hM A h1)
      (hM B h2)
  have hinf (M : SL(2, ℂ)) (hM : M 1 0 = 0) :
      (M : GL (Fin 2) ℂ) • ({∞} : Set (OnePoint ℂ)) = {∞} := by
    rw [Set.smul_set_singleton, OnePoint.smul_infty_eq_self_iff.2 hM]
  obtain ⟨P, h10, hP⟩ := exists_conj_triangular A
  by_cases h01 : (P⁻¹ * A * P) 0 1 = 0
  swap
  · have he := hP.resolve_right h01
    obtain ⟨n, hn⟩ := exists_iterate_eq K hA hB h h10 (.inl ⟨he, h01⟩)
    refine red P {∞} (Set.singleton_nonempty _) (by simp) (hinf _ h10) (hinf _ ?_)
    refine parabolic_entry h10 he h01 (n := n) ?_
    rw [iterate_conj, hn, h10]
  by_cases he : (P⁻¹ * A * P) 0 0 = (P⁻¹ * A * P) 1 1
  · -- `A` is central: a fixed point of `B` is enough
    obtain ⟨Q, hQ, -⟩ := exists_conj_triangular B
    refine red Q {∞} (Set.singleton_nonempty _) (by simp) (hinf _ ?_) (hinf _ hQ)
    have e : Q⁻¹ * A * Q = (Q⁻¹ * P) * (P⁻¹ * A * P) * (Q⁻¹ * P)⁻¹ := by group
    rw [e, (step h10 _).2.2.1, he, h01]
    ring
  · obtain ⟨n, hn⟩ := exists_iterate_eq K hA hB h h10 (.inr h01)
    have htr : (P⁻¹ * A * P) 0 0 + (P⁻¹ * A * P) 1 1 ≠ 0 := by
      intro h0
      rw [← defect_conj P, defect, trace_fin_two, h0] at h
      norm_num at h
      linarith [norm_nonneg (((⁅P⁻¹ * A * P, P⁻¹ * B * P⁆ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ).trace - 2)]
    have hB' := diagonal_entry (B := P⁻¹ * B * P) h10 h01 he htr (n := n)
      (by rw [iterate_conj, hn]; exact ⟨h10, h01⟩)
    have hpair (M : SL(2, ℂ)) (hM : (M 1 0 = 0 ∧ M 0 1 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)) :
        (M : GL (Fin 2) ℂ) • ({∞, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) =
          {∞, ((0 : ℂ) : OnePoint ℂ)} := by
      have hdet := det_eq M
      rw [Set.smul_set_insert, Set.smul_set_singleton, OnePoint.smul_infty_eq_ite,
        OnePoint.smul_some_eq_ite]
      rcases hM with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : M 1 1 ≠ 0 := fun h3 => by simp [h1, h3] at hdet
        simp [h1, h2, h3]
      · have h3 : M 1 0 ≠ 0 := fun h3 => by simp [h1, h3] at hdet
        simp [h1, h2, h3, Set.pair_comm]
    exact red P {∞, ((0 : ℂ) : OnePoint ℂ)} (Set.insert_nonempty _ _)
      ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton, one_add_one_eq_two]))
      (hpair _ (.inl ⟨h10, h01⟩)) (hpair _ hB')

/-- **Shimizu's lemma.** If a discrete subgroup of `SL(2, ℂ)` contains the translation
`z ↦ z + 1`, every element of the subgroup which moves `∞` has a lower left coefficient of
modulus at least one. -/
theorem shimizu (K : Subgroup SL(2, ℂ)) [DiscreteTopology K] {A B : SL(2, ℂ)}
    (hA : A ∈ K) (hB : B ∈ K) (hAT : (A : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1])
    (hc : B 1 0 ≠ 0) : 1 ≤ ‖B 1 0‖ := by
  have h10 : A 1 0 = 0 := by rw [hAT]; rfl
  have he : A 0 0 = A 1 1 := by rw [hAT]; rfl
  have h01 : A 0 1 = 1 := by rw [hAT]; rfl
  by_contra! h
  have hd : defect A B < 1 := by
    rw [defect, trace_sq_sub_four h10, trace_commutator_sub_two h10, he, h01]
    simpa using pow_lt_one₀ (norm_nonneg (B 1 0)) h two_ne_zero
  have ht : A 0 1 ≠ 0 := by rw [h01]; exact one_ne_zero
  obtain ⟨n, hn⟩ := (eventually_eq_of_discrete K (iterate_mem hA hB)
    (tendsto_parabolic h10 he ht hd)).exists
  exact hc (parabolic_entry h10 he ht (n := n) (by rw [hn, h10]))

/-- The constant in Jørgensen's inequality is attained by the two standard generators of the
modular group. -/
theorem defect_modular {A B : SL(2, ℂ)} (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1])
    (hB : (B : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0]) : defect A B = 1 := by
  have h10 : A 1 0 = 0 := by rw [hA]; rfl
  rw [defect, trace_sq_sub_four h10, trace_commutator_sub_two h10, hA, hB]
  simp

end LeanPool.JorgensenInequality
