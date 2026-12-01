/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Quartic

/-!
# The cancellation identity of the FKN quartic

The terms of the FKN quartic with one `a` and three `b`'s cancel (`SoS.Cube.FKN.cancel`):
`∑_{|S|=2} V_S H_S = 2 ∑_{|S|=4, i∉S} X_{S,i} J_{S,i} + (1/2) ∑_{|S|=4, i∈S} X_{S,i} L_{S,i}
+ (1/2) ∑_{|S|=6} U_S N_S`.

The left side is the sum of `a_k b_{S+k} b_T b_{T ∪ S}` over the triples `(S, k, T)` with
`|S| = 2`, `k ∉ S`, `|T| = 3`, and `T ∩ S = ∅`. The triples with `k ∈ T` are in bijection with the
terms of the `J` sum (`S ∪ T` minus `k`, `k`, `S`); those with `k ∉ T` are in bijection with the
terms of the `L` sum (`T + k`, `k`, `S`), and twice over with the terms of the `N` sum
(`S ∪ T + k`, `k`, and `S + k` or `T`).
-/

@[expose] public section

namespace SoS

namespace Cube

namespace FKN

open MvPolynomial Finset

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- A triple sum as one sum over a filtered product. -/
private lemma sum3 {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] [AddCommMonoid R]
    (s : Finset α) (t : α → Finset β) (u : α → β → Finset γ) (f : α → β → γ → R) :
    ∑ x ∈ s, ∑ y ∈ t x, ∑ w ∈ u x y, f x y w =
      ∑ p ∈ univ.filter (fun p : α × β × γ ↦ p.1 ∈ s ∧ p.2.1 ∈ t p.1 ∧ p.2.2 ∈ u p.1 p.2.1),
        f p.1 p.2.1 p.2.2 := by
  symm
  rw [sum_finset_product _ s (fun x ↦ univ.filter (fun q : β × γ ↦ q.1 ∈ t x ∧ q.2 ∈ u x q.1))
    (by intro p; simp)]
  exact sum_congr rfl fun x _ ↦ sum_finset_product _ (t x) (u x) (by intro q; simp)

omit [Fintype ι] in
private lemma xm_of_notMem (z : Finset ι → MvPolynomial σ ℝ) {S : Finset ι} {i : ι} (h : i ∉ S) :
    xm z S i = a z i * b z (insert i S) := by
  rw [xm, symmDiff_singleton_of_notMem h]

omit [Fintype ι] in
private lemma xm_of_mem (z : Finset ι → MvPolynomial σ ℝ) {S : Finset ι} {i : ι} (h : i ∈ S) :
    xm z S i = a z i * b z (S.erase i) := by
  rw [xm, symmDiff_singleton_of_mem h]

/-- The left side as one sum over the triples `(S, k, T)`. -/
private lemma lhs_eq (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S with S.card = 2, V z S * H z S =
      ∑ p ∈ univ.filter (fun p : Finset ι × ι × Finset ι ↦
          p.1.card = 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2.card = 3 ∧ Disjoint p.2.2 p.1),
        xm z p.1 p.2.1 * (b z p.2.2 * b z (p.2.2 ∪ p.1)) := by
  simp only [V, H, sum_mul_sum]
  rw [sum3]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp

/-- The triples with `k ∈ T` give the `J` terms. -/
private lemma case_J (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ p ∈ univ.filter (fun p : Finset ι × ι × Finset ι ↦
        (p.1.card = 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2.card = 3 ∧ Disjoint p.2.2 p.1) ∧ p.2.1 ∈ p.2.2),
      xm z p.1 p.2.1 * (b z p.2.2 * b z (p.2.2 ∪ p.1)) =
    ∑ S with S.card = 4, ∑ i ∈ Sᶜ, ∑ A with A ⊆ S ∧ A.card = 2,
      xm z S i * (b z (insert i A) * b z (insert i (S \ A))) := by
  rw [sum3]
  refine sum_nbij' (fun p ↦ (p.1 ∪ p.2.2.erase p.2.1, p.2.1, p.1))
    (fun q ↦ (q.2.2, q.2.1, insert q.2.1 (q.1 \ q.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and, mem_compl] at h ⊢
    grind [card_union_of_disjoint, disjoint_left]
  · rintro ⟨S, i, A⟩ h
    simp only [mem_filter, mem_univ, true_and, mem_compl] at h ⊢
    grind [card_insert_of_notMem, card_sdiff_of_subset, disjoint_left]
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [Prod.mk.injEq, true_and]
    grind [disjoint_left]
  · rintro ⟨S, i, A⟩ h
    simp only [mem_filter, mem_univ, true_and, mem_compl] at h
    simp only [Prod.mk.injEq]
    grind
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨⟨hS, hkS, hT, hTS⟩, hkT⟩ := h
    rw [xm_of_notMem z hkS, xm_of_notMem z (by grind)]
    have e1 : insert k (S ∪ T.erase k) = T ∪ S := by grind
    have e2 : insert k ((S ∪ T.erase k) \ S) = T := by grind [disjoint_left]
    simp only [e1, e2]
    ring

/-- The triples with `k ∉ T` give the `L` terms. -/
private lemma case_L (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ p ∈ univ.filter (fun p : Finset ι × ι × Finset ι ↦
        (p.1.card = 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2.card = 3 ∧ Disjoint p.2.2 p.1) ∧ p.2.1 ∉ p.2.2),
      xm z p.1 p.2.1 * (b z p.2.2 * b z (p.2.2 ∪ p.1)) =
    ∑ S with S.card = 4, ∑ i ∈ S, ∑ T with T.card = 2 ∧ Disjoint T S,
      xm z S i * (b z (insert i T) * b z (T ∪ S.erase i)) := by
  rw [sum3]
  refine sum_nbij' (fun p ↦ (insert p.2.1 p.2.2, p.2.1, p.1))
    (fun q ↦ (q.2.2, q.2.1, q.1.erase q.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    grind [card_insert_of_notMem, disjoint_left]
  · rintro ⟨S, i, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    grind [card_erase_of_mem, disjoint_left]
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [Prod.mk.injEq, true_and]
    grind
  · rintro ⟨S, i, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    simp only [Prod.mk.injEq, and_true]
    grind
  · rintro ⟨S, k, T⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨⟨hS, hkS, hT, hTS⟩, hkT⟩ := h
    rw [xm_of_notMem z hkS, xm_of_mem z (mem_insert_self k T), erase_insert hkT, union_comm S T]
    ring

/-- The triples with `k ∉ T`, counted twice, give the `N` terms. -/
private lemma case_N (z : Finset ι → MvPolynomial σ ℝ) :
    (∑ p ∈ univ.filter (fun p : Finset ι × ι × Finset ι ↦
        (p.1.card = 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2.card = 3 ∧ Disjoint p.2.2 p.1) ∧ p.2.1 ∉ p.2.2),
      xm z p.1 p.2.1 * (b z p.2.2 * b z (p.2.2 ∪ p.1))) +
    ∑ p ∈ univ.filter (fun p : Finset ι × ι × Finset ι ↦
        (p.1.card = 2 ∧ p.2.1 ∉ p.1 ∧ p.2.2.card = 3 ∧ Disjoint p.2.2 p.1) ∧ p.2.1 ∉ p.2.2),
      xm z p.1 p.2.1 * (b z p.2.2 * b z (p.2.2 ∪ p.1)) =
    ∑ S with S.card = 6, ∑ i ∈ S, ∑ A with A ⊆ S ∧ A.card = 3,
      xm z S i * (b z A * b z (S \ A)) := by
  conv_rhs => rw [sum3, ← sum_filter_add_sum_filter_not _ (fun p ↦ p.2.1 ∈ p.2.2), filter_filter,
    filter_filter]
  congr 1
  · refine sum_nbij' (fun p : Finset ι × ι × Finset ι ↦
        (insert p.2.1 (p.1 ∪ p.2.2), p.2.1, insert p.2.1 p.1))
      (fun q : Finset ι × ι × Finset ι ↦ (q.2.2.erase q.2.1, q.2.1, q.1 \ q.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      grind [card_insert_of_notMem, card_union_of_disjoint, disjoint_left]
    · rintro ⟨S, i, A⟩ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      grind [card_erase_of_mem, card_sdiff_of_subset, disjoint_left]
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      simp only [Prod.mk.injEq, true_and]
      grind [disjoint_left]
    · rintro ⟨S, i, A⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      simp only [Prod.mk.injEq, true_and]
      grind
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨hS, hkS, hT, hTS⟩, hkT⟩ := h
      have e : insert k (S ∪ T) \ insert k S = T := by grind [disjoint_left]
      rw [xm_of_notMem z hkS, xm_of_mem z (mem_insert_self k _), erase_insert (by grind), e,
        union_comm S T]
      ring
  · refine sum_nbij' (fun p : Finset ι × ι × Finset ι ↦ (insert p.2.1 (p.1 ∪ p.2.2), p.2.1, p.2.2))
      (fun q : Finset ι × ι × Finset ι ↦ ((q.1 \ q.2.2).erase q.2.1, q.2.1, q.2.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      grind [card_insert_of_notMem, card_union_of_disjoint, disjoint_left]
    · rintro ⟨S, i, A⟩ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      grind [card_erase_of_mem, card_sdiff_of_subset, disjoint_left]
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      simp only [Prod.mk.injEq, and_true]
      grind [disjoint_left]
    · rintro ⟨S, i, A⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      simp only [Prod.mk.injEq, and_true]
      grind
    · rintro ⟨S, k, T⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨hS, hkS, hT, hTS⟩, hkT⟩ := h
      have e : insert k (S ∪ T) \ T = insert k S := by grind [disjoint_left]
      rw [xm_of_notMem z hkS, xm_of_mem z (mem_insert_self k _), erase_insert (by grind), e,
        union_comm S T]
      ring

/-- The final count: `F₁ + F₂ = 2 (F₁/2) + F₂/2 + (2 F₂)/4`. -/
private lemma combine {R : Type*} [CommRing R] (c F₁ F₂ : R) (hc : 2 * c = 1) :
    F₁ + F₂ = 2 * (c * F₁) + c * F₂ + c * (c * (F₂ + F₂)) := by
  linear_combination (-(F₁ + (1 + c) * F₂)) * hc

/-- **The cancellation** of the terms with one `a` and three `b`'s:
`∑_{|S|=2} V_S H_S = 2 ∑_{|S|=4, i∉S} X_{S,i} J_{S,i} + (1/2) ∑_{|S|=4, i∈S} X_{S,i} L_{S,i}
+ (1/2) ∑_{|S|=6} U_S N_S`. -/
theorem cancel (z : Finset ι → MvPolynomial σ ℝ) :
    ∑ S with S.card = 2, V z S * H z S =
      2 * ∑ S with S.card = 4, ∑ i ∈ Sᶜ, xm z S i * J z S i +
        C (1 / 2) * ∑ S with S.card = 4, ∑ i ∈ S, xm z S i * L z S i +
        C (1 / 2) * ∑ S with S.card = 6, U z S * N z S := by
  have hJ : ∑ S with S.card = 4, ∑ i ∈ Sᶜ, xm z S i * J z S i =
      C (1 / 2) * ∑ S with S.card = 4, ∑ i ∈ Sᶜ, ∑ A with A ⊆ S ∧ A.card = 2,
        xm z S i * (b z (insert i A) * b z (insert i (S \ A))) := by
    simp only [J, mul_sum]
    exact sum_congr rfl fun S _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun A _ ↦ by ring
  have hL : ∑ S with S.card = 4, ∑ i ∈ S, xm z S i * L z S i =
      ∑ S with S.card = 4, ∑ i ∈ S, ∑ T with T.card = 2 ∧ Disjoint T S,
        xm z S i * (b z (insert i T) * b z (T ∪ S.erase i)) := by
    simp only [L, mul_sum]
  have hN : ∑ S with S.card = 6, U z S * N z S =
      C (1 / 2) * ∑ S with S.card = 6, ∑ i ∈ S, ∑ A with A ⊆ S ∧ A.card = 3,
        xm z S i * (b z A * b z (S \ A)) := by
    simp only [U, N, mul_sum, sum_mul]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun A _ ↦ by ring
  have hc : (2 : MvPolynomial σ ℝ) * C (1 / 2) = 1 := (mul_comm _ _).trans C_half_mul_two
  rw [hJ, hL, hN, ← case_J, ← case_L, ← case_N, lhs_eq,
    ← sum_filter_add_sum_filter_not _ (fun p ↦ p.2.1 ∈ p.2.2), filter_filter, filter_filter]
  exact combine _ _ _ hc

end FKN

end Cube

end SoS
