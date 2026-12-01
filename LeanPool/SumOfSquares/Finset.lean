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

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.SymmDiff
public import Mathlib.Tactic.Ring

/-!
# Finite sums and products

General facts that the library uses and Mathlib lacks.

* `Finset.prod_mul_prod_eq_sq_mul_prod`: `(∏_S w)(∏_T w) = (∏_{S ∩ T} w)² ∏_{S ∆ T} w`, and its
  additive form `Finset.sum_add_sum_eq_two_nsmul_sum_add_sum`.
* `Finset.two_mul_lagrange`: Lagrange's identity
  `2 ((∑ uᵢ²)(∑ vᵢ²) - (∑ uᵢ vᵢ)²) = ∑ᵢ ∑ⱼ (uᵢ vⱼ - uⱼ vᵢ)²`, and `Finset.two_mul_chebyshev`:
  Chebyshev's identity `2 (W ∑ wᵢ aᵢ bᵢ - (∑ wᵢ aᵢ)(∑ wᵢ bᵢ)) = ∑ᵢ ∑ⱼ wᵢ wⱼ (aᵢ - aⱼ)(bᵢ - bⱼ)`,
  in every commutative ring.
* Subsets: `S ∆ {i}` (`Finset.symmDiff_singleton_of_mem`, `Finset.symmDiff_singleton_of_notMem`),
  sums over the subsets of size `1` (`Finset.sum_powersetCard_one`), double counting of the
  pairs `(S, i)`, `i ∈ S`, by removing `i` (`Finset.sum_powersetCard_succ_sum`), and of the pairs
  `(i, S)`, `i ∈ I ∩ S` (`Finset.sum_sum_filter_mem`), the number `∑_{k ≤ d} C(n, k)` of subsets
  of size at most `d` (`Finset.card_filter_card_le`), products over a partition `I`, `S`,
  `Iᶜ \ S` (`Finset.prod_ite_ite`), and reindexings of sums over chains of subsets
  (`Finset.sum_powerset_sdiff`, `Finset.sum_powerset_powerset_reindex`).
* `Fintype.prod_add_smul`: `∏_j (x_j + c y_j) = ∑_J c^{|J|} ∏_j (y_j if j ∈ J, else x_j)`.
* **Telescoping** (`Finset.pow_mul_pow_sub_pow_eq_sum`): for a sequence `P` and `q = r + l`,
  `p = q + m`, `P_p^{q-r} P_r^{p-q} - P_q^{p-r}` is a sum of `l m` terms
  `(P_{i-1} P_{k+1} - P_i P_k) P_{i-1}^b P_i^{m-1-b} P_p^{l-1-a} P_q^a`, and
  `∑_{a < l} ∑_{b < m} 2 (l + b - a) = l m (l + m)` (`Finset.sum_range_sum_range_two_mul`).
-/

@[expose] public section

namespace Finset

/-- `(∏_S w)(∏_T w) = (∏_{S ∩ T} w)² ∏_{S ∆ T} w`. -/
@[to_additive sum_add_sum_eq_two_nsmul_sum_add_sum
  /-- `∑_S w + ∑_T w = 2 • ∑_{S ∩ T} w + ∑_{S ∆ T} w`. -/]
theorem prod_mul_prod_eq_sq_mul_prod {ι M : Type*} [DecidableEq ι] [CommMonoid M] (w : ι → M)
    (S T : Finset ι) :
    (∏ i ∈ S, w i) * ∏ i ∈ T, w i = (∏ i ∈ S ∩ T, w i) ^ 2 * ∏ i ∈ symmDiff S T, w i := by
  have hU : S ∪ T = symmDiff S T ∪ S ∩ T := (symmDiff_sup_inf S T).symm
  rw [← prod_union_inter, hU,
    prod_union (show Disjoint (symmDiff S T) (S ∩ T) from disjoint_symmDiff_inf S T), sq]
  ac_rfl

/-- **Lagrange's identity**, in every commutative ring. -/
theorem two_mul_lagrange {R ι : Type*} [CommRing R] (s : Finset ι) (u v : ι → R) :
    2 * ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 := by
  have e : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2 + ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * v i ^ 2 -
        2 * ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2 = (∑ i ∈ s, u i ^ 2) * ∑ j ∈ s, v j ^ 2 :=
    (sum_mul_sum _ _ _ _).symm
  have h2 : ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * v i ^ 2 = (∑ i ∈ s, u i ^ 2) * ∑ j ∈ s, v j ^ 2 := by
    rw [sum_comm]
    exact (sum_mul_sum _ _ _ _).symm
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) = (∑ i ∈ s, u i * v i) ^ 2 := by
    rw [sq, sum_mul_sum]
  rw [e, h1, h2, h3]
  ring

/-- **Chebyshev's identity**, with weights: `2 (W ∑ᵢ wᵢ aᵢ bᵢ - (∑ᵢ wᵢ aᵢ)(∑ᵢ wᵢ bᵢ)) =
∑ᵢ ∑ⱼ wᵢ wⱼ (aᵢ - aⱼ)(bᵢ - bⱼ)`, `W = ∑ᵢ wᵢ`, in every commutative ring. -/
theorem two_mul_chebyshev {R ι : Type*} [CommRing R] (s : Finset ι) (w a b : ι → R) :
    2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (a i * b i) -
        (∑ i ∈ s, w i * a i) * ∑ i ∈ s, w i * b i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((a i - a j) * (b i - b j)) := by
  have e : ∀ i j, w i * w j * ((a i - a j) * (b i - b j)) =
      w j * (w i * (a i * b i)) + w i * (w j * (a j * b j)) -
        w i * a i * (w j * b j) - w i * b i * (w j * a j) := fun i j ↦ by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

section Singleton

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}

theorem symmDiff_singleton_of_mem (h : i ∈ S) : symmDiff S {i} = S.erase i := by
  rw [symmDiff_of_ge (singleton_subset_iff.2 h), sdiff_singleton_eq_erase]

theorem symmDiff_singleton_of_notMem (h : i ∉ S) : symmDiff S {i} = insert i S := by
  rw [(disjoint_singleton_right.2 h).symmDiff_eq_sup, union_singleton]

end Singleton

/-- Products over the subsets of size `1` are products over the singletons. -/
@[to_additive sum_powersetCard_one
  /-- Sums over the subsets of size `1` are sums over the singletons. -/]
theorem prod_powersetCard_one {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : Finset ι → M) :
    ∏ t ∈ s.powersetCard 1, f t = ∏ i ∈ s, f {i} := by
  rw [powersetCard_one, prod_map]
  rfl

/-- **Double counting**: the pairs `(S, i)` with `S ⊆ s`, `|S| = m + 1`, `i ∈ S` are the pairs
`(insert i T, i)` with `T ⊆ s`, `|T| = m`, `i ∈ s ∖ T`. -/
theorem sum_powersetCard_succ_sum {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (s : Finset ι)
    (m : ℕ) (F : Finset ι → ι → M) :
    ∑ S ∈ s.powersetCard (m + 1), ∑ i ∈ S, F S i =
      ∑ T ∈ s.powersetCard m, ∑ i ∈ s \ T, F (insert i T) i := by
  rw [sum_comm' (t' := s) (s' := fun i ↦ (s.powersetCard (m + 1)).filter (i ∈ ·)) ?_,
    sum_comm' (t' := s) (s' := fun i ↦ (s.powersetCard m).filter (i ∉ ·)) ?_]
  · refine sum_congr rfl fun i hi ↦ ?_
    symm
    refine sum_nbij' (insert i) (fun S ↦ S.erase i) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powersetCard] at hT ⊢
      exact ⟨⟨insert_subset hi hT.1.1, by rw [card_insert_of_notMem hT.2, hT.1.2]⟩,
        mem_insert_self _ _⟩
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      exact ⟨⟨(erase_subset _ _).trans hS.1.1, by rw [card_erase_of_mem hS.2, hS.1.2]; rfl⟩,
        notMem_erase _ _⟩
    · intro T hT
      exact erase_insert (mem_filter.1 hT).2
    · intro S hS
      exact insert_erase (mem_filter.1 hS).2
    · intro T _
      rfl
  · intro T i
    simp only [mem_filter, mem_powersetCard, mem_sdiff]
    grind
  · intro S i
    simp only [mem_filter, mem_powersetCard]
    grind

/-- **Double counting** of the pairs `(i, S)` with `i ∈ I ∩ S`:
`∑_{i ∈ I} ∑_{S ∈ L, i ∈ S} g(S) = ∑_{S ∈ L} |I ∩ S| g(S)`. -/
theorem sum_sum_filter_mem {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (I : Finset ι)
    (L : Finset (Finset ι)) (g : Finset ι → M) :
    ∑ i ∈ I, ∑ S ∈ L with i ∈ S, g S = ∑ S ∈ L, #(I ∩ S) • g S := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const]

/-- There are `∑_{k ≤ d} C(n, k)` subsets of size at most `d` of a type with `n` elements. -/
theorem card_filter_card_le {ι : Type*} [Fintype ι] (d : ℕ) :
    #{S : Finset ι | #S ≤ d} = ∑ k ∈ range (d + 1), (Fintype.card ι).choose k := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (d + 1))
    fun S hS ↦ mem_range.2 (Nat.lt_succ_iff.2 (mem_filter.1 hS).2)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← card_univ, ← card_powersetCard, powersetCard_eq_filter, powerset_univ, filter_filter]
  congr 1
  exact filter_congr fun S _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.lt_succ_iff.1 (mem_range.1 hk), h⟩⟩

/-- A product over the three parts `I`, `S ⊆ Iᶜ`, and `Iᶜ \ S`. -/
theorem prod_ite_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {I S : Finset ι} (hS : S ⊆ Iᶜ) (x y w : ι → M) :
    ∏ j, (if j ∈ I then x j else if j ∈ S then y j else w j) =
      (∏ j ∈ I, x j) * ((∏ j ∈ S, y j) * ∏ j ∈ Iᶜ \ S, w j) := by
  rw [prod_ite, prod_ite]
  congr 2
  · ext j
    simp
  · congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hj ↦ mem_compl.1 (hS hj)
  · congr 1
    ext j
    simp

/-- Summing over the complements `S \ T` of the subsets `T ⊆ S`. -/
theorem sum_powerset_sdiff {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (S : Finset ι)
    (g : Finset ι → Finset ι → M) :
    ∑ T ∈ S.powerset, g T (S \ T) = ∑ T ∈ S.powerset, g (S \ T) T := by
  refine sum_nbij' (S \ ·) (S \ ·) (fun T _ ↦ mem_powerset.2 sdiff_subset)
    (fun T _ ↦ mem_powerset.2 sdiff_subset)
    (fun T hT ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT))
    (fun T hT ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)) fun T hT ↦ ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)]

/-- **Reindexing** the triples `(I, S, T)` with `S ⊆ Iᶜ`, `T ⊆ S` by
`(W, T, T') = (I ∪ T, T, S \ T)`, the triples with `T ⊆ W` and `T' ⊆ Wᶜ`. -/
theorem sum_powerset_powerset_reindex {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (G : Finset ι → Finset ι → Finset ι → M) :
    ∑ I : Finset ι, ∑ S ∈ Iᶜ.powerset, ∑ T ∈ S.powerset, G (I ∪ T) T (S \ T) =
      ∑ W : Finset ι, ∑ T ∈ W.powerset, ∑ T' ∈ Wᶜ.powerset, G W T T' := by
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨⟨x.1.1 ∪ x.2, x.2⟩, x.1.2 \ x.2⟩)
    (fun y ↦ ⟨⟨y.1.1 \ y.1.2, y.1.2 ∪ y.2⟩, y.1.2⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨⟨I, S⟩, T⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h ⊢
    refine ⟨subset_union_right, fun j hj ↦ ?_⟩
    rw [mem_sdiff] at hj
    simp only [mem_compl, mem_union, not_or]
    exact ⟨mem_compl.1 (h.1 hj.1), hj.2⟩
  · rintro ⟨⟨W, T⟩, T'⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h ⊢
    refine ⟨fun j hj ↦ ?_, subset_union_left⟩
    simp only [mem_compl, mem_sdiff, not_and, not_not]
    rcases mem_union.1 hj with hj | hj
    · exact fun _ ↦ hj
    · exact fun hW ↦ absurd hW (mem_compl.1 (h.2 hj))
  · rintro ⟨⟨I, S⟩, T⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h
    have hIT : Disjoint I T := disjoint_left.2 fun j hI hT ↦ mem_compl.1 (h.1 (h.2 hT)) hI
    simp only [union_sdiff_cancel_right hIT, union_sdiff_of_subset h.2]
  · rintro ⟨⟨W, T⟩, T'⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h
    have hTT : Disjoint T T' := disjoint_left.2 fun j hT hT' ↦ mem_compl.1 (h.2 hT') (h.1 hT)
    simp only [sdiff_union_of_subset h.1, union_sdiff_cancel_left hTT]

/-! ### Telescoping -/

/-- **The telescoping identity**: for every sequence `P` in a commutative ring and `q = r + l`,
`p = q + m`, `P_p^{q-r} P_r^{p-q} - P_q^{p-r} = ∑_{a < l} ∑_{b < m} (P_{i-1} P_{k+1} - P_i P_k)
P_{i-1}^b P_i^{m-1-b} P_p^{l-1-a} P_q^a`, with `i = r + a + 1` and `k = q + b`. -/
theorem pow_mul_pow_sub_pow_eq_sum {R : Type*} [CommRing R] (P : ℕ → R) (r l m : ℕ) :
    P (r + l + m) ^ l * P r ^ m - P (r + l) ^ (l + m) =
      ∑ a ∈ range l, ∑ b ∈ range m,
        (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
          (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b) * P (r + l + m) ^ (l - 1 - a) *
            P (r + l) ^ a) := by
  -- The inner sum telescopes over `k = q + b`.
  have inner : ∀ a, ∑ b ∈ range m,
      (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
        (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b)) =
      P (r + a) ^ m * P (r + l + m) - P (r + a + 1) ^ m * P (r + l) := fun a ↦ by
    have h := sum_range_sub (fun b ↦ P (r + a) ^ b * P (r + a + 1) ^ (m - b) * P (r + l + b)) m
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, add_zero, one_mul] at h
    rw [← h]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [mem_range] at hb
    rw [show m - b = m - 1 - b + 1 by omega, show m - (b + 1) = m - 1 - b by omega,
      show r + l + (b + 1) = r + l + b + 1 by ring]
    ring
  -- The outer sum telescopes over `i = r + a + 1`.
  have h := sum_range_sub' (fun a ↦ P (r + a) ^ m * P (r + l + m) ^ (l - a) * P (r + l) ^ a) l
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, add_zero] at h
  rw [show P (r + l + m) ^ l * P r ^ m - P (r + l) ^ (l + m) =
    P r ^ m * P (r + l + m) ^ l - P (r + l) ^ m * P (r + l) ^ l by ring, ← h]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mem_range] at ha
  have e : ∑ b ∈ range m, (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
      (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b) * P (r + l + m) ^ (l - 1 - a) *
        P (r + l) ^ a) =
      (∑ b ∈ range m, (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
        (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b))) *
        (P (r + l + m) ^ (l - 1 - a) * P (r + l) ^ a) := by
    rw [sum_mul]
    exact sum_congr rfl fun b _ ↦ by ring
  rw [e, inner, show l - a = l - 1 - a + 1 by omega, show l - (a + 1) = l - 1 - a by omega,
    show r + (a + 1) = r + a + 1 by ring]
  ring

/-- `∑_{a < l} ∑_{b < m} 2 (l + b - a) = l m (l + m)`: the sizes of the terms of the telescoping
identity (`Finset.pow_mul_pow_sub_pow_eq_sum`) add up to `(p - q) (q - r) (p - r)`. -/
theorem sum_range_sum_range_two_mul {R : Type*} [CommRing R] (l m : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range m, 2 * ((l : R) + b - a) = l * m * (l + m) := by
  have h₁ : ∀ n : ℕ, ∑ b ∈ range n, (b : R) * 2 = n * (n - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have h₂ : ∀ a : ℕ, ∑ b ∈ range m, 2 * ((l : R) + b - a) =
      (2 * m * l + m * (m - 1)) - m * (a * 2) := fun a ↦ by
    simp only [show ∀ b : ℕ, 2 * ((l : R) + b - a) = 2 * (l - a) + b * 2 from fun b ↦ by ring,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, h₁]
    ring
  simp only [h₂, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, h₁]
  ring

end Finset

namespace Fintype

open Finset

/-- `∏_j (x_j + c y_j) = ∑_J c^{|J|} ∏_j (y_j if j ∈ J, else x_j)`. -/
theorem prod_add_smul {ι K R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]
    [CommSemiring R] [Algebra K R] (c : K) (x y : ι → R) :
    ∏ j, (x j + c • y j) = ∑ J : Finset ι, c ^ #J • ∏ j, if j ∈ J then y j else x j := by
  rw [prod_congr rfl fun j _ ↦ add_comm (x j) (c • y j), Fintype.prod_add]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [← prod_mul_prod_compl J fun j ↦ if j ∈ J then y j else x j,
    prod_congr rfl fun j hj ↦ ite_eq_left hj,
    prod_congr rfl fun j hj ↦ ite_eq_right (mem_compl.1 hj)]
  simp only [Algebra.smul_def, prod_mul_distrib, prod_const, map_pow]
  ring

end Fintype
