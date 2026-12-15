/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Defs
public import LeanPool.SharpSingularity.TypeSum.Occupancy
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The singleton-orbit estimate (Lemma 4.1, degree three, mode `0`)

For a degree-three adjacency `A`, a vertex set `S = Z ⊔ J ⊔ H` (by the number of attached
singleton rows), a support `Sp` with `J ∪ H ⊆ Sp ⊆ S`, and a permutation-invariant weight
`0 ≤ f ≤ 1`,

  `‖∑_{supp z = Sp} f̂(a · A z)‖ ≤ 16^s (6s/n)^{m_H/2} |ker_p B_Z|`.

Proof. Write `Sp = H ⊔ S'`. Inclusion–exclusion over `T ⊆ S'` and orthogonality reduce the
`S'`-part to `p^{|T|} E_x f(x) 1[(Ax)_T = 0] e(a (A z_H)·x)`. The rows `I` that are untouched by
`S` or singleton rows attached at `H` do not meet `T`, so the weight is invariant under
permutations of `I`; a fibrewise Parseval identity then bounds the coefficient by
`P((Ax)_T = 0) / √|Ω|`, `Ω` the `Sym(I)`-orbit of `a A z_H`. The orbit has at least
`C(|I|, m_H) M(z_H)²` elements, `M(z_H)` the number of rearrangements of `z_H` (each `j ∈ H`
carries at least two attached rows), and `∑_{z_H} 1/M(z_H)` counts multisets. Finally
`p^{|T|} P((Ax)_T = 0) = |ker_p B_T| ≤ |ker_p B_Z|`.
-/

@[expose] public section


namespace SharpSingularity

namespace Orbit

open Finset Matrix

variable {n : ℕ}

/-! ### Character sums over coordinate cosets -/

section CharSum

variable {p : ℕ} [NeZero p]

/-- Orthogonality over the coset `{v : v = g on U}`. -/
theorem sum_agree_eM (U : Finset (Fin n)) (g y : Fin n → ZMod p) :
    ∑ v ∈ univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ U, v i = g i), eM p (v ⬝ᵥ y) =
      if ∀ i, i ∉ U → y i = 0 then (p : ℂ) ^ (n - U.card) * eM p (g ⬝ᵥ y) else 0 := by
  classical
  split_ifs with hy
  · have key : ∀ v ∈ univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ U, v i = g i),
        v ⬝ᵥ y = g ⬝ᵥ y := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      unfold dotProduct
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ U
      · rw [hv i hi]
      · rw [hy i hi, mul_zero, mul_zero]
    rw [sum_congr rfl fun v hv => by rw [key v hv], sum_const, card_agree_on, nsmul_eq_mul]
    push_cast
    ring
  · push Not at hy
    obtain ⟨i, hiU, hyi⟩ := hy
    obtain ⟨t, ht⟩ : ∃ t, eM p (y i * t) ≠ 1 := by
      have := ZMod.isPrimitive_stdAddChar p hyi
      by_contra h
      push Not at h
      exact this (DFunLike.ext _ _ fun t => by simpa using h t)
    set F := univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ U, v i = g i) with hF
    have hshift : ∑ v ∈ F, eM p (v ⬝ᵥ y) = ∑ v ∈ F, eM p (y i * t) * eM p (v ⬝ᵥ y) := by
      refine sum_nbij' (fun v => v - Pi.single i t) (fun v => v + Pi.single i t) ?_ ?_ ?_ ?_ ?_
      · intro v hv
        simp only [hF, mem_filter, mem_univ, true_and] at hv ⊢
        intro k hk
        have hki : k ≠ i := fun h => hiU (h ▸ hk)
        simp [hv k hk, hki]
      · intro v hv
        simp only [hF, mem_filter, mem_univ, true_and] at hv ⊢
        intro k hk
        have hki : k ≠ i := fun h => hiU (h ▸ hk)
        simp [hv k hk, hki]
      · intro v _; simp
      · intro v _; simp
      · intro v _
        rw [← AddChar.map_add_eq_mul, sub_dotProduct, single_dotProduct]
        congr 1
        ring
    rw [← mul_sum] at hshift
    have h1 : (1 - eM p (y i * t)) * ∑ v ∈ F, eM p (v ⬝ᵥ y) = 0 := by
      linear_combination hshift
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h).symm ht
    · exact h

/-- Full orthogonality: `∑_v e(v · y) = p^n 1[y = 0]`. -/
theorem sum_all_eM (y : Fin n → ZMod p) :
    ∑ v : Fin n → ZMod p, eM p (v ⬝ᵥ y) = if y = 0 then (p : ℂ) ^ n else 0 := by
  have := sum_agree_eM (∅ : Finset (Fin n)) 0 y
  rw [filter_true_of_mem (fun v _ => by simp)] at this
  simp only [Finset.notMem_empty,
    card_empty, Nat.sub_zero, zero_dotProduct, AddChar.map_zero_eq_one, mul_one,
    not_false_eq_true, forall_const] at this
  rw [this]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩

end CharSum

/-! ### Structure of a degree-three adjacency near `S` -/

section Struct

variable {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)}

theorem eq_zero_of_rowCnt_zero (hA : IsDeg3 A) {i j : Fin n} (h : rowCnt A S i = 0)
    (hj : j ∈ S) : A i j = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun k _ => hA.1 i k)).mp h j hj

theorem eq_zero_of_sing (hA : IsDeg3 A) {i j k : Fin n} (h : SingAt A S i j) (hk : k ∈ S)
    (hkj : k ≠ j) : A i k = 0 := by
  obtain ⟨hjS, hrow, hij⟩ := h
  unfold rowCnt at hrow
  rw [← add_sum_erase _ _ hjS, hij] at hrow
  have h0 : ∑ x ∈ S.erase j, A i x = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg (fun x _ => hA.1 i x)).mp h0 k (mem_erase.mpr ⟨hkj, hk⟩)

theorem sing_unique (hA : IsDeg3 A) {i j j' : Fin n} (h : SingAt A S i j)
    (h' : SingAt A S i j') : j = j' := by
  by_contra hne
  have := eq_zero_of_sing hA h h'.1 (Ne.symm hne)
  rw [h'.2.2] at this
  exact one_ne_zero this

/-- The rows singleton-attached at `H`. -/
def rSet (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ j ∈ hSet A S, SingAt A S i j

/-- The rows `I`: untouched by `S`, or singleton-attached at `H`. -/
def iSet (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => rowCnt A S i = 0 ∨ ∃ j ∈ hSet A S, SingAt A S i j

theorem rSet_subset_iSet : rSet A S ⊆ iSet A S := by
  intro i hi
  simp only [rSet, iSet, mem_filter, mem_univ, true_and] at hi ⊢
  exact Or.inr hi

/-- Columns of `S ∖ H` do not meet the rows `I`. -/
theorem eq_zero_of_mem_iSet (hA : IsDeg3 A) {i j : Fin n} (hi : i ∈ iSet A S) (hj : j ∈ S)
    (hjH : j ∉ hSet A S) : A i j = 0 := by
  simp only [iSet, mem_filter, mem_univ, true_and] at hi
  rcases hi with h | ⟨j', hj', hs⟩
  · exact eq_zero_of_rowCnt_zero hA h hj
  · exact eq_zero_of_sing hA hs hj (fun h => hjH (h ▸ hj'))

theorem card_rSet (hA : IsDeg3 A) : (rSet A S).card = mHCnt A S := by
  classical
  have : rSet A S = (hSet A S).biUnion fun j => univ.filter fun i => SingAt A S i j := by
    ext i
    simp [rSet]
  rw [this, card_biUnion]
  · rfl
  · intro j _ j' _ hjj'
    simp only [Function.onFun, disjoint_left, mem_filter, mem_univ, true_and]
    intro i h h'
    exact hjj' (sing_unique hA h h')

theorem rowCnt_nonneg (hA : IsDeg3 A) (i : Fin n) : 0 ≤ rowCnt A S i :=
  sum_nonneg fun k _ => hA.1 i k

/-- At most `3s` rows are touched by `S`. -/
theorem card_touched_le (hA : IsDeg3 A) :
    (univ.filter fun i => rowCnt A S i ≠ 0).card ≤ 3 * S.card := by
  have htot : ∑ i, rowCnt A S i = 3 * S.card := by
    have hc : ∑ i, rowCnt A S i = ∑ j ∈ S, ∑ i, A i j := by
      unfold rowCnt; exact Finset.sum_comm
    rw [hc]
    have : ∀ j ∈ S, ∑ i, A i j = 3 := fun j _ => by
      rw [← hA.2.2 j]; exact sum_congr rfl fun i _ => hA.2.1 i j
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    ring
  have h1 : ((univ.filter fun i => rowCnt A S i ≠ 0).card : ℤ) ≤
      ∑ i ∈ univ.filter (fun i => rowCnt A S i ≠ 0), rowCnt A S i := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    have := (mem_filter.mp hi).2
    have := rowCnt_nonneg (S := S) hA i
    push_cast
    omega
  have h2 : ∑ i ∈ univ.filter (fun i => rowCnt A S i ≠ 0), rowCnt A S i ≤ ∑ i, rowCnt A S i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => rowCnt_nonneg hA i
  have : ((univ.filter fun i => rowCnt A S i ≠ 0).card : ℤ) ≤ 3 * S.card := by
    rw [← htot]; exact h1.trans h2
  exact_mod_cast this

theorem rSet_subset_touched : rSet A S ⊆ univ.filter fun i => rowCnt A S i ≠ 0 := by
  intro i hi
  simp only [rSet, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨j, _, hs⟩ := hi
  rw [hs.2.1]; exact one_ne_zero

/-- `n + m_H ≤ |I| + 3s`. -/
theorem card_iSet (hA : IsDeg3 A) : n + mHCnt A S ≤ (iSet A S).card + 3 * S.card := by
  classical
  set Tch := univ.filter fun i => rowCnt A S i ≠ 0
  have hcov : (univ : Finset (Fin n)) ⊆ iSet A S ∪ (Tch \ rSet A S) := by
    intro i _
    by_cases h : rowCnt A S i = 0
    · exact mem_union_left _ (by simp [iSet, h])
    · by_cases hr : i ∈ rSet A S
      · exact mem_union_left _ (rSet_subset_iSet hr)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨by simp [Tch, h], hr⟩)
  have h1 := card_le_card hcov
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le (iSet A S) (Tch \ rSet A S)
  have h3 : (Tch \ rSet A S).card = Tch.card - (rSet A S).card :=
    card_sdiff_of_subset rSet_subset_touched
  have h4 : Tch.card ≤ 3 * S.card := card_touched_le hA
  have h5 : (rSet A S).card ≤ Tch.card := card_le_card rSet_subset_touched
  rw [card_rSet hA] at h3 h5
  omega

theorem mHCnt_le (hA : IsDeg3 A) : mHCnt A S ≤ 3 * S.card := by
  rw [← card_rSet hA]
  exact (card_le_card rSet_subset_touched).trans (card_touched_le hA)

end Struct

/-! ### Inclusion–exclusion and splitting of supports -/

section Supports

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem ie_point (S' : Finset (Fin n)) (y : Fin n → ZMod p) :
    (if ∀ i, y i ≠ 0 ↔ i ∈ S' then (1 : ℂ) else 0) =
      ∑ T ∈ S'.powerset, (-1 : ℂ) ^ (S' \ T).card *
        (if ∀ i, i ∉ T → y i = 0 then 1 else 0) := by
  classical
  by_cases hout : ∀ i, i ∉ S' → y i = 0
  · have hprod : (if ∀ i, y i ≠ 0 ↔ i ∈ S' then (1 : ℂ) else 0) =
        ∏ j ∈ S', (1 + (if y j = 0 then -1 else 0)) := by
      by_cases h : ∀ i, y i ≠ 0 ↔ i ∈ S'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        refine (prod_eq_one fun j hj => ?_).symm
        have := (h j).mpr hj
        simp [this]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        push Not at h
        obtain ⟨i, hi⟩ := h
        have hiS : i ∈ S' ∧ y i = 0 := by
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (hout i h2) h1
          · exact ⟨h2, h1⟩
        refine (prod_eq_zero hiS.1 ?_).symm
        simp [hiS.2]
    rw [hprod, prod_add]
    refine sum_congr rfl fun T hT => ?_
    rw [prod_const_one, one_mul, prod_ite_zero, prod_const]
    have hT' := mem_powerset.mp hT
    have : (∀ j ∈ S' \ T, y j = 0) ↔ ∀ i, i ∉ T → y i = 0 := by
      constructor
      · intro h i hi
        by_cases hiS : i ∈ S'
        · exact h i (mem_sdiff.mpr ⟨hiS, hi⟩)
        · exact hout i hiS
      · intro h j hj
        exact h j (mem_sdiff.mp hj).2
    by_cases h : ∀ i, i ∉ T → y i = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (this.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true
      h), mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (this.mp h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
  · push Not at hout
    obtain ⟨i, hiS, hyi⟩ := hout
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hiS ((h i).mp hyi)))]
    refine (sum_eq_zero fun T hT => ?_).symm
    have : ¬ ∀ i, i ∉ T → y i = 0 := fun h =>
      hyi (h i (fun hiT => hiS (mem_powerset.mp hT hiT)))
    rw [ite_eq_right_of_eq_false _ _ (eq_false this), mul_zero]

/-- Inclusion–exclusion over the support. -/
theorem sum_suppEq_ie (S' : Finset (Fin n)) (G : (Fin n → ZMod p) → ℂ) :
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, y i ≠ 0 ↔ i ∈ S'), G y =
      ∑ T ∈ S'.powerset, (-1 : ℂ) ^ (S' \ T).card *
        ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0), G y := by
  classical
  rw [sum_filter]
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have key : ∑ T ∈ S'.powerset, (-1 : ℂ) ^ (S' \ T).card *
      (if ∀ i, i ∉ T → y i = 0 then G y else 0) =
      (∑ T ∈ S'.powerset, (-1 : ℂ) ^ (S' \ T).card *
        (if ∀ i, i ∉ T → y i = 0 then 1 else 0)) * G y := by
    rw [sum_mul]
    refine sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [key, ← ie_point]
  split_ifs <;> ring

/-- Splitting a support `H ⊔ S'`. -/
theorem sum_suppEq_split {H S' : Finset (Fin n)} (hd : Disjoint H S')
    (F : (Fin n → ZMod p) → ℂ) :
    ∑ z ∈ univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ H ∪ S'), F z =
      ∑ z ∈ univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ H),
        ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, y i ≠ 0 ↔ i ∈ S'), F (z + y) := by
  classical
  rw [← sum_product']
  have hdis : ∀ i, i ∈ H → i ∉ S' := fun i hi hi' => disjoint_left.mp hd hi hi'
  refine (sum_nbij' (fun zy => zy.1 + zy.2)
    (fun z => (fun i => if i ∈ H then z i else 0, fun i => if i ∈ H then 0 else z i))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨z, y⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨hz, hy⟩ := h
    intro i
    by_cases hiH : i ∈ H
    · have hyi : y i = 0 := by
        by_contra h; exact hdis i hiH ((hy i).mp h)
      simp [hyi, (hz i).mpr hiH, hiH]
    · have hzi : z i = 0 := by
        by_contra h; exact hiH ((hz i).mp h)
      simp only [Pi.add_apply, hzi, zero_add, mem_union, hiH, false_or]
      exact hy i
  · intro z h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hiH : i ∈ H
      · simp only [hiH, ite_true, iff_true]
        exact (h i).mpr (mem_union_left _ hiH)
      · simp [hiH]
    · by_cases hiH : i ∈ H
      · simp [hiH, hdis i hiH]
      · simp only [hiH, ite_false]
        rw [h i]
        simp [hiH]
  · rintro ⟨z, y⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h
    obtain ⟨hz, hy⟩ := h
    ext i
    · by_cases hiH : i ∈ H
      · have hyi : y i = 0 := by
          by_contra h; exact hdis i hiH ((hy i).mp h)
        simp [hiH, hyi]
      · have hzi : z i = 0 := by
          by_contra h; exact hiH ((hz i).mp h)
        simp [hiH, hzi]
    · by_cases hiH : i ∈ H
      · have hyi : y i = 0 := by
          by_contra h; exact hdis i hiH ((hy i).mp h)
        simp [hiH, hyi]
      · have hzi : z i = 0 := by
          by_contra h; exact hiH ((hz i).mp h)
        simp [hiH, hzi]
  · intro z _
    ext i
    by_cases hiH : i ∈ H <;> simp [hiH]
  · intro _ _; rfl

end Supports

/-! ### The `T`-sum: orthogonality in the `S'` coordinates -/

section TSum

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem mulVec_dot_symm {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : Mᵀ = M)
    (y x : Fin n → ZMod p) : (M *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (M *ᵥ x) := by
  conv_rhs => rw [← hM]
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  exact dotProduct_comm _ _

theorem sum_Y_eM (T : Finset (Fin n)) (w : Fin n → ZMod p) :
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0), eM p (y ⬝ᵥ w) =
      if ∀ j ∈ T, w j = 0 then (p : ℂ) ^ T.card else 0 := by
  classical
  have hf : univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0) =
      univ.filter (fun y : Fin n → ZMod p => ∀ i ∈ univ \ T, y i = (0 : Fin n → ZMod p) i) := by
    ext y; simp
  rw [hf, sum_agree_eM]
  have hc : n - (univ \ T).card = T.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  simp only [mem_sdiff, mem_univ, true_and, not_not, zero_dotProduct, AddChar.map_zero_eq_one,
    mul_one, hc]

/-- **The `T`-sum.** -/
theorem sum_Y_fhat [Fact p.Prime] {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : Mᵀ = M)
    (f : (Fin n → ZMod p) → ℝ) {a : ZMod p} (ha : a ≠ 0) (T : Finset (Fin n))
    (z : Fin n → ZMod p) :
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
        fhat p f (a • (M *ᵥ (z + y))) =
      ((p : ℂ) ^ n)⁻¹ * (p : ℂ) ^ T.card *
        ∑ x, ((f x * (if ∀ j ∈ T, (M *ᵥ x) j = 0 then 1 else 0) : ℝ) : ℂ) *
          eM p ((a • (M *ᵥ z)) ⬝ᵥ x) := by
  classical
  have h1 : ∀ y x, (a • (M *ᵥ (z + y))) ⬝ᵥ x = (a • (M *ᵥ z)) ⬝ᵥ x + y ⬝ᵥ (a • (M *ᵥ x)) := by
    intro y x
    rw [mulVec_add, smul_add, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, mulVec_dot_symm hM y]
  have hf : ∀ y, fhat p f (a • (M *ᵥ (z + y))) = ((p : ℂ) ^ n)⁻¹ *
      ∑ x, (f x : ℂ) * eM p ((a • (M *ᵥ z)) ⬝ᵥ x) * eM p (y ⬝ᵥ (a • (M *ᵥ x))) := by
    intro y
    unfold fhat
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [h1, AddChar.map_add_eq_mul, mul_assoc]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_Y_eM]
  have h2 : (∀ j ∈ T, (a • (M *ᵥ x)) j = 0) ↔ ∀ j ∈ T, (M *ᵥ x) j = 0 := by
    simp [ha]
  by_cases h : ∀ j ∈ T, (M *ᵥ x) j = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h2.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    push_cast; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (h2.mp h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]
    push_cast; ring

end TSum

/-! ### Fibrewise Parseval and permutation invariance -/

section Parseval

variable {p : ℕ} [NeZero p]

/-- The unnormalized Fourier transform of a real weight. -/
noncomputable def Qf (φ : (Fin n → ZMod p) → ℝ) (u : Fin n → ZMod p) : ℂ :=
  ∑ x, (φ x : ℂ) * eM p (u ⬝ᵥ x)

theorem Qf_comp_perm (φ : (Fin n → ZMod p) → ℝ) (π : Equiv.Perm (Fin n))
    (hφ : ∀ x, φ (x ∘ π) = φ x) (u : Fin n → ZMod p) : Qf φ (u ∘ π) = Qf φ u := by
  unfold Qf
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun x => ?_
  have : (Equiv.arrowCongr π.symm (Equiv.refl (ZMod p))) x = x ∘ π := by
    ext i; simp [Equiv.arrowCongr_apply]
  rw [this, hφ, comp_equiv_dotProduct_comp_equiv]

/-- Counting pairs agreeing on `I` inside a set determined off `I`. -/
theorem card_pairs_le (I : Finset (Fin n)) (K : Finset (Fin n → ZMod p))
    (hK : ∀ x x', (∀ i, i ∉ I → x i = x' i) → (x ∈ K ↔ x' ∈ K)) :
    (p : ℝ) ^ I.card * ∑ x ∈ K, ((K.filter fun x' => ∀ i ∈ I, x' i = x i).card : ℝ) ≤
      (K.card : ℝ) ^ 2 := by
  classical
  set K0 := K.filter fun x => ∀ i ∈ I, x i = 0
  -- each fibre injects into `K0`
  have hfib : ∀ x ∈ K, (K.filter fun x' => ∀ i ∈ I, x' i = x i).card ≤ K0.card := by
    intro x _
    refine card_le_card_of_injOn (fun x' i => if i ∈ I then 0 else x' i) ?_ ?_
    · intro x' hx'
      simp only [coe_filter, Set.mem_ofPred] at hx'
      simp only [K0, coe_filter, Set.mem_ofPred]
      refine ⟨(hK _ _ fun i hi => by simp [hi]).mp hx'.1, fun i hi => by simp [hi]⟩
    · intro x1 h1 x2 h2 h
      simp only [coe_filter, Set.mem_ofPred] at h1 h2
      ext i
      by_cases hi : i ∈ I
      · rw [h1.2 i hi, h2.2 i hi]
      · have := congrFun h i; simpa [hi] using this
  -- `K0 × V_I ↪ K`
  have hV : (p : ℝ) ^ I.card * K0.card ≤ K.card := by
    set V := univ.filter fun t : Fin n → ZMod p => ∀ i ∈ univ \ I, t i = (0 : Fin n → ZMod p) i
    have hVc : V.card = p ^ I.card := by
      rw [card_agree_on, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      congr 1
      have := card_le_univ I
      rw [Fintype.card_fin] at this
      omega
    have : (K0 ×ˢ V).card ≤ K.card := by
      refine card_le_card_of_injOn (fun kt => kt.1 + kt.2) ?_ ?_
      · rintro ⟨k, t⟩ h
        simp only [K0, V, coe_product, coe_filter, mem_sdiff, mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred, Pi.zero_apply] at h
        simp only [mem_coe]
        refine (hK k _ fun i hi => ?_).mp h.1.1
        simp [h.2 i hi]
      · rintro ⟨k1, t1⟩ h1 ⟨k2, t2⟩ h2 h
        simp only [K0, V, coe_product, coe_filter, mem_sdiff, mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred, Pi.zero_apply] at h1 h2
        simp only at h
        have hk : k1 = k2 := by
          ext i
          have := congrFun h i
          by_cases hi : i ∈ I
          · rw [h1.1.2 i hi, h2.1.2 i hi]
          · simpa [h1.2 i hi, h2.2 i hi] using this
        subst hk
        have : t1 = t2 := by
          ext i; have := congrFun h i; simpa using this
        rw [this]
    rw [card_product, hVc] at this
    have : ((K0.card * p ^ I.card : ℕ) : ℝ) ≤ K.card := by exact_mod_cast this
    push_cast at this
    linarith
  calc (p : ℝ) ^ I.card * ∑ x ∈ K, ((K.filter fun x' => ∀ i ∈ I, x' i = x i).card : ℝ)
      ≤ (p : ℝ) ^ I.card * ∑ _x ∈ K, (K0.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (by positivity)
        exact_mod_cast hfib x hx
    _ = K.card * ((p : ℝ) ^ I.card * K0.card) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ K.card * K.card := by gcongr
    _ = (K.card : ℝ) ^ 2 := by ring

/-- **Fibrewise Parseval.** -/
theorem sum_fiber_normSq_le (I : Finset (Fin n)) (K : Finset (Fin n → ZMod p))
    (hK : ∀ x x', (∀ i, i ∉ I → x i = x' i) → (x ∈ K ↔ x' ∈ K))
    (φ : (Fin n → ZMod p) → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφK : ∀ x, φ x ≤ if x ∈ K then 1 else 0)
    (u : Fin n → ZMod p) :
    ∑ v ∈ univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ univ \ I, v i = u i), ‖Qf φ v‖ ^ 2 ≤
      (K.card : ℝ) ^ 2 := by
  classical
  set F := univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ univ \ I, v i = u i)
  have hcI : n - (univ \ I).card = I.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  -- expand `‖Q v‖²`
  have hexp : ((∑ v ∈ F, ‖Qf φ v‖ ^ 2 : ℝ) : ℂ) = ∑ x, ∑ x', (φ x : ℂ) * φ x' *
      (if ∀ i ∈ I, x i = x' i then (p : ℂ) ^ I.card * eM p (u ⬝ᵥ (x - x')) else 0) := by
    push_cast
    have h1 : ∀ v, ((‖Qf φ v‖ : ℝ) : ℂ) ^ 2 =
        ∑ x, ∑ x', (φ x : ℂ) * φ x' * eM p (v ⬝ᵥ (x - x')) := by
      intro v
      rw [← Complex.conj_mul', mul_comm]
      unfold Qf
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, dotProduct_sub,
        sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    rw [← mul_sum, sum_agree_eM, hcI]
    congr 1
    simp only [mem_sdiff, mem_univ, true_and, not_not, Pi.sub_apply, sub_eq_zero]
  have hnn : 0 ≤ ∑ v ∈ F, ‖Qf φ v‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hnorm : ∑ v ∈ F, ‖Qf φ v‖ ^ 2 = ‖((∑ v ∈ F, ‖Qf φ v‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm, hexp]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun x _ => norm_sum_le _ _) ?_
  have hterm : ∀ x x', ‖(φ x : ℂ) * φ x' *
      (if ∀ i ∈ I, x i = x' i then (p : ℂ) ^ I.card * eM p (u ⬝ᵥ (x - x')) else 0)‖ ≤
      (p : ℝ) ^ I.card * ((if x ∈ K then 1 else 0) *
        (if x' ∈ K ∧ ∀ i ∈ I, x' i = x i then 1 else 0)) := by
    intro x x'
    have hx := hφK x
    have hx' := hφK x'
    have h0 := hφ0 x
    have h0' := hφ0 x'
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg h0']
    by_cases hI : ∀ i ∈ I, x i = x' i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hI), norm_mul, AddChar.norm_apply, mul_one, norm_pow,
      Complex.norm_natCast]
      have hI' : ∀ i ∈ I, x' i = x i := fun i hi => (hI i hi).symm
      have hp : (0 : ℝ) ≤ (p : ℝ) ^ I.card := by positivity
      by_cases hk : x ∈ K
      · by_cases hk' : x' ∈ K
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hk),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hk', hI'⟩)]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hx
          rw [ite_eq_left_of_eq_true _ _ (eq_true hk')] at hx'
          have : φ x * φ x' ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this hp]
        · have : φ x' = 0 := le_antisymm (by simpa [hk'] using hx') h0'
          rw [this]; simp only [mul_zero, zero_mul]; split_ifs <;> positivity
      · have : φ x = 0 := le_antisymm (by simpa [hk] using hx) h0
        rw [this]; simp only [zero_mul]; split_ifs <;> positivity
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hI), norm_zero, mul_zero]
      positivity
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun x' _ => hterm x x') ?_
  simp_rw [← mul_sum]
  refine le_trans (le_of_eq ?_) (card_pairs_le I K hK)
  congr 1
  have h1 : ∀ x, (if x ∈ K then (1 : ℝ) else 0) *
      ∑ x', (if x' ∈ K ∧ ∀ i ∈ I, x' i = x i then (1 : ℝ) else 0) =
      if x ∈ K then ((K.filter fun x' => ∀ i ∈ I, x' i = x i).card : ℝ) else 0 := by
    intro x
    split_ifs
    · rw [one_mul, sum_boole]
      congr 2
      ext x'; simp
    · rw [zero_mul]
  simp_rw [h1]
  rw [← sum_filter]
  congr 1
  ext x; simp

end Parseval

/-! ### Permutations from equal value counts -/

section Perm

/-- Two words agreeing off `I` with the same value counts on `I` differ by a permutation
fixing the complement of `I`. -/
theorem exists_perm_of_counts {β : Type*} [DecidableEq β] (I : Finset (Fin n))
    (u v : Fin n → β) (hO : ∀ i, i ∉ I → u i = v i)
    (hc : ∀ b, (I.filter fun i => u i = b).card = (I.filter fun i => v i = b).card) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, i ∉ I → π i = i) ∧ ∀ i, u (π i) = v i := by
  classical
  let κ : (Fin n → β) → Fin n → Fin n ⊕ β := fun w i => if i ∈ I then Sum.inr (w i) else Sum.inl i
  have hcard : ∀ c, Fintype.card {a // κ v a = c} = Fintype.card {a // κ u a = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases c with j | b
    · congr 1
      ext a
      simp only [κ, mem_filter, mem_univ, true_and]
      split_ifs <;> simp
    · have h1 : ∀ w : Fin n → β, (univ.filter fun a => κ w a = Sum.inr b) =
          I.filter fun i => w i = b := by
        intro w
        ext a
        simp only [κ, mem_filter, mem_univ, true_and]
        split_ifs with ha <;> simp [ha]
      rw [h1, h1, hc]
  obtain ⟨π, hπmap⟩ : ∃ π : Equiv.Perm (Fin n), ∀ a, κ u (π a) = κ v a :=
    ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hcard c)),
      Equiv.ofFiberEquiv_map _⟩
  refine ⟨π, fun i hi => ?_, fun i => ?_⟩
  · have := hπmap i
    by_cases h : π i ∈ I
    · simp [κ, h, hi] at this
    · simpa [κ, h, hi] using this
  · have := hπmap i
    by_cases hi : i ∈ I
    · by_cases h : π i ∈ I
      · simpa [κ, h, hi] using this
      · simp [κ, h, hi] at this
    · by_cases h : π i ∈ I
      · simp [κ, h, hi] at this
      · simp only [κ, h, hi, ite_false, Sum.inl.injEq] at this
        rw [this, hO i hi]

theorem perm_mem_iff {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i, i ∉ I → π i = i) (i : Fin n) : π i ∈ I ↔ i ∈ I := by
  constructor
  · intro h
    by_contra hi
    rw [hπ i hi] at h
    exact hi h
  · intro h
    by_contra hi
    have := hπ _ hi
    rw [π.injective this] at hi
    exact hi h

theorem card_filter_comp_perm {β : Type*} [DecidableEq β] {I : Finset (Fin n)}
    {π : Equiv.Perm (Fin n)} (hπ : ∀ i, i ∉ I → π i = i) (w : Fin n → β) (b : β) :
    (I.filter fun i => w (π i) = b).card = (I.filter fun i => w i = b).card := by
  classical
  refine card_bij (fun i _ => π i) (fun i hi => ?_) (fun i _ j _ h => π.injective h)
    (fun j hj => ⟨π.symm j, ?_, by simp⟩)
  · simp only [mem_filter] at hi ⊢
    exact ⟨(perm_mem_iff hπ i).mpr hi.1, hi.2⟩
  · simp only [mem_filter] at hj ⊢
    refine ⟨(perm_mem_iff hπ _).mp (by simpa using hj.1), by simpa using hj.2⟩

end Perm

/-! ### The adjacency modulo `p` near `S` -/

section Adj

variable {p : ℕ} [Fact p.Prime] {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)}

/-- The adjacency modulo `p`. -/
abbrev Mp (A : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  A.map (Int.cast : ℤ → ZMod p)

omit [Fact (Nat.Prime p)] in
theorem Mp_transpose (hA : IsDeg3 A) : (Mp A p)ᵀ = Mp A p := by
  ext i j; simp [Mp, hA.2.1 j i]

theorem mulVec_sing (hA : IsDeg3 A) {y : Fin n → ZMod p} (hy : ∀ k, k ∉ S → y k = 0)
    {i j : Fin n} (h : SingAt A S i j) : (Mp A p *ᵥ y) i = y j := by
  simp only [mulVec, dotProduct, map_apply]
  rw [sum_eq_single j]
  · rw [h.2.2]; simp
  · intro k _ hkj
    by_cases hk : k ∈ S
    · rw [eq_zero_of_sing hA h hk hkj]; simp
    · rw [hy k hk, mul_zero]
  · simp

theorem mulVec_untouched (hA : IsDeg3 A) {y : Fin n → ZMod p} (hy : ∀ k, k ∉ S → y k = 0)
    {i : Fin n} (h : rowCnt A S i = 0) : (Mp A p *ᵥ y) i = 0 := by
  simp only [mulVec, dotProduct, map_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ S
  · rw [eq_zero_of_rowCnt_zero hA h hk]; simp
  · rw [hy k hk, mul_zero]

theorem mulVec_agree (hA : IsDeg3 A) {x x' : Fin n → ZMod p}
    (hx : ∀ i, i ∉ iSet A S → x i = x' i) {j : Fin n} (hj : j ∈ S) (hjH : j ∉ hSet A S) :
    (Mp A p *ᵥ x) j = (Mp A p *ᵥ x') j := by
  simp only [mulVec, dotProduct, map_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ iSet A S
  · rw [hA.2.1 j k, eq_zero_of_mem_iSet hA hk hj hjH]; simp
  · rw [hx k hk]

/-- `p^{|T|} #{x : (Ax)_T = 0} = p^n |ker B_T|`. -/
theorem card_K_eq {M : Matrix (Fin n) (Fin n) (ZMod p)} (hM : Mᵀ = M) (T : Finset (Fin n)) :
    p ^ T.card * (univ.filter fun x : Fin n → ZMod p => ∀ j ∈ T, (M *ᵥ x) j = 0).card =
      p ^ n * (univ.filter fun y : Fin n → ZMod p =>
        (∀ i, i ∉ T → y i = 0) ∧ M *ᵥ y = 0).card := by
  classical
  have h1 : (p : ℂ) ^ T.card *
      ((univ.filter fun x : Fin n → ZMod p => ∀ j ∈ T, (M *ᵥ x) j = 0).card : ℂ) =
      ∑ x : Fin n → ZMod p, ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
        eM p (y ⬝ᵥ (M *ᵥ x)) := by
    rw [← sum_boole, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_Y_eM]
    split_ifs <;> simp
  have h2 : ∀ y : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eM p (y ⬝ᵥ (M *ᵥ x)) =
      if M *ᵥ y = 0 then (p : ℂ) ^ n else 0 := by
    intro y
    rw [← sum_all_eM]
    refine sum_congr rfl fun x _ => ?_
    rw [← mulVec_dot_symm hM, dotProduct_comm]
  have h3 : (p : ℂ) ^ T.card *
      ((univ.filter fun x : Fin n → ZMod p => ∀ j ∈ T, (M *ᵥ x) j = 0).card : ℂ) =
      (p : ℂ) ^ n * ((univ.filter fun y : Fin n → ZMod p =>
        (∀ i, i ∉ T → y i = 0) ∧ M *ᵥ y = 0).card : ℂ) := by
    rw [h1, sum_comm]
    simp_rw [h2]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
    ring
  exact_mod_cast h3

/-- Kernel vectors supported in `T ⊆ S ∖ H` are supported in `Z`. -/
theorem card_kerT_le (hA : IsDeg3 A) {T : Finset (Fin n)}
    (hT : ∀ j ∈ T, j ∈ S ∧ j ∉ hSet A S) :
    (univ.filter fun y : Fin n → ZMod p => (∀ i, i ∉ T → y i = 0) ∧ Mp A p *ᵥ y = 0).card ≤
      kerOn A (zSet A S) p := by
  unfold kerOn
  refine card_le_card fun y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  refine ⟨fun i hiZ => ?_, hy.2⟩
  by_cases hiT : i ∈ T
  · obtain ⟨hiS, _⟩ := hT i hiT
    have hpos : 0 < hCnt A S i := by
      rcases Nat.eq_zero_or_pos (hCnt A S i) with h | h
      · exact absurd (show i ∈ zSet A S from mem_filter.mpr ⟨hiS, h⟩) hiZ
      · exact h
    obtain ⟨r, hr⟩ := card_pos.mp hpos
    have hr' : SingAt A S r i := (mem_filter.mp hr).2
    have hyS : ∀ k, k ∉ S → y k = 0 := fun k hk => hy.1 k (fun hkT => hk (hT k hkT).1)
    have := congrFun hy.2 r
    rw [mulVec_sing hA hyS hr'] at this
    exact this
  · exact hy.1 i hiT

end Adj

/-! ### Value counts -/

section Counts

/-- Value counts of `f` on `X`. -/
def cntF {β : Type*} [DecidableEq β] (X : Finset (Fin n)) (f : Fin n → β) (c : β) : ℕ :=
  (X.filter fun i => f i = c).card

variable {β : Type*} [DecidableEq β]

theorem cntF_union {X Y : Finset (Fin n)} (h : Disjoint X Y) (f : Fin n → β) (c : β) :
    cntF (X ∪ Y) f c = cntF X f c + cntF Y f c := by
  unfold cntF; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem cntF_congr {X : Finset (Fin n)} {f g : Fin n → β} (h : ∀ i ∈ X, f i = g i) (c : β) :
    cntF X f c = cntF X g c := by
  unfold cntF; congr 1; exact filter_congr fun i hi => by rw [h i hi]

theorem cntF_image {X : Finset (Fin n)} {r : Fin n → Fin n} (hr : Set.InjOn r X)
    (f : Fin n → β) (c : β) : cntF (X.image r) f c = cntF X (f ∘ r) c := by
  unfold cntF
  rw [filter_image, card_image_of_injOn (hr.mono (coe_subset.mpr (filter_subset _ _)))]
  rfl

theorem cntF_of_map_eq {H : Finset (Fin n)} {z z' : Fin n → β}
    (h : H.val.map z' = H.val.map z) (c : β) : cntF H z' c = cntF H z c := by
  have e : ∀ y : Fin n → β, cntF H y c = Multiset.count c (H.val.map y) := by
    intro y
    rw [Multiset.count_map, cntF, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun x _ => eq_comm
  rw [e, e, h]

theorem cntF_smul {p : ℕ} [Fact p.Prime] {H : Finset (Fin n)} {a : ZMod p} (ha : a ≠ 0)
    (y : Fin n → ZMod p) (c : ZMod p) :
    cntF H (fun j => a * y j) c = cntF H y (a⁻¹ * c) := by
  unfold cntF; congr 1; exact filter_congr fun j _ => (eq_inv_mul_iff_mul_eq₀ ha).symm

/-- A permutation fixing the complement of `I` moving `U` onto `R`. -/
theorem exists_perm_onto {I R U : Finset (Fin n)} (hRI : R ⊆ I) (hUI : U ⊆ I)
    (hc : U.card = R.card) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, i ∉ I → π i = i) ∧ ∀ i, (π i ∈ R ↔ i ∈ U) := by
  classical
  obtain ⟨π, h1, h2⟩ := exists_perm_of_counts I (fun i => decide (i ∈ R))
    (fun i => decide (i ∈ U)) (fun i hi => by
      have : i ∉ R := fun h => hi (hRI h)
      have : i ∉ U := fun h => hi (hUI h)
      simp [*]) (fun b => by
      cases b
      · simp only [decide_eq_false_iff_not]
        rw [← sdiff_eq_filter, ← sdiff_eq_filter, card_sdiff_of_subset hRI,
          card_sdiff_of_subset hUI, hc]
      · simp only [decide_eq_true_eq]
        rw [filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr hRI,
          inter_eq_right.mpr hUI, hc])
  exact ⟨π, h1, fun i => by simpa using h2 i⟩

/-- `∑_x 1/|fibre(x)| = #fibres`. -/
theorem sum_inv_card_fiber {α γ : Type*} [DecidableEq γ] (D : Finset α) (g : α → γ) :
    ∑ x ∈ D, (1 / ((D.filter fun y => g y = g x).card : ℝ)) = (D.image g).card := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := g) (t := D.image g) (fun x hx => mem_image_of_mem g hx)]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hb
  have hcard : 0 < (D.filter fun y => g y = g x0).card := card_pos.mpr ⟨x0, by simp [hx0]⟩
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
  rw [sum_const, nsmul_eq_mul, Nat.cast_one]
  field_simp

end Counts

/-! ### The orbit of `a A z_H` -/

section OrbitCount

variable {p : ℕ} [Fact p.Prime] {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)}

/-- Words with support exactly `H`. -/
def suppSet (p : ℕ) [NeZero p] (H : Finset (Fin n)) : Finset (Fin n → ZMod p) :=
  univ.filter fun z => ∀ i, z i ≠ 0 ↔ i ∈ H

/-- The rearrangements of `z` on `H`. -/
def cls (H : Finset (Fin n)) (z : Fin n → ZMod p) : Finset (Fin n → ZMod p) :=
  (suppSet p H).filter fun z' => H.val.map z' = H.val.map z

/-- The modified word: `v₁` read at the rows `rA`, `v₂` at the rows `rB`, `u` elsewhere. -/
def wFun (H : Finset (Fin n)) (rA rB : Fin n → Fin n) (u v₁ v₂ : Fin n → ZMod p) :
    Fin n → ZMod p :=
  fun i => if i ∈ H.image rA then v₁ i else if i ∈ H.image rB then v₂ i else u i

theorem hSet_subset : hSet A S ⊆ S := filter_subset _ _

theorem zero_of_suppSet {H : Finset (Fin n)} {z : Fin n → ZMod p} (hz : z ∈ suppSet p H)
    {k : Fin n} (hk : k ∉ H) : z k = 0 := by
  simp only [suppSet, mem_filter, mem_univ, true_and] at hz
  by_contra h
  exact hk ((hz k).mp h)

theorem ne_zero_of_suppSet {H : Finset (Fin n)} {z : Fin n → ZMod p} (hz : z ∈ suppSet p H)
    {k : Fin n} (hk : k ∈ H) : z k ≠ 0 := by
  simp only [suppSet, mem_filter, mem_univ, true_and] at hz
  exact (hz k).mpr hk

theorem vanish_off_S {z : Fin n → ZMod p} (hz : z ∈ suppSet p (hSet A S)) :
    ∀ k, k ∉ S → z k = 0 := fun _ hk =>
  zero_of_suppSet hz (fun h => hk (hSet_subset h))

theorem injOn_rows (hA : IsDeg3 A) {r : Fin n → Fin n}
    (hr : ∀ j ∈ hSet A S, SingAt A S (r j) j) : Set.InjOn r (hSet A S) := by
  intro j hj j' hj' h
  exact sing_unique hA (hr j hj) (by rw [h]; exact hr j' hj')

theorem image_rows_subset {r : Fin n → Fin n} (hr : ∀ j ∈ hSet A S, SingAt A S (r j) j) :
    (hSet A S).image r ⊆ rSet A S := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  simp only [rSet, mem_filter, mem_univ, true_and]
  exact ⟨j, hj, hr j hj⟩

theorem disj_rows (hA : IsDeg3 A) {rA rB : Fin n → Fin n}
    (hrA : ∀ j ∈ hSet A S, SingAt A S (rA j) j) (hrB : ∀ j ∈ hSet A S, SingAt A S (rB j) j)
    (hne : ∀ j ∈ hSet A S, rA j ≠ rB j) :
    Disjoint ((hSet A S).image rA) ((hSet A S).image rB) := by
  rw [disjoint_left]
  intro i hi hi'
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  obtain ⟨j', hj', h⟩ := mem_image.mp hi'
  have hs : SingAt A S (rA j) j' := by rw [← h]; exact hrB j' hj'
  have := sing_unique hA (hrA j hj) hs
  subst this
  exact hne j hj h.symm

theorem u_rows (hA : IsDeg3 A) {a : ZMod p} {z : Fin n → ZMod p}
    (hz : z ∈ suppSet p (hSet A S)) {r : Fin n → Fin n}
    (hr : ∀ j ∈ hSet A S, SingAt A S (r j) j) {j : Fin n} (hj : j ∈ hSet A S) :
    (a • (Mp A p *ᵥ z)) (r j) = a * z j := by
  rw [Pi.smul_apply, mulVec_sing hA (vanish_off_S hz) (hr j hj), smul_eq_mul]

theorem u_ne_zero (hA : IsDeg3 A) {a : ZMod p} (ha : a ≠ 0) {z : Fin n → ZMod p}
    (hz : z ∈ suppSet p (hSet A S)) {i : Fin n} (hi : i ∈ rSet A S) :
    (a • (Mp A p *ᵥ z)) i ≠ 0 := by
  simp only [rSet, mem_filter, mem_univ, true_and] at hi
  obtain ⟨j, hj, hs⟩ := hi
  rw [Pi.smul_apply, mulVec_sing hA (vanish_off_S hz) hs, smul_eq_mul]
  exact mul_ne_zero ha (ne_zero_of_suppSet hz hj)

theorem u_zero (hA : IsDeg3 A) {a : ZMod p} {z : Fin n → ZMod p}
    (hz : z ∈ suppSet p (hSet A S)) {i : Fin n} (hi : i ∈ iSet A S) (hiR : i ∉ rSet A S) :
    (a • (Mp A p *ᵥ z)) i = 0 := by
  simp only [iSet, mem_filter, mem_univ, true_and] at hi
  rcases hi with h | h
  · rw [Pi.smul_apply, mulVec_untouched hA (vanish_off_S hz) h, smul_zero]
  · exact absurd (by simpa [rSet] using h) hiR

theorem cnt_I_of_R {β : Type*} [DecidableEq β] {I R : Finset (Fin n)} (hRI : R ⊆ I)
    {u w : Fin n → β} (hR : ∀ c, cntF R w c = cntF R u c) (hoff : ∀ i, i ∉ R → w i = u i)
    (c : β) : cntF I w c = cntF I u c := by
  rw [← union_sdiff_of_subset hRI, cntF_union disjoint_sdiff, cntF_union disjoint_sdiff, hR c,
    cntF_congr (fun i hi => hoff i (mem_sdiff.mp hi).2)]

section W

variable (hA : IsDeg3 A) {a : ZMod p} (ha : a ≠ 0) {rA rB : Fin n → Fin n}
  (hrA : ∀ j ∈ hSet A S, SingAt A S (rA j) j) (hrB : ∀ j ∈ hSet A S, SingAt A S (rB j) j)
  (hne : ∀ j ∈ hSet A S, rA j ≠ rB j)
include hA hrA hrB hne

omit [Fact (Nat.Prime p)] hA hne in
theorem wFun_off (u v₁ v₂ : Fin n → ZMod p) {i : Fin n} (hi : i ∉ rSet A S) :
    wFun (hSet A S) rA rB u v₁ v₂ i = u i := by
  have h1 : i ∉ (hSet A S).image rA := fun h => hi (image_rows_subset hrA h)
  have h2 : i ∉ (hSet A S).image rB := fun h => hi (image_rows_subset hrB h)
  simp [wFun, h1, h2]

include ha in
theorem wFun_cnt {z z' z'' : Fin n → ZMod p} (hz : z ∈ suppSet p (hSet A S))
    (hz' : z' ∈ cls (hSet A S) z) (hz'' : z'' ∈ cls (hSet A S) z) (c : ZMod p) :
    cntF (rSet A S) (wFun (hSet A S) rA rB (a • (Mp A p *ᵥ z)) (a • (Mp A p *ᵥ z'))
      (a • (Mp A p *ᵥ z''))) c = cntF (rSet A S) (a • (Mp A p *ᵥ z)) c := by
  classical
  obtain ⟨hz'S, hz'k⟩ := mem_filter.mp hz'
  obtain ⟨hz''S, hz''k⟩ := mem_filter.mp hz''
  set H := hSet A S
  set R := rSet A S
  set RA := H.image rA
  set RB := H.image rB
  set w := wFun H rA rB (a • (Mp A p *ᵥ z)) (a • (Mp A p *ᵥ z')) (a • (Mp A p *ᵥ z''))
  set u := a • (Mp A p *ᵥ z)
  have hRA : RA ⊆ R := image_rows_subset hrA
  have hRB : RB ⊆ R := image_rows_subset hrB
  have hd : Disjoint RA RB := disj_rows hA hrA hrB hne
  have hR : R = RA ∪ (RB ∪ (R \ (RA ∪ RB))) := by
    rw [← union_assoc, union_sdiff_of_subset (union_subset hRA hRB)]
  have hd1 : Disjoint RA (RB ∪ (R \ (RA ∪ RB))) :=
    disjoint_union_right.mpr ⟨hd, disjoint_sdiff.mono_left subset_union_left⟩
  have hd2 : Disjoint RB (R \ (RA ∪ RB)) := disjoint_sdiff.mono_left subset_union_right
  have eA : cntF RA w c = cntF RA u c := by
    rw [cntF_image (injOn_rows hA hrA), cntF_image (injOn_rows hA hrA)]
    have h1 : cntF H (w ∘ rA) c = cntF H (fun j => a * z' j) c := by
      refine cntF_congr (fun j hj => ?_) c
      have hm : rA j ∈ H.image rA := mem_image_of_mem rA hj
      simp only [Function.comp_apply, w, wFun, hm, ↓reduceIte]
      exact u_rows hA hz'S hrA hj
    have h2 : cntF H (u ∘ rA) c = cntF H (fun j => a * z j) c :=
      cntF_congr (fun j hj => u_rows hA hz hrA hj) c
    rw [h1, h2, cntF_smul ha, cntF_smul ha, cntF_of_map_eq hz'k]
  have eB : cntF RB w c = cntF RB u c := by
    rw [cntF_image (injOn_rows hA hrB), cntF_image (injOn_rows hA hrB)]
    have h1 : cntF H (w ∘ rB) c = cntF H (fun j => a * z'' j) c := by
      refine cntF_congr (fun j hj => ?_) c
      have hm : rB j ∈ H.image rB := mem_image_of_mem rB hj
      have hm' : rB j ∉ H.image rA := fun h => disjoint_left.mp hd h hm
      simp only [Function.comp_apply, w, wFun, hm, hm', ↓reduceIte]
      exact u_rows hA hz''S hrB hj
    have h2 : cntF H (u ∘ rB) c = cntF H (fun j => a * z j) c :=
      cntF_congr (fun j hj => u_rows hA hz hrB hj) c
    rw [h1, h2, cntF_smul ha, cntF_smul ha, cntF_of_map_eq hz''k]
  have eR : cntF (R \ (RA ∪ RB)) w c = cntF (R \ (RA ∪ RB)) u c := by
    refine cntF_congr (fun i hi => ?_) c
    have h := (mem_sdiff.mp hi).2
    have h1 : i ∉ H.image rA := fun h' => h (mem_union_left _ h')
    have h2 : i ∉ H.image rB := fun h' => h (mem_union_right _ h')
    simp only [w, wFun, h1, h2, ↓reduceIte]
    rfl
  rw [hR, cntF_union hd1, cntF_union hd1, cntF_union hd2, cntF_union hd2, eA, eB, eR]

include ha in
theorem wFun_inj {z z₁ z₁' z₂ z₂' : Fin n → ZMod p}
    (h₁ : z₁ ∈ cls (hSet A S) z) (h₁' : z₁' ∈ cls (hSet A S) z)
    (h₂ : z₂ ∈ cls (hSet A S) z) (h₂' : z₂' ∈ cls (hSet A S) z)
    (h : wFun (hSet A S) rA rB (a • (Mp A p *ᵥ z)) (a • (Mp A p *ᵥ z₁)) (a • (Mp A p *ᵥ z₁')) =
      wFun (hSet A S) rA rB (a • (Mp A p *ᵥ z)) (a • (Mp A p *ᵥ z₂)) (a • (Mp A p *ᵥ z₂'))) :
    z₁ = z₂ ∧ z₁' = z₂' := by
  classical
  have s₁ := (mem_filter.mp h₁).1
  have s₁' := (mem_filter.mp h₁').1
  have s₂ := (mem_filter.mp h₂).1
  have s₂' := (mem_filter.mp h₂').1
  have hd := disj_rows hA hrA hrB hne
  constructor
  · funext j
    by_cases hj : j ∈ hSet A S
    · have := congrFun h (rA j)
      have hm : rA j ∈ (hSet A S).image rA := mem_image_of_mem rA hj
      simp only [wFun, hm, ↓reduceIte] at this
      rw [u_rows hA s₁ hrA hj, u_rows hA s₂ hrA hj] at this
      exact mul_left_cancel₀ ha this
    · rw [zero_of_suppSet s₁ hj, zero_of_suppSet s₂ hj]
  · funext j
    by_cases hj : j ∈ hSet A S
    · have := congrFun h (rB j)
      have hm : rB j ∈ (hSet A S).image rB := mem_image_of_mem rB hj
      have hm' : rB j ∉ (hSet A S).image rA := fun h' => disjoint_left.mp hd h' hm
      simp only [wFun, hm, hm', ↓reduceIte] at this
      rw [u_rows hA s₁' hrB hj, u_rows hA s₂' hrB hj] at this
      exact mul_left_cancel₀ ha this
    · rw [zero_of_suppSet s₁' hj, zero_of_suppSet s₂' hj]

end W

/-- The `Sym(I)`-orbit of `u`, as words agreeing with `u` off `I` with the same value counts. -/
def orbSet (I : Finset (Fin n)) (u : Fin n → ZMod p) : Finset (Fin n → ZMod p) :=
  univ.filter fun v => (∀ i ∈ univ \ I, v i = u i) ∧ ∀ c, cntF I v c = cntF I u c

/-- **Orbit size.** `|Ω| ≥ C(|I|, m_H) M(z_H)²`. -/
theorem card_orbit_ge (hA : IsDeg3 A) {a : ZMod p} (ha : a ≠ 0) {z : Fin n → ZMod p}
    (hz : z ∈ suppSet p (hSet A S)) :
    (iSet A S).card.choose (rSet A S).card * (cls (hSet A S) z).card ^ 2 ≤
      (orbSet (iSet A S) (a • (Mp A p *ᵥ z))).card := by
  classical
  have hrows : ∀ j ∈ hSet A S, ∃ r r', r ≠ r' ∧ SingAt A S r j ∧ SingAt A S r' j := by
    intro j hj
    have h2 : 1 < hCnt A S j := (mem_filter.mp hj).2
    obtain ⟨r, hr, r', hr', hne⟩ := one_lt_card.mp h2
    exact ⟨r, r', hne, (mem_filter.mp hr).2, (mem_filter.mp hr').2⟩
  choose! rA rB hne hrA hrB using hrows
  have hRI : rSet A S ⊆ iSet A S := rSet_subset_iSet
  have hπ : ∀ U ∈ powersetCard (rSet A S).card (iSet A S), ∃ π : Equiv.Perm (Fin n),
      (∀ i, i ∉ iSet A S → π i = i) ∧ ∀ i, (π i ∈ rSet A S ↔ i ∈ U) := fun U hU =>
    exists_perm_onto hRI (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hU).2
  choose! π hπ1 hπ2 using hπ
  set u := a • (Mp A p *ᵥ z) with hu
  set C := cls (hSet A S) z
  set P := powersetCard (rSet A S).card (iSet A S)
  let W : (Fin n → ZMod p) → (Fin n → ZMod p) → Fin n → ZMod p := fun z' z'' =>
    wFun (hSet A S) rA rB u (a • (Mp A p *ᵥ z')) (a • (Mp A p *ᵥ z''))
  have hWoff : ∀ z' z'' i, i ∉ rSet A S → W z' z'' i = u i := fun z' z'' i hi =>
    wFun_off hrA hrB _ _ _ hi
  have hWI : ∀ z' ∈ C, ∀ z'' ∈ C, ∀ c,
      cntF (iSet A S) (W z' z'') c = cntF (iSet A S) u c := fun z' hz' z'' hz'' c =>
    cnt_I_of_R hRI (wFun_cnt hA ha hrA hrB hne hz hz' hz'') (hWoff z' z'') c
  have hWne : ∀ z' ∈ C, ∀ z'' ∈ C, ∀ i ∈ rSet A S, W z' z'' i ≠ 0 := by
    intro z' hz' z'' hz'' i hi h0
    have h : cntF (rSet A S) (W z' z'') 0 = cntF (rSet A S) u 0 :=
      wFun_cnt hA ha hrA hrB hne hz hz' hz'' 0
    have h1 : cntF (rSet A S) u 0 = 0 := by
      unfold cntF
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx
      exact u_ne_zero hA ha hz hx
    have h2 : 0 < cntF (rSet A S) (W z' z'') 0 := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h0⟩⟩
    omega
  have hsupp : ∀ U ∈ P, ∀ z' ∈ C, ∀ z'' ∈ C, ∀ i ∈ iSet A S,
      (W z' z'' (π U i) ≠ 0 ↔ i ∈ U) := by
    intro U hU z' hz' z'' hz'' i hi
    rw [← hπ2 U hU i]
    constructor
    · intro h
      by_contra hR
      apply h
      rw [hWoff z' z'' _ hR]
      exact u_zero hA hz ((perm_mem_iff (hπ1 U hU) i).mpr hi) hR
    · intro h
      exact hWne z' hz' z'' hz'' _ h
  have hmaps : Set.MapsTo (fun t : Finset (Fin n) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
      W t.2.1 t.2.2 ∘ π t.1) ↑(P ×ˢ (C ×ˢ C)) ↑(orbSet (iSet A S) u) := by
    rintro ⟨U, z', z''⟩ ht
    simp only [mem_coe, mem_product] at ht
    obtain ⟨hU, hz', hz''⟩ := ht
    simp only [mem_coe, orbSet, mem_filter, mem_univ, true_and]
    refine ⟨fun i hi => ?_, fun c => ?_⟩
    · have hiI : i ∉ iSet A S := (mem_sdiff.mp hi).2
      simp only [Function.comp_apply, hπ1 U hU i hiI]
      exact hWoff z' z'' i (fun h => hiI (hRI h))
    · have : cntF (iSet A S) (W z' z'' ∘ π U) c = cntF (iSet A S) (W z' z'') c :=
        card_filter_comp_perm (hπ1 U hU) _ c
      rw [this]
      exact hWI z' hz' z'' hz'' c
  have hinj : Set.InjOn (fun t : Finset (Fin n) × (Fin n → ZMod p) × (Fin n → ZMod p) =>
      W t.2.1 t.2.2 ∘ π t.1) ↑(P ×ˢ (C ×ˢ C)) := by
    rintro ⟨U1, a1, b1⟩ h1 ⟨U2, a2, b2⟩ h2 h
    simp only [mem_coe, mem_product] at h1 h2
    obtain ⟨hU1, ha1, hb1⟩ := h1
    obtain ⟨hU2, ha2, hb2⟩ := h2
    simp only at h
    have hU : U1 = U2 := by
      ext i
      by_cases hi : i ∈ iSet A S
      · rw [← hsupp U1 hU1 a1 ha1 b1 hb1 i hi, ← hsupp U2 hU2 a2 ha2 b2 hb2 i hi]
        have := congrFun h i
        simp only [Function.comp_apply] at this
        rw [this]
      · have n1 : i ∉ U1 := fun h' => hi ((mem_powersetCard.mp hU1).1 h')
        have n2 : i ∉ U2 := fun h' => hi ((mem_powersetCard.mp hU2).1 h')
        simp [n1, n2]
    subst hU
    have hW : W a1 b1 = W a2 b2 := by
      funext k
      have := congrFun h ((π U1).symm k)
      simpa using this
    obtain ⟨e1, e2⟩ := wFun_inj hA ha hrA hrB hne ha1 hb1 ha2 hb2 hW
    rw [e1, e2]
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_product, card_powersetCard] at hcard
  calc (iSet A S).card.choose (rSet A S).card * C.card ^ 2 =
      (iSet A S).card.choose (rSet A S).card * (C.card * C.card) := by ring
    _ ≤ _ := hcard

end OrbitCount

/-! ### The bound for one `T` and one `z_H` -/

section Fibre

variable {p : ℕ} [Fact p.Prime] {A : Matrix (Fin n) (Fin n) ℤ} {S : Finset (Fin n)}

theorem fiber_bound (hA : IsDeg3 A) (f : (Fin n → ZMod p) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hperm : ∀ π : Equiv.Perm (Fin n), ∀ x, f (x ∘ π) = f x)
    {a : ZMod p} (ha : a ≠ 0) {T : Finset (Fin n)} (hT : ∀ j ∈ T, j ∈ S ∧ j ∉ hSet A S)
    {z : Fin n → ZMod p} (hz : z ∈ suppSet p (hSet A S)) :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
        fhat p f (a • (Mp A p *ᵥ (z + y)))‖ *
      ((cls (hSet A S) z).card * Real.sqrt ((iSet A S).card.choose (rSet A S).card)) ≤
      kerOn A (zSet A S) p := by
  classical
  set K := univ.filter fun x : Fin n → ZMod p => ∀ j ∈ T, (Mp A p *ᵥ x) j = 0 with hKdef
  set φ : (Fin n → ZMod p) → ℝ :=
    fun x => f x * (if ∀ j ∈ T, (Mp A p *ᵥ x) j = 0 then 1 else 0) with hφdef
  set u := a • (Mp A p *ᵥ z) with hu
  set C := (iSet A S).card.choose (rSet A S).card
  have hQ : ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
      fhat p f (a • (Mp A p *ᵥ (z + y))) = ((p : ℂ) ^ n)⁻¹ * (p : ℂ) ^ T.card * Qf φ u :=
    sum_Y_fhat (Mp_transpose hA) f ha T z
  have hK : ∀ x x', (∀ i, i ∉ iSet A S → x i = x' i) → (x ∈ K ↔ x' ∈ K) := by
    intro x x' hx
    simp only [K, mem_filter, mem_univ, true_and]
    constructor <;> intro h j hj
    · rw [← mulVec_agree hA hx (hT j hj).1 (hT j hj).2]; exact h j hj
    · rw [mulVec_agree hA hx (hT j hj).1 (hT j hj).2]; exact h j hj
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (hf0 x) (by split_ifs <;> norm_num)
  have hφK : ∀ x, φ x ≤ if x ∈ K then 1 else 0 := by
    intro x
    simp only [φ, K, mem_filter, mem_univ, true_and]
    split_ifs <;> simp [hf1 x]
  have hinv : ∀ π : Equiv.Perm (Fin n), (∀ i, i ∉ iSet A S → π i = i) →
      ∀ x, φ (x ∘ π) = φ x := by
    intro π hπ x
    have h1 : ∀ j ∈ T, (Mp A p *ᵥ (x ∘ π)) j = (Mp A p *ᵥ x) j := fun j hj =>
      mulVec_agree hA (fun i hi => by simp [hπ i hi]) (hT j hj).1 (hT j hj).2
    have hiff : (∀ j ∈ T, (Mp A p *ᵥ (x ∘ π)) j = 0) ↔ ∀ j ∈ T, (Mp A p *ᵥ x) j = 0 :=
      forall₂_congr fun j hj => by rw [h1 j hj]
    simp only [φ, hperm π x, hiff]
  have hconst : ∀ v ∈ orbSet (iSet A S) u, Qf φ v = Qf φ u := by
    intro v hv
    simp only [orbSet, mem_filter, mem_univ, true_and] at hv
    obtain ⟨π, hπ1, hπ2⟩ := exists_perm_of_counts (iSet A S) u v
      (fun i hi => (hv.1 i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)).symm) (fun b => (hv.2 b).symm)
    have : v = u ∘ π := funext fun i => (hπ2 i).symm
    rw [this, Qf_comp_perm φ π (hinv π hπ1)]
  have hsub : orbSet (iSet A S) u ⊆
      univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ univ \ iSet A S, v i = u i) := by
    intro v hv
    simp only [orbSet, mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1⟩
  have hpars := sum_fiber_normSq_le (iSet A S) K hK φ hφ0 hφK u
  have h1 : ((orbSet (iSet A S) u).card : ℝ) * ‖Qf φ u‖ ^ 2 ≤ (K.card : ℝ) ^ 2 := by
    calc ((orbSet (iSet A S) u).card : ℝ) * ‖Qf φ u‖ ^ 2 =
        ∑ v ∈ orbSet (iSet A S) u, ‖Qf φ v‖ ^ 2 := by
          rw [sum_congr rfl fun v hv => by rw [hconst v hv], sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ univ.filter (fun v : Fin n → ZMod p => ∀ i ∈ univ \ iSet A S, v i = u i),
          ‖Qf φ v‖ ^ 2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := hpars
  have h2 : (C : ℝ) * (cls (hSet A S) z).card ^ 2 ≤ (orbSet (iSet A S) u).card := by
    exact_mod_cast card_orbit_ge hA ha hz
  have h3 : ‖Qf φ u‖ * ((cls (hSet A S) z).card * Real.sqrt C) ≤ K.card := by
    have hC0 : 0 ≤ (C : ℝ) := by positivity
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
      Real.sq_sqrt hC0]
    calc ‖Qf φ u‖ ^ 2 * ((cls (hSet A S) z).card ^ 2 * C) =
        ((C : ℝ) * (cls (hSet A S) z).card ^ 2) * ‖Qf φ u‖ ^ 2 := by ring
      _ ≤ (orbSet (iSet A S) u).card * ‖Qf φ u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ ≤ _ := h1
  have h4 : (p : ℝ) ^ T.card * K.card = (p : ℝ) ^ n * (univ.filter fun y : Fin n → ZMod p =>
      (∀ i, i ∉ T → y i = 0) ∧ Mp A p *ᵥ y = 0).card := by
    exact_mod_cast card_K_eq (Mp_transpose hA) T
  have h5 : ((univ.filter fun y : Fin n → ZMod p =>
      (∀ i, i ∉ T → y i = 0) ∧ Mp A p *ᵥ y = 0).card : ℝ) ≤ kerOn A (zSet A S) p := by
    exact_mod_cast card_kerT_le hA hT
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hQ, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_natCast]
  calc ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ T.card * ‖Qf φ u‖ *
        ((cls (hSet A S) z).card * Real.sqrt C) =
      ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ T.card *
        (‖Qf φ u‖ * ((cls (hSet A S) z).card * Real.sqrt C)) := by ring
    _ ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ T.card * K.card :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (univ.filter fun y : Fin n → ZMod p =>
          (∀ i, i ∉ T → y i = 0) ∧ Mp A p *ᵥ y = 0).card := by
        rw [mul_assoc, h4]
        field_simp
    _ ≤ _ := h5

end Fibre

/-! ### Numerical inputs -/

theorem inv_sqrt_choose_le {s N m : ℕ} (hs0 : 0 < s) (hs : 6 * s ≤ n) (hm : m ≤ 3 * s)
    (hN : n + m ≤ N + 3 * s) :
    1 / Real.sqrt (N.choose m) ≤ ((6 * s : ℝ) / n) ^ ((m : ℝ) / 2) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hn : (0 : ℝ) < n := by
    have : (6 : ℝ) * s ≤ n := by exact_mod_cast hs
    linarith
  have hb : ((n : ℝ) / (6 * s)) ^ m ≤ N.choose m := by
    have h1 := Nat.pow_le_choose (α := ℝ) m N
    have hNm : m ≤ N + 1 := by omega
    have h2 : (n : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hNm]
      push_cast
      have : (n : ℝ) + m ≤ N + 3 * s := by exact_mod_cast hN
      have : (6 : ℝ) * s ≤ n := by exact_mod_cast hs
      linarith
    have h3 : (m.factorial : ℝ) ≤ (3 * s : ℝ) ^ m := by
      have := (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm m)
      exact_mod_cast this
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    calc ((n : ℝ) / (6 * s)) ^ m = ((n : ℝ) / 2) ^ m / (3 * s : ℝ) ^ m := by
          rw [← div_pow]; congr 1; field_simp; ring
      _ ≤ ((N + 1 - m : ℕ) : ℝ) ^ m / (3 * s : ℝ) ^ m := by
          gcongr
      _ ≤ ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial :=
          div_le_div_of_nonneg_left (by positivity) hf h3
      _ ≤ _ := h1
  have hpos : 0 < ((n : ℝ) / (6 * s)) ^ m := by positivity
  calc 1 / Real.sqrt (N.choose m) ≤ 1 / Real.sqrt (((n : ℝ) / (6 * s)) ^ m) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hb)
    _ = ((6 * s : ℝ) / n) ^ ((m : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
          ← Real.inv_rpow (by positivity), inv_div]
        congr 1
        ring

/-- The number of rearrangement classes: `#multisets ≤ 2^{p + |H| - 1}`. -/
theorem card_classes_le {p : ℕ} [Fact p.Prime] (H : Finset (Fin n)) :
    ((suppSet p H).image fun z => H.val.map z).card ≤ 2 ^ (p + H.card - 1) := by
  classical
  let g' : (Fin n → ZMod p) → Sym (ZMod p) H.card := fun z =>
    ⟨H.val.map z, by rw [Multiset.card_map]; rfl⟩
  have : (suppSet p H).image (fun z => H.val.map z) =
      ((suppSet p H).image g').image (fun s : Sym (ZMod p) H.card => (s : Multiset (ZMod p))) := by
    rw [image_image]; rfl
  rw [this]
  refine card_image_le.trans ((card_le_univ _).trans ?_)
  rw [Sym.card_sym_eq_choose, ZMod.card]
  exact Nat.choose_le_two_pow _ _

end Orbit

variable {n : ℕ}

open Finset Matrix Orbit in
/-- **Lemma 4.1 (singleton-orbit estimate), degree three, mode `0`.** -/
theorem orbit_estimate {p : ℕ} [Fact p.Prime] {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A)
    (S Sp : Finset (Fin n)) (hs : 6 * S.card ≤ n) (hps : p ≤ S.card) (hSp : Sp ⊆ S)
    (hJH : jSet A S ∪ hSet A S ⊆ Sp) (f : (Fin n → ZMod p) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hperm : ∀ π : Equiv.Perm (Fin n), ∀ x, f (x ∘ π) = f x)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖∑ z ∈ univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ Sp),
        fhat p f (a • (A.map (Int.cast : ℤ → ZMod p) *ᵥ z))‖ ≤
      16 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
        kerOn A (zSet A S) p := by
  classical
  set H := hSet A S with hHdef
  set S' := Sp \ H with hS'def
  have hHSp : H ⊆ Sp := subset_union_right.trans hJH
  have hSpeq : Sp = H ∪ S' := (union_sdiff_of_subset hHSp).symm
  have hd : Disjoint H S' := disjoint_sdiff
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hs0 : 0 < S.card := by omega
  have hC : 0 < (iSet A S).card.choose (rSet A S).card := Nat.choose_pos (card_le_card
    rSet_subset_iSet)
  have hTb : ∀ z ∈ suppSet p H, ∀ T ∈ S'.powerset,
      ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
        fhat p f (a • (Mp A p *ᵥ (z + y)))‖ ≤ (kerOn A (zSet A S) p : ℝ) / ((cls H z).card *
          Real.sqrt ((iSet A S).card.choose (rSet A S).card)) := by
    intro z hz T hT
    have hT' : ∀ j ∈ T, j ∈ S ∧ j ∉ H := fun j hj => by
      have := mem_powerset.mp hT hj
      exact ⟨hSp (mem_sdiff.mp this).1, (mem_sdiff.mp this).2⟩
    have hcls : 0 < (cls H z).card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩
    have hpos : (0 : ℝ) < (cls H z).card * Real.sqrt ((iSet A S).card.choose (rSet A S).card) :=
      mul_pos (by exact_mod_cast hcls) (Real.sqrt_pos.mpr (by exact_mod_cast hC))
    rw [le_div_iff₀ hpos]
    exact fiber_bound hA f hf0 hf1 hperm ha hT' hz
  have hsplit := sum_suppEq_split hd (fun z => fhat p f (a • (Mp A p *ᵥ z)))
  beta_reduce at hsplit
  have hie : ∀ z : Fin n → ZMod p,
      ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, y i ≠ 0 ↔ i ∈ S'),
        fhat p f (a • (Mp A p *ᵥ (z + y))) =
      ∑ T ∈ S'.powerset, (-1 : ℂ) ^ (S' \ T).card *
        ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, i ∉ T → y i = 0),
          fhat p f (a • (Mp A p *ᵥ (z + y))) := fun z =>
    sum_suppEq_ie S' (fun y => fhat p f (a • (Mp A p *ᵥ (z + y))))
  change ‖∑ z ∈ univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ Sp),
      fhat p f (a • (Mp A p *ᵥ z))‖ ≤ _
  rw [hSpeq, hsplit]
  have hsum : ∑ z ∈ suppSet p H, (1 / ((cls H z).card : ℝ)) ≤ 4 ^ S.card := by
    have := sum_inv_card_fiber (suppSet p H) (fun z => H.val.map z)
    rw [show ∑ z ∈ suppSet p H, (1 / ((cls H z).card : ℝ)) =
      ∑ x ∈ suppSet p H, (1 / (((suppSet p H).filter fun y =>
        H.val.map y = H.val.map x).card : ℝ)) from rfl, this]
    have h1 := card_classes_le (p := p) H
    have hH : H.card ≤ S.card := card_le_card hSet_subset
    have h2 : 2 ^ (p + H.card - 1) ≤ 4 ^ S.card := by
      calc 2 ^ (p + H.card - 1) ≤ 2 ^ (2 * S.card) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ S.card := by rw [pow_mul]; norm_num
    exact_mod_cast h1.trans h2
  have hS' : S'.card ≤ S.card := card_le_card ((sdiff_subset).trans hSp)
  have hnum := inv_sqrt_choose_le hs0 hs (m := (rSet A S).card) (N := (iSet A S).card)
    (by rw [card_rSet hA]; exact mHCnt_le hA) (by rw [card_rSet hA]; exact card_iSet hA)
  rw [show ((rSet A S).card : ℝ) = mHCnt A S by rw [card_rSet hA]] at hnum
  have hker0 : 0 ≤ (kerOn A (zSet A S) p : ℝ) := Nat.cast_nonneg _
  calc ‖∑ z ∈ suppSet p H, ∑ y ∈ univ.filter (fun y : Fin n → ZMod p => ∀ i, y i ≠ 0 ↔ i ∈ S'),
        fhat p f (a • (Mp A p *ᵥ (z + y)))‖
      ≤ ∑ z ∈ suppSet p H, ∑ _T ∈ S'.powerset, (kerOn A (zSet A S) p : ℝ) / ((cls H z).card *
        Real.sqrt ((iSet A S).card.choose (rSet A S).card)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
        rw [hie z]
        refine (norm_sum_le _ _).trans (sum_le_sum fun T hT => ?_)
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hTb z hz T hT
    _ = (2 : ℝ) ^ S'.card * (kerOn A (zSet A S) p : ℝ) * (1 / Real.sqrt ((iSet A S).card.choose
      (rSet A S).card)) *
          ∑ z ∈ suppSet p H, (1 / ((cls H z).card : ℝ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ S.card * (kerOn A (zSet A S) p : ℝ) * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) /
      2) * 4 ^ S.card := by
        have h2 : (2 : ℝ) ^ S'.card ≤ 2 ^ S.card := pow_le_pow_right₀ (by norm_num) hS'
        have h0 : 0 ≤ ∑ z ∈ suppSet p H, (1 / ((cls H z).card : ℝ)) :=
          sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
        have h3 : 0 ≤ 1 / Real.sqrt ((iSet A S).card.choose (rSet A S).card) :=
          div_nonneg zero_le_one (Real.sqrt_nonneg _)
        have h6 : 0 ≤ ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) :=
          Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)) _
        have a1 : (2 : ℝ) ^ S'.card * (kerOn A (zSet A S) p : ℝ) ≤
            2 ^ S.card * (kerOn A (zSet A S) p : ℝ) := mul_le_mul_of_nonneg_right h2 hker0
        have a2 := mul_le_mul a1 hnum h3 (mul_nonneg (pow_nonneg (by norm_num) _) hker0)
        exact mul_le_mul a2 hsum h0 (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hker0) h6)
    _ ≤ 16 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) * (kerOn A (zSet A S) p : ℝ)
      := by
        have h16 : (2 : ℝ) ^ S.card * 4 ^ S.card ≤ 16 ^ S.card := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h6 : 0 ≤ ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) :=
          Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)) _
        nlinarith [mul_le_mul_of_nonneg_right h16 (mul_nonneg h6 hker0)]

end SharpSingularity
