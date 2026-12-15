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
# The residual FKN quartic

The residual quartic `R` (`SoS.Cube.FKN.R`) is a sum of squares (`SoS.Cube.FKN.isSumSq_R`). With
`h_k = ∑_{|T|=k} b_T²`, Cauchy–Schwarz and counting give, in the sum-of-squares order:

* `∑_{|S|=2} H_S² ≼ 10 h₃ h₅` and `∑_{|S|=4, i ∈ S} L_{S,i}² ≼ 30 h₃ h₅`: a `5`-set is `T ∪ S` for
  `C(5,2) = C(5,3) = 10` pairs, and the triples through `i` carry `3 h₃` in total over `i`;
* `J_{S,i}² ≼ (3/2) ∑_A b_{A+i}² b_{(S∖A)+i}²` and `N_S² ≼ 5 ∑_A b_A² b_{S∖A}²`, and the pairs of
  triples on the right (meeting in one point, or disjoint) are distinct, so these sums are
  together at most `h₃²`.

As `(1/8)·10 + (5/34)·30 < 6`, `(7/4)·(3/2) < 3`, and `(105/184)·5 < 3`, what remains is
`3 h² - 6 h₃ h₅ - 3 h₃² = 3 (h - h₃)² + 6 h₃ (h - h₃ - h₅)` plus nonnegative slack.
-/

@[expose] public section

namespace SoS.Cube.FKN

open MvPolynomial Finset

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The sum-of-squares order -/

private theorem sos_trans {p q r : MvPolynomial σ ℝ} (h₁ : IsSumSq (q - p)) (h₂ : IsSumSq (r - q)) :
    IsSumSq (r - p) := by
  have := h₂.add h₁
  rwa [sub_add_sub_cancel] at this

private theorem sos_sum_sub {α : Type*} (s : Finset α) {f g : α → MvPolynomial σ ℝ}
    (h : ∀ x ∈ s, IsSumSq (g x - f x)) : IsSumSq (∑ x ∈ s, g x - ∑ x ∈ s, f x) := by
  rw [← sum_sub_distrib]
  exact IsSumSq.sum (I := s) h

private theorem sos_mul_sub {p q r : MvPolynomial σ ℝ} (hr : IsSumSq r) (h : IsSumSq (q - p)) :
    IsSumSq (r * q - r * p) := by
  rw [← mul_sub]
  exact hr.mul h

/-- A sum of sums of squares grows with the index set. -/
private theorem sos_subset {α : Type*} {s t : Finset α} (hst : s ⊆ t)
    {f : α → MvPolynomial σ ℝ} (hf : ∀ x ∈ t, IsSumSq (f x)) :
    IsSumSq (∑ x ∈ t, f x - ∑ x ∈ s, f x) := by
  classical
  rw [← sum_sdiff hst, add_sub_cancel_right]
  exact IsSumSq.sum fun x hx ↦ hf x (mem_sdiff.1 hx).1

/-- Reindexing by an injection into a larger index set. -/
private theorem sos_inj {α β : Type*} {D : Finset α} {T : Finset β}
    {φ : α → β} (hφ : ∀ x ∈ D, φ x ∈ T) (hinj : Set.InjOn φ D) {f : β → MvPolynomial σ ℝ}
    (hf : ∀ y ∈ T, IsSumSq (f y)) : IsSumSq (∑ y ∈ T, f y - ∑ x ∈ D, f (φ x)) := by
  classical
  rw [← sum_image hinj]
  exact sos_subset (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hφ x hx) hf

/-- Reindexing by two injections with disjoint images into a larger index set. -/
private theorem sos_inj₂ {α₁ α₂ β : Type*} {D₁ : Finset α₁} {D₂ : Finset α₂}
    {T : Finset β} {φ₁ : α₁ → β} {φ₂ : α₂ → β} (h₁ : ∀ x ∈ D₁, φ₁ x ∈ T)
    (h₂ : ∀ x ∈ D₂, φ₂ x ∈ T) (i₁ : Set.InjOn φ₁ D₁) (i₂ : Set.InjOn φ₂ D₂)
    (hd : ∀ x ∈ D₁, ∀ y ∈ D₂, φ₁ x ≠ φ₂ y) {f : β → MvPolynomial σ ℝ}
    (hf : ∀ y ∈ T, IsSumSq (f y)) :
    IsSumSq (∑ y ∈ T, f y - ∑ x ∈ D₁, f (φ₁ x) - ∑ x ∈ D₂, f (φ₂ x)) := by
  classical
  have hdisj : Disjoint (D₁.image φ₁) (D₂.image φ₂) := by
    rw [disjoint_left]
    rintro _ hy₁ hy₂
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy₁
    obtain ⟨y, hy, e⟩ := mem_image.1 hy₂
    exact hd x hx y hy e.symm
  rw [← sum_image i₁, ← sum_image i₂, sub_sub, ← sum_union hdisj]
  refine sos_subset (union_subset ?_ ?_) hf
  · exact fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h₁ x hx
  · exact fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h₂ x hx

/-! ### Counting -/

/-- `T ↦ T ∪ A` maps the `m`-sets disjoint from `A` bijectively onto the `(m + |A|)`-sets
containing `A`. -/
private theorem sum_union_eq {M : Type*} [AddCommMonoid M] (A : Finset ι) (m : ℕ)
    (g : Finset ι → M) :
    ∑ T with #T = m ∧ Disjoint T A, g (T ∪ A) = ∑ S with #S = m + #A ∧ A ⊆ S, g S := by
  refine sum_nbij' (· ∪ A) (· \ A) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨by rw [card_union_of_disjoint hT.2, hT.1], subset_union_right⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact ⟨by rw [card_sdiff_of_subset hS.2, hS.1]; omega, sdiff_disjoint⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact union_sdiff_cancel_right hT.2
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact sdiff_union_of_subset hS.2

private theorem card_subsets (U : Finset ι) (k : ℕ) :
    #{A : Finset ι | A ⊆ U ∧ #A = k} = (#U).choose k := by
  rw [← card_powersetCard]
  congr 1
  ext A
  simp [mem_powersetCard]

/-- Each `(m + k)`-set `U` is `T ∪ S` for `C(m + k, k)` pairs of disjoint sets with `|S| = k`,
`|T| = m`. -/
private theorem sum_pairs {M : Type*} [AddCommMonoid M] (k m : ℕ) (g : Finset ι → M) :
    ∑ S with #S = k, ∑ T with #T = m ∧ Disjoint T S, g (T ∪ S) =
      (m + k).choose k • ∑ U with #U = m + k, g U := by
  calc _ = ∑ S with #S = k, ∑ U with #U = m + k ∧ S ⊆ U, g U := by
        refine sum_congr rfl fun S hS ↦ ?_
        rw [sum_union_eq, (mem_filter.1 hS).2]
    _ = ∑ U with #U = m + k, ∑ S with S ⊆ U ∧ #S = k, g U := by
        refine sum_comm' fun S U ↦ ?_
        simp only [mem_filter, mem_univ, true_and]
        tauto
    _ = _ := by
        rw [smul_sum]
        refine sum_congr rfl fun U hU ↦ ?_
        rw [sum_const, card_subsets, (mem_filter.1 hU).2]

/-! ### The pieces of `h` -/

/-- `∑_{|T|=k} b_T²`. -/
private noncomputable def hk (z : Finset ι → MvPolynomial σ ℝ) (k : ℕ) : MvPolynomial σ ℝ :=
  ∑ T with #T = k, b z T ^ 2

omit [DecidableEq ι] in
private theorem isSumSq_hk (z : Finset ι → MvPolynomial σ ℝ) (k : ℕ) : IsSumSq (hk z k) :=
  IsSumSq.sum_sq _ _

omit [DecidableEq ι] in
/-- `h - h₃ - h₅` is a sum of squares. -/
private theorem isSumSq_rest (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (h z - hk z 3 - hk z 5) := by
  refine sos_inj₂ (D₁ := univ.filter fun T : Finset ι ↦ #T = 3)
    (D₂ := univ.filter fun T : Finset ι ↦ #T = 5) (φ₁ := fun T ↦ T) (φ₂ := fun T ↦ T)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ e ↦ e) (fun _ _ _ _ e ↦ e) ?_
    fun T _ ↦ IsSumSq.sq (b z T)
  intro T hT T' hT' e
  rw [mem_filter] at hT hT'
  subst e
  omega

/-! ### `∑ H_S² ≼ 10 h₃ h₅` -/

private theorem bound_H (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (10 * (hk z 3 * hk z 5) - ∑ S with #S = 2, H z S ^ 2) := by
  have h₁ : ∀ S ∈ univ.filter fun S : Finset ι ↦ #S = 2, IsSumSq
      (hk z 3 * ∑ T with #T = 3 ∧ Disjoint T S, b z (T ∪ S) ^ 2 - H z S ^ 2) := by
    intro S _
    refine sos_trans (isSumSq_lagrange _ (b z) fun T ↦ b z (T ∪ S)) ?_
    rw [← sub_mul]
    refine (sos_subset ?_ fun T _ ↦ IsSumSq.sq (b z T)).mul (IsSumSq.sum_sq _ _)
    intro T
    simp only [mem_filter, mem_univ, true_and]
    exact And.left
  have h₂ := sos_sum_sub _ h₁
  rw [← mul_sum, sum_pairs 2 3 fun U ↦ b z U ^ 2] at h₂
  convert h₂ using 2
  rw [nsmul_eq_mul]
  norm_num [hk, Nat.choose]
  ring

/-! ### `∑ L_{S,i}² ≼ 30 h₃ h₅` -/

/-- `I_i = ∑_{|T|=3, i ∈ T} b_T²`. -/
private noncomputable def I3 (z : Finset ι → MvPolynomial σ ℝ) (i : ι) : MvPolynomial σ ℝ :=
  ∑ X with #X = 3 ∧ i ∈ X, b z X ^ 2

private theorem sum_I3 (z : Finset ι → MvPolynomial σ ℝ) : ∑ i, I3 z i = 3 * hk z 3 := by
  unfold I3 hk
  rw [sum_comm' (t' := univ.filter fun X : Finset ι ↦ #X = 3) (s' := fun X ↦ X)]
  · rw [mul_sum]
    refine sum_congr rfl fun X hX ↦ ?_
    rw [sum_const, (mem_filter.1 hX).2, nsmul_eq_mul]
    norm_num
  · intro i X
    simp only [mem_filter, mem_univ, true_and]
    tauto

/-- `L_{S,i}² ≼ I_i ∑_{|T|=2, T ∩ S = ∅} b_{T ∪ (S ∖ {i})}²`. -/
private theorem bound_L_one (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) {i : ι}
    (hi : i ∈ S) :
    IsSumSq (I3 z i * ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2 - L z S i ^ 2) := by
  unfold L
  refine sos_trans (isSumSq_lagrange _ (fun T ↦ b z (insert i T)) fun T ↦ b z (T ∪ S.erase i)) ?_
  rw [← sub_mul]
  refine (sos_inj (φ := insert i) (f := fun X ↦ b z X ^ 2) ?_ ?_ fun X _ ↦ IsSumSq.sq (b z X)).mul
    (IsSumSq.sum_sq _ _)
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    have : i ∉ T := fun h ↦ disjoint_left.1 hT.2 h hi
    exact ⟨by rw [card_insert_of_notMem this, hT.1], mem_insert_self i T⟩
  · intro T₁ h₁ T₂ h₂ e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    have n₁ : i ∉ T₁ := fun h ↦ disjoint_left.1 h₁.2 h hi
    have n₂ : i ∉ T₂ := fun h ↦ disjoint_left.1 h₂.2 h hi
    rw [← erase_insert n₁, ← erase_insert n₂]
    exact congrArg (·.erase i) e

/-- `G_{S'} = ∑_{|T|=2, T ∩ S' = ∅} b_{T ∪ S'}²`. -/
private noncomputable def G2 (z : Finset ι → MvPolynomial σ ℝ) (S' : Finset ι) :
    MvPolynomial σ ℝ :=
  ∑ T with #T = 2 ∧ Disjoint T S', b z (T ∪ S') ^ 2

/-- `∑_{|S|=4, i ∈ S} ∑_{|T|=2, T ∩ S = ∅} b_{T ∪ (S ∖ {i})}² ≼ 10 h₅`. -/
private theorem bound_L_count (z : Finset ι → MvPolynomial σ ℝ) (i : ι) :
    IsSumSq (10 * hk z 5 - ∑ S with #S = 4 ∧ i ∈ S,
      ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2) := by
  -- Drop the condition `i ∉ T`.
  have h₁ : IsSumSq (∑ S with #S = 4 ∧ i ∈ S, G2 z (S.erase i) - ∑ S with #S = 4 ∧ i ∈ S,
      ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2) := by
    refine sos_sum_sub _ fun S _ ↦ sos_subset ?_ fun _ _ ↦ IsSumSq.sq _
    intro T
    simp only [mem_filter, mem_univ, true_and]
    exact fun hT ↦ ⟨hT.1, hT.2.mono_right (erase_subset i S)⟩
  -- `S ↦ S ∖ {i}` is injective on the sets containing `i`.
  have h₂ : IsSumSq (∑ S' with #S' = 3, G2 z S' - ∑ S with #S = 4 ∧ i ∈ S, G2 z (S.erase i)) := by
    refine sos_inj (D := univ.filter fun S : Finset ι ↦ #S = 4 ∧ i ∈ S)
      (T := univ.filter fun S' : Finset ι ↦ #S' = 3) (φ := fun S ↦ S.erase i) (f := G2 z) ?_ ?_
      fun S' _ ↦ IsSumSq.sum_sq _ _
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      rw [card_erase_of_mem hS.2, hS.1]
    · intro S₁ h₁ S₂ h₂ e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
      rw [← insert_erase h₁.2, ← insert_erase h₂.2]
      exact congrArg (insert i) e
  have h₃ : ∑ S' with #S' = 3, G2 z S' = 10 * hk z 5 := by
    unfold G2
    rw [sum_pairs 3 2 fun U ↦ b z U ^ 2, nsmul_eq_mul]
    norm_num [hk, Nat.choose]
  rw [← h₃]
  exact sos_trans h₁ h₂

private theorem bound_L (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (30 * (hk z 3 * hk z 5) - ∑ S with #S = 4, ∑ i ∈ S, L z S i ^ 2) := by
  have h₁ := sos_sum_sub _ fun S (_ : S ∈ univ.filter fun S : Finset ι ↦ #S = 4) ↦
    sos_sum_sub S fun i hi ↦ bound_L_one z S hi
  have e : ∑ S with #S = 4, ∑ i ∈ S, I3 z i *
      ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2 =
      ∑ i, I3 z i * ∑ S with #S = 4 ∧ i ∈ S,
        ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2 := by
    simp only [mul_sum]
    refine sum_comm' fun S i ↦ ?_
    simp only [mem_filter, mem_univ, true_and]
    tauto
  rw [e] at h₁
  have h₂ : IsSumSq (∑ i, I3 z i * (10 * hk z 5) - ∑ i, I3 z i * ∑ S with #S = 4 ∧ i ∈ S,
      ∑ T with #T = 2 ∧ Disjoint T S, b z (T ∪ S.erase i) ^ 2) :=
    sos_sum_sub _ fun i _ ↦ sos_mul_sub (IsSumSq.sum_sq _ _) (bound_L_count z i)
  have h₃ := sos_trans h₁ h₂
  rwa [← sum_mul, sum_I3, show 3 * hk z 3 * (10 * hk z 5) = 30 * (hk z 3 * hk z 5) by ring]
    at h₃

/-! ### `(7/4) ∑ J_{S,i}² + (105/184) ∑ N_S² ≼ 3 h₃²` -/

/-- The products `b_X² b_Y²` over the ordered splittings in the `J_{S,i}`. -/
private noncomputable def BJ (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ S with #S = 4, ∑ i ∈ Sᶜ, ∑ A with A ⊆ S ∧ #A = 2,
    b z (insert i A) ^ 2 * b z (insert i (S \ A)) ^ 2

/-- The products `b_X² b_Y²` over the ordered splittings in the `N_S`. -/
private noncomputable def BN (z : Finset ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ S with #S = 6, ∑ A with A ⊆ S ∧ #A = 3, b z A ^ 2 * b z (S \ A) ^ 2

private theorem C_half_sq : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) ^ 2 = C (1 / 4) := by
  rw [← C_pow]
  norm_num

/-- `J_{S,i}² ≼ (3/2) ∑_{A ⊆ S, |A|=2} b_{A+i}² b_{(S∖A)+i}²`: six terms. -/
private theorem bound_J_one (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) (i : ι)
    (hS : #S = 4) :
    IsSumSq (C (3 / 2) * ∑ A with A ⊆ S ∧ #A = 2,
      b z (insert i A) ^ 2 * b z (insert i (S \ A)) ^ 2 - J z S i ^ 2) := by
  have h := isSumSq_card_mul_sum_sq_sub (univ.filter fun A ↦ A ⊆ S ∧ #A = 2)
    fun A ↦ b z (insert i A) * b z (insert i (S \ A))
  rw [card_subsets, hS, show ((Nat.choose 4 2 : ℕ) : ℝ) = 6 by norm_num [Nat.choose]] at h
  have e : (C (3 / 2 : ℝ) : MvPolynomial σ ℝ) = C (1 / 4) * C 6 := by
    rw [← C_mul]
    norm_num
  convert isSumSq_C_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num) h using 1
  unfold J
  simp only [mul_pow, C_half_sq, e]
  ring

private theorem bound_J (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (C (3 / 2) * BJ z - ∑ S with #S = 4, ∑ i ∈ Sᶜ, J z S i ^ 2) := by
  convert sos_sum_sub (univ.filter fun S : Finset ι ↦ #S = 4) fun S hS ↦
    sos_sum_sub Sᶜ fun i _ ↦ bound_J_one z S i (mem_filter.1 hS).2 using 2
  unfold BJ
  rw [mul_sum]
  exact sum_congr rfl fun S _ ↦ mul_sum _ _ _

/-- `N_S² ≼ 5 ∑_{A ⊆ S, |A|=3} b_A² b_{S∖A}²`: twenty terms. -/
private theorem bound_N_one (z : Finset ι → MvPolynomial σ ℝ) (S : Finset ι) (hS : #S = 6) :
    IsSumSq (C 5 * ∑ A with A ⊆ S ∧ #A = 3, b z A ^ 2 * b z (S \ A) ^ 2 - N z S ^ 2) := by
  have h := isSumSq_card_mul_sum_sq_sub (univ.filter fun A ↦ A ⊆ S ∧ #A = 3)
    fun A ↦ b z A * b z (S \ A)
  rw [card_subsets, hS, show ((Nat.choose 6 3 : ℕ) : ℝ) = 20 by norm_num [Nat.choose]] at h
  have e : (C 5 : MvPolynomial σ ℝ) = C (1 / 4) * C 20 := by
    rw [← C_mul]
    norm_num
  convert isSumSq_C_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num) h using 1
  unfold N
  simp only [mul_pow, C_half_sq, e]
  ring

private theorem bound_N (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (C 5 * BN z - ∑ S with #S = 6, N z S ^ 2) := by
  convert sos_sum_sub (univ.filter fun S : Finset ι ↦ #S = 6) fun S hS ↦
    bound_N_one z S (mem_filter.1 hS).2 using 2
  unfold BN
  rw [mul_sum]

/-- The pair of triples `(A + i, (S ∖ A) + i)` of a term of `J_{S,i}`. -/
private def pJ (q : (_ : Finset ι) × ι × Finset ι) : Finset ι × Finset ι :=
  (insert q.2.1 q.2.2, insert q.2.1 (q.1 \ q.2.2))

/-- The pair of triples `(A, S ∖ A)` of a term of `N_S`. -/
private def pN (q : (_ : Finset ι) × Finset ι) : Finset ι × Finset ι := (q.2, q.1 \ q.2)

/-- `b_X² b_Y²`. -/
private noncomputable def F2 (z : Finset ι → MvPolynomial σ ℝ) (p : Finset ι × Finset ι) :
    MvPolynomial σ ℝ :=
  b z p.1 ^ 2 * b z p.2 ^ 2

/-- The pairs of triples in `BJ` (meeting in one point) and in `BN` (disjoint) are distinct
pairs, so `BJ + BN ≼ h₃²`. -/
private theorem bound_P (z : Finset ι → MvPolynomial σ ℝ) :
    IsSumSq (hk z 3 ^ 2 - BJ z - BN z) := by
  have e₀ : hk z 3 ^ 2 = ∑ p ∈ (univ.filter fun X : Finset ι ↦ #X = 3) ×ˢ
      (univ.filter fun X : Finset ι ↦ #X = 3), F2 z p := by
    rw [sq, hk, sum_mul_sum, sum_product]
    rfl
  have eJ : BJ z = ∑ q ∈ (univ.filter fun S : Finset ι ↦ #S = 4).sigma
      (fun S ↦ Sᶜ ×ˢ univ.filter fun A ↦ A ⊆ S ∧ #A = 2), F2 z (pJ q) := by
    rw [sum_sigma]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_product]
    rfl
  have eN : BN z = ∑ q ∈ (univ.filter fun S : Finset ι ↦ #S = 6).sigma
      (fun S ↦ univ.filter fun A ↦ A ⊆ S ∧ #A = 3), F2 z (pN q) := by
    rw [sum_sigma]
    rfl
  rw [e₀, eJ, eN]
  refine sos_inj₂ ?_ ?_ ?_ ?_ ?_ fun p _ ↦ (IsSumSq.sq _).mul (IsSumSq.sq _)
  · rintro ⟨S, i, A⟩ hq
    simp only [mem_sigma, mem_product, mem_compl, mem_filter, mem_univ, true_and] at hq
    obtain ⟨hS, hi, hAS, hA⟩ := hq
    have hiA : i ∉ A := fun h ↦ hi (hAS h)
    have hiSA : i ∉ S \ A := fun h ↦ hi (mem_sdiff.1 h).1
    simp only [pJ, mem_product, mem_filter, mem_univ, true_and]
    rw [card_insert_of_notMem hiA, card_insert_of_notMem hiSA, card_sdiff_of_subset hAS, hS, hA]
    exact ⟨rfl, rfl⟩
  · rintro ⟨S, A⟩ hq
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
    simp only [pN, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨hq.2.2, by rw [card_sdiff_of_subset hq.2.1, hq.1, hq.2.2]⟩
  · rintro ⟨S, i, A⟩ hq ⟨S', i', A'⟩ hq' e
    simp only [mem_coe, mem_sigma, mem_product, mem_compl, mem_filter, mem_univ, true_and]
      at hq hq'
    obtain ⟨hS, hi, hAS, hA⟩ := hq
    obtain ⟨hS', hi', hAS', hA'⟩ := hq'
    simp only [pJ, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    have key : ∀ (S : Finset ι) (i : ι) (A : Finset ι), insert i A ∩ insert i (S \ A) = {i} :=
      fun S i A ↦ by rw [← insert_inter_distrib, inter_sdiff_self, insert_empty]
    have hii : i = i' := by
      have h := key S i A
      rw [e₁, e₂, key S' i' A'] at h
      exact (singleton_inj.1 h).symm
    subst hii
    have hA₀ : A = A' := by
      rw [← erase_insert fun h ↦ hi (hAS h), e₁, erase_insert fun h ↦ hi' (hAS' h)]
    subst hA₀
    have hSA : S \ A = S' \ A := by
      rw [← erase_insert fun h ↦ hi (mem_sdiff.1 h).1, e₂,
        erase_insert fun h ↦ hi' (mem_sdiff.1 h).1]
    have : S = S' := by
      rw [← union_sdiff_of_subset hAS, hSA, union_sdiff_of_subset hAS']
    subst this
    rfl
  · rintro ⟨S, A⟩ hq ⟨S', A'⟩ hq' e
    simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hq hq'
    simp only [pN, Prod.mk.injEq] at e
    obtain ⟨rfl, e₂⟩ := e
    have : S = S' := by
      rw [← union_sdiff_of_subset hq.2.1, e₂, union_sdiff_of_subset hq'.2.1]
    subst this
    rfl
  · rintro ⟨S, i, A⟩ _ ⟨S', A'⟩ _ e
    simp only [pJ, pN, Prod.mk.injEq] at e
    have h₁ : i ∈ A' := e.1 ▸ mem_insert_self i A
    have h₂ : i ∈ S' \ A' := e.2 ▸ mem_insert_self i (S \ A)
    exact (mem_sdiff.1 h₂).2 h₁

/-! ### The residual quartic -/

/-- **The residual quartic is a sum of squares.** -/
theorem isSumSq_R (z : Finset ι → MvPolynomial σ ℝ) : IsSumSq (R z) := by
  have h3 := isSumSq_hk z 3
  have h5 := isSumSq_hk z 5
  have hBJ : IsSumSq (BJ z) := IsSumSq.sum fun _ _ ↦ IsSumSq.sum fun _ _ ↦
    IsSumSq.sum fun _ _ ↦ (IsSumSq.sq _).mul (IsSumSq.sq _)
  have hBN : IsSumSq (BN z) := IsSumSq.sum fun _ _ ↦ IsSumSq.sum fun _ _ ↦
    (IsSumSq.sq _).mul (IsSumSq.sq _)
  have key := (isSumSq_C_mul (c := 1 / 8) (by norm_num) (bound_H z)).add <|
    (isSumSq_C_mul (c := 5 / 34) (by norm_num) (bound_L z)).add <|
    (isSumSq_C_mul (c := 7 / 4) (by norm_num) (bound_J z)).add <|
    (isSumSq_C_mul (c := 105 / 184) (by norm_num) (bound_N z)).add <|
    (isSumSq_C_mul (c := 3) (by norm_num) (bound_P z)).add <|
    (isSumSq_C_mul (c := 3 / 8) (by norm_num) hBJ).add <|
    (isSumSq_C_mul (c := 27 / 184) (by norm_num) hBN).add <|
    (isSumSq_C_mul (c := 23 / 68) (by norm_num) (h3.mul h5)).add <|
    (isSumSq_C_mul (c := 3) (by norm_num) (IsSumSq.sq (hk z 5 + (h z - hk z 3 - hk z 5)))).add <|
    isSumSq_C_mul (c := 6) (by norm_num) (h3.mul (isSumSq_rest z))
  have e₁ : (C (1 / 8 : ℝ) : MvPolynomial σ ℝ) * 10 + C (5 / 34) * 30 + C (23 / 68) = 6 := by
    rw [← map_ofNat C 10, ← map_ofNat C 30, ← map_ofNat C 6, ← C_mul, ← C_mul, ← C_add,
      ← C_add]
    norm_num
  have e₂ : (C (7 / 4 : ℝ) : MvPolynomial σ ℝ) * C (3 / 2) + C (3 / 8) = C 3 := by
    rw [← C_mul, ← C_add]
    norm_num
  have e₃ : (C (105 / 184 : ℝ) : MvPolynomial σ ℝ) * C 5 + C (27 / 184) = C 3 := by
    rw [← C_mul, ← C_add]
    norm_num
  have e₄ : (C (3 : ℝ) : MvPolynomial σ ℝ) = 3 := map_ofNat C 3
  have e₅ : (C (6 : ℝ) : MvPolynomial σ ℝ) = 6 := map_ofNat C 6
  convert key using 1
  unfold R
  linear_combination (-(hk z 3 * hk z 5)) * e₁ - BJ z * e₂ - BN z * e₃ -
    (hk z 3 ^ 2 + (hk z 5 + (h z - hk z 3 - hk z 5)) ^ 2) * e₄ -
    (hk z 3 * (h z - hk z 3 - hk z 5)) * e₅

end SoS.Cube.FKN
