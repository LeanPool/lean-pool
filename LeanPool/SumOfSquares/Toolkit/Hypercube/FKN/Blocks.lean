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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.FKN.Cancel

/-!
# The blocks of the FKN quartic

`SoS.Cube.FKN.isSumSq_Q_sub_R`: `Q - R` is a sum of squares, with one block for each `S ⊆ ι`,
using the cancellation `SoS.Cube.FKN.cancel` of the terms with one `a` and three `b`'s.

**Proof.** By `T = S ∆ {i}`, `s h = ∑_S ∑ᵢ X_{S,i}²`, so `s h + ∑_S (∑ᵢ X_{S,i})²` is a sum of
Gram forms in the `X_{S,i}` with diagonal `2` and off-diagonal entries `1`. As
`X_{S,i} X_{S,j} = X_{S',i} X_{S',j}` for `S' = S ∆ {i, j}`, weight can move from the pairs
inside `S` to the pairs outside `S'`, `|S'| = |S| - 2`: a block of size `k` loses `c_k` on its
inside off-diagonal entries and gains `c_{k+2}` on its outside ones, for `c_4 = 1`, `c_6 = 3/7`,
`c_k = 3/(k-1)` for even `k ≥ 8`, and `c_k = 0` otherwise. With `U_S = ∑_{i ∈ S} X_{S,i}` and
`V_S = ∑_{i ∉ S} X_{S,i}`, also `2K = ∑_{|S|=2} 2 p_S²`,
`12 ∑_{|T|=3} p_T b_T = ∑_{|S|=2} 4 p_S V_S`, and `∑_{|S|=2} p_S H_S = (1/2) ∑_{|S|=4} U_S V_S`
lowers the mixed entries of the blocks of size `4` to `3/4`; by the cancellation,
`∑_{|S|=2} V_S H_S` is the sum of the terms `X J`, `X L`, `U N`. Completing the squares, with
`X = X_{S,i}`, the blocks are

* `|S| = 2`: `2 (p_S + V_S + H_S/4)²` (here `X_{S,i} = 0` for `i ∈ S`);
* `|S| = 4`: `(17/40) ∑_{i ∈ S} (X - (10/17) L_{S,i})² + (4/7) ∑_{i ∉ S} (X - (7/4) J_{S,i})²
  + (63/40) ∑_{i ∈ S} (X - U_S/4)² + (10/7) (V_S + (21/40) U_S)²`;
* `|S| = 6`: `(10/7) ∑_{i ∈ S} (X - U_S/6)² + (4/7) ∑_{i ∉ S} X² + (10/7) (V_S + (7/10) U_S)²
  + (23/210) (U_S - (105/46) N_S)²`;
* even `|S| = k ≥ 8`: `((k+2)/(k-1)) ∑_{i ∈ S} (X - U_S/k)² + ((k-2)/(k+1)) ∑_{i ∉ S} X²
  + ((k-2)/k) (U_S + (k/(k-2)) V_S)² + ((k-8)/((k+1)(k-2))) V_S²`;
* otherwise, the Gram form `∑ᵢ X² + (∑ᵢ X)²`;

and their sum is `Q - R`. Each identity between polynomials with fractional coefficients is
checked at every real point (`MvPolynomial.funext`).
-/

@[expose] public section

namespace SoS.Cube.FKN

open MvPolynomial Finset

/-! ### Finite sums -/

section Sums

variable {ι : Type*} [DecidableEq ι]

/-- Pairs: `∑_{P ⊆ s, |P| = 2} 2 F(P) = ∑_{i ∈ s} ∑_{j ∈ s \ {i}} F({j, i})`. -/
private theorem sum_powersetCard_two {M : Type*} [CommSemiring M] (s : Finset ι)
    (F : Finset ι → M) :
    ∑ P ∈ s.powersetCard 2, 2 * F P = ∑ i ∈ s, ∑ j ∈ s \ {i}, F {j, i} := by
  have h := sum_powersetCard_succ_sum s 1 (fun P _ => F P)
  rw [sum_powersetCard_one] at h
  simp only [sum_const] at h
  rw [← h]
  refine sum_congr rfl fun P hP => ?_
  rw [(mem_powersetCard.1 hP).2, nsmul_eq_mul]
  norm_num

/-- `(∑ xᵢ)² - ∑ xᵢ² = ∑_{i ≠ j} xᵢ xⱼ`. -/
private theorem sq_sub_sum_sq {R : Type*} [CommRing R] (s : Finset ι) (x : ι → R) :
    (∑ i ∈ s, x i) ^ 2 - ∑ i ∈ s, x i ^ 2 = ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j := by
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase s _ hi]
  ring

private theorem sum_sum_erase_eq_ite [Fintype ι] {M : Type*} [AddCommMonoid M] (s : Finset ι)
    (g : ι → ι → M) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, g i j =
      ∑ i, ∑ j, if i ∈ s ∧ j ∈ s ∧ j ≠ i then g i j else 0 := by
  rw [← Fintype.sum_extend_by_zero s]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ← Fintype.sum_extend_by_zero (s.erase i)]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s <;> by_cases hji : j = i <;> simp [hi, hj, hji]
  · simp [hi]

private theorem sum_sum_sum_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    {g g' : α → β → β → M} (h : ∀ i j, ∑ S, g S i j = ∑ S, g' S i j) :
    ∑ S, ∑ i, ∑ j, g S i j = ∑ S, ∑ i, ∑ j, g' S i j := by
  calc ∑ S, ∑ i, ∑ j, g S i j = ∑ i, ∑ j, ∑ S, g S i j := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, ∑ S, g' S i j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    _ = ∑ S, ∑ i, ∑ j, g' S i j := by
        symm; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm

omit [DecidableEq ι] in
private theorem sum_sub_mul_sq {R : Type*} [CommRing R] (s : Finset ι) (x y : ι → R) (c : R) :
    ∑ i ∈ s, (x i - c * y i) ^ 2 =
      ∑ i ∈ s, x i ^ 2 - 2 * c * ∑ i ∈ s, x i * y i + c ^ 2 * ∑ i ∈ s, y i ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
private theorem sum_sub_const_sq {R : Type*} [CommRing R] (s : Finset ι) (x : ι → R) (c u : R)
    (hu : ∑ i ∈ s, x i = u) :
    ∑ i ∈ s, (x i - c * u) ^ 2 = ∑ i ∈ s, x i ^ 2 - 2 * c * u ^ 2 + c ^ 2 * s.card * u ^ 2 := by
  have : ∑ i ∈ s, (x i - c * u) ^ 2 = ∑ i ∈ s, (x i ^ 2 - 2 * c * u * x i + c ^ 2 * u ^ 2) :=
    sum_congr rfl fun i _ => by ring
  rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, sum_const, nsmul_eq_mul]
  ring

end Sums

/-! ### Identities between the quartic's terms -/

section Identities

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] (z : Finset ι → MvPolynomial σ ℝ)

/-- `s h = ∑_S ∑ᵢ X_{S,i}²`, by `T = S ∆ {i}`. -/
private theorem s_mul_h : s z * h z = ∑ S, ∑ i, xm z S i ^ 2 := by
  rw [s, h, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp ((symmDiff_left_involutive {i}).toPerm _)]
  refine sum_congr rfl fun S _ => ?_
  simp [xm, mul_pow]

/-- `∑_{|S|=2} p_S V_S = 3 ∑_{|T|=3} p_T b_T`. -/
private theorem sum_p_V : ∑ S with S.card = 2, p z S * V z S = 3 * E3 z := by
  rw [E3, univ_filter_card_eq, univ_filter_card_eq]
  calc ∑ S ∈ univ.powersetCard 2, p z S * V z S
      = ∑ T ∈ univ.powersetCard 2, ∑ i ∈ univ \ T, p z (insert i T) * b z (insert i T) := by
        refine sum_congr rfl fun T _ => ?_
        rw [V, mul_sum, compl_eq_univ_sdiff]
        refine sum_congr rfl fun i hi => ?_
        have hi' : i ∉ T := (mem_sdiff.1 hi).2
        rw [xm, p, p, prod_insert hi', symmDiff_singleton_of_notMem hi']
        ring
    _ = ∑ S ∈ univ.powersetCard 3, ∑ i ∈ S, p z S * b z S :=
        (sum_powersetCard_succ_sum univ 2 fun T _ => p z T * b z T).symm
    _ = 3 * ∑ S ∈ univ.powersetCard 3, p z S * b z S := by
        rw [mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul]
        norm_num

/-- `2 ∑_{|S|=2} p_S H_S = ∑_{|S|=4} U_S V_S`: both are the sum of
`aᵢ aⱼ b_T b_{T ∪ {i, j}}` over `|T| = 3` and ordered pairs `i ≠ j` outside `T`. -/
private theorem two_mul_sum_p_H :
    2 * ∑ S with S.card = 2, p z S * H z S = ∑ S with S.card = 4, U z S * V z S := by
  rw [univ_filter_card_eq, univ_filter_card_eq]
  have hR : ∑ S ∈ univ.powersetCard 4, U z S * V z S =
      ∑ T ∈ univ.powersetCard 3, ∑ i ∈ univ \ T, ∑ j ∈ (univ \ T) \ {i},
        a z i * a z j * (b z T * b z (insert j (insert i T))) := by
    simp only [U, sum_mul]
    rw [sum_powersetCard_succ_sum univ 3]
    refine sum_congr rfl fun T _ => sum_congr rfl fun i hi => ?_
    have hi' : i ∉ T := (mem_sdiff.1 hi).2
    rw [xm, symmDiff_singleton_of_mem (mem_insert_self i T), erase_insert hi', V, mul_sum]
    have hc : (insert i T)ᶜ = (univ \ T) \ {i} := by
      ext x; simp only [mem_compl, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
      tauto
    rw [hc]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ∉ insert i T := by
      simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at hj
      simp only [mem_insert]; tauto
    rw [xm, symmDiff_singleton_of_notMem hj']
    ring
  have hL : 2 * ∑ S ∈ univ.powersetCard 2, p z S * H z S =
      ∑ T ∈ univ.powersetCard 3, ∑ i ∈ univ \ T, ∑ j ∈ (univ \ T) \ {i},
        a z i * a z j * (b z T * b z (insert j (insert i T))) := by
    rw [mul_sum]
    simp only [H, mul_sum]
    rw [sum_comm' (t' := univ.powersetCard 3) (s' := fun T => (univ \ T).powersetCard 2) ?_]
    · refine sum_congr rfl fun T _ => ?_
      rw [sum_powersetCard_two (univ \ T) fun P => p z P * (b z T * b z (T ∪ P))]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by
        simp only [mem_sdiff, mem_univ, true_and, mem_singleton] at hj; exact hj.2
      have hT : T ∪ {j, i} = insert j (insert i T) := by
        ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
      rw [p, prod_pair hji, hT]
      ring
    · intro P T
      simp only [mem_powersetCard, mem_filter, mem_univ, true_and, subset_univ, subset_sdiff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3.symm, h1⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3, h1.symm⟩
  rw [hL, hR]

private theorem sum_p_H :
    ∑ S with S.card = 2, p z S * H z S = C (1 / 2) * ∑ S with S.card = 4, U z S * V z S := by
  rw [← two_mul_sum_p_H, ← mul_assoc, ← map_ofNat C 2, ← C_mul]
  norm_num

/-- The Gram shift between blocks: `X_{S,i} X_{S,j} = X_{S',i} X_{S',j}` for
`S' = S ∆ {i, j}`, so inside pairs of `S` are outside pairs of `S'`, with `|S| = |S'| + 2`. -/
private theorem sum_shift (f : ℕ → ℝ) :
    ∑ S, C (f S.card) * (U z S ^ 2 - ∑ i ∈ S, xm z S i ^ 2) =
      ∑ S, C (f (S.card + 2)) * (V z S ^ 2 - ∑ i ∈ Sᶜ, xm z S i ^ 2) := by
  simp only [U, V, sq_sub_sum_sq, sum_sum_erase_eq_ite, mul_sum, mul_ite, mul_zero]
  refine sum_sum_sum_comm fun i j => ?_
  by_cases hij : j = i
  · simp [hij]
  rw [← Equiv.sum_comp ((symmDiff_left_involutive {i, j}).toPerm _)]
  refine sum_congr rfl fun S _ => ?_
  have hi : i ∈ symmDiff S {i, j} ↔ i ∉ S := by simp [mem_symmDiff]
  have hj : j ∈ symmDiff S {i, j} ↔ j ∉ S := by simp [mem_symmDiff]
  simp only [Function.Involutive.coe_toPerm, hi, hj, mem_compl]
  by_cases hS : i ∉ S ∧ j ∉ S
  · have hD : symmDiff S {i, j} = insert i (insert j S) := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]; grind
    have hcard : (symmDiff S {i, j}).card = S.card + 2 := by
      rw [hD, card_insert_of_notMem (by simp only [mem_insert]; grind),
        card_insert_of_notMem hS.2]
    have h1 : symmDiff (symmDiff S {i, j}) {i} = symmDiff S {j} := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]; grind
    have h2 : symmDiff (symmDiff S {i, j}) {j} = symmDiff S {i} := by
      ext x; simp only [mem_symmDiff, mem_insert, mem_singleton]; grind
    simp only [hS, hij, not_false_eq_true, true_and, ne_eq, ↓reduceIte, hcard, xm, h1, h2]
    ring
  · have : ¬(i ∉ S ∧ j ∉ S ∧ j ≠ i) := fun h => hS ⟨h.1, h.2.1⟩
    rw [ite_eq_right this, ite_eq_right this]

end Identities

/-! ### The blocks -/

section Blocks

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] (z : Finset ι → MvPolynomial σ ℝ)

/-- The shift of the inside off-diagonal Gram entries of a block of size `k`: `1` for `k = 4`,
`3/7` for `k = 6`, `3/(k-1)` for even `k ≥ 8`, and `0` otherwise. A block of size `k` gains
`cin (k + 2)` on its outside entries, which the blocks of size `k + 2` lose inside. -/
private noncomputable def cin (k : ℕ) : ℝ :=
  if Even k ∧ 4 ≤ k then (if k = 6 then 3 / 7 else 3 / ((k : ℝ) - 1)) else 0

/-- The natural Gram form of a block, `∑ᵢ X_{S,i}² + (∑ᵢ X_{S,i})²`. -/
private noncomputable def gram (S : Finset ι) : MvPolynomial σ ℝ :=
  ∑ i, xm z S i ^ 2 + (∑ i, xm z S i) ^ 2

/-- The further terms of a block with `|S| = 2`. -/
private noncomputable def ext2 (S : Finset ι) : MvPolynomial σ ℝ :=
  2 * p z S ^ 2 + 4 * (p z S * V z S) + p z S * H z S + V z S * H z S + C (1 / 8) * H z S ^ 2

/-- The further terms of a block with `|S| = 4`. -/
private noncomputable def ext4 (S : Finset ι) : MvPolynomial σ ℝ :=
  -(C (1 / 2) * (U z S * V z S)) - 2 * ∑ i ∈ Sᶜ, xm z S i * J z S i -
    C (1 / 2) * ∑ i ∈ S, xm z S i * L z S i + C (7 / 4) * ∑ i ∈ Sᶜ, J z S i ^ 2 +
    C (5 / 34) * ∑ i ∈ S, L z S i ^ 2

/-- The further terms of a block with `|S| = 6`. -/
private noncomputable def ext6 (S : Finset ι) : MvPolynomial σ ℝ :=
  -(C (1 / 2) * (U z S * N z S)) + C (105 / 184) * N z S ^ 2

private noncomputable def extra (S : Finset ι) : MvPolynomial σ ℝ :=
  if S.card = 2 then ext2 z S else if S.card = 4 then ext4 z S else
    if S.card = 6 then ext6 z S else 0

private noncomputable def blk2 (S : Finset ι) : MvPolynomial σ ℝ :=
  C 2 * (p z S + V z S + C (1 / 4) * H z S) ^ 2

private noncomputable def blk4 (S : Finset ι) : MvPolynomial σ ℝ :=
  C (17 / 40) * ∑ i ∈ S, (xm z S i - C (10 / 17) * L z S i) ^ 2 +
    C (4 / 7) * ∑ i ∈ Sᶜ, (xm z S i - C (7 / 4) * J z S i) ^ 2 +
    C (63 / 40) * ∑ i ∈ S, (xm z S i - C (1 / 4) * U z S) ^ 2 +
    C (10 / 7) * (V z S + C (21 / 40) * U z S) ^ 2

private noncomputable def blk6 (S : Finset ι) : MvPolynomial σ ℝ :=
  C (10 / 7) * ∑ i ∈ S, (xm z S i - C (1 / 6) * U z S) ^ 2 +
    C (4 / 7) * ∑ i ∈ Sᶜ, xm z S i ^ 2 +
    C (10 / 7) * (V z S + C (7 / 10) * U z S) ^ 2 +
    C (23 / 210) * (U z S - C (105 / 46) * N z S) ^ 2

private noncomputable def blkE (S : Finset ι) : MvPolynomial σ ℝ :=
  C (((S.card : ℝ) + 2) / ((S.card : ℝ) - 1)) *
      ∑ i ∈ S, (xm z S i - C (1 / (S.card : ℝ)) * U z S) ^ 2 +
    C (((S.card : ℝ) - 2) / ((S.card : ℝ) + 1)) * ∑ i ∈ Sᶜ, xm z S i ^ 2 +
    C (((S.card : ℝ) - 2) / (S.card : ℝ)) *
      (U z S + C ((S.card : ℝ) / ((S.card : ℝ) - 2)) * V z S) ^ 2 +
    C (((S.card : ℝ) - 8) / (((S.card : ℝ) + 1) * ((S.card : ℝ) - 2))) * V z S ^ 2

/-- The sum of squares of the block `S`. -/
private noncomputable def blk (S : Finset ι) : MvPolynomial σ ℝ :=
  if S.card = 2 then blk2 z S else if S.card = 4 then blk4 z S else
    if S.card = 6 then blk6 z S else if Even S.card ∧ 8 ≤ S.card then blkE z S else gram z S

private theorem isSumSq_blk (S : Finset ι) : IsSumSq (blk z S) := by
  have hs : ∀ (t : Finset ι) (f : ι → MvPolynomial σ ℝ), IsSumSq (∑ i ∈ t, f i ^ 2) :=
    fun t f => IsSumSq.sum (I := t) fun i _ => IsSumSq.sq _
  unfold blk
  split_ifs with h2 h4 h6 hE
  · exact isSumSq_C_mul (by norm_num) (IsSumSq.sq _)
  · exact (((isSumSq_C_mul (by norm_num) (hs _ _)).add (isSumSq_C_mul (by norm_num) (hs _ _))).add
      (isSumSq_C_mul (by norm_num) (hs _ _))).add (isSumSq_C_mul (by norm_num) (IsSumSq.sq _))
  · exact (((isSumSq_C_mul (by norm_num) (hs _ _)).add (isSumSq_C_mul (by norm_num) (hs _ _))).add
      (isSumSq_C_mul (by norm_num) (IsSumSq.sq _))).add
      (isSumSq_C_mul (by norm_num) (IsSumSq.sq _))
  · have hk : (8 : ℝ) ≤ S.card := by exact_mod_cast hE.2
    exact (((isSumSq_C_mul (div_nonneg (by linarith) (by linarith)) (hs _ _)).add
      (isSumSq_C_mul (div_nonneg (by linarith) (by linarith)) (hs _ _))).add
      (isSumSq_C_mul (div_nonneg (by linarith) (by linarith)) (IsSumSq.sq _))).add
      (isSumSq_C_mul (div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
        (IsSumSq.sq _))
  · exact (hs _ _).add (IsSumSq.sq _)

omit [Fintype ι] in
private theorem sum_xm_sub_U_sq (S : Finset ι) (c : MvPolynomial σ ℝ) :
    ∑ i ∈ S, (xm z S i - c * U z S) ^ 2 =
      ∑ i ∈ S, xm z S i ^ 2 - 2 * c * U z S ^ 2 + c ^ 2 * S.card * U z S ^ 2 :=
  sum_sub_const_sq _ _ _ _ rfl

/-- Each block is its natural Gram form, shifted, plus its further terms. -/
private theorem blk_eq (S : Finset ι) :
    blk z S = gram z S - C (cin S.card) * (U z S ^ 2 - ∑ i ∈ S, xm z S i ^ 2) +
      C (cin (S.card + 2)) * (V z S ^ 2 - ∑ i ∈ Sᶜ, xm z S i ^ 2) + extra z S := by
  have hg : gram z S =
      ∑ i ∈ S, xm z S i ^ 2 + ∑ i ∈ Sᶜ, xm z S i ^ 2 + (U z S + V z S) ^ 2 := by
    rw [gram, sum_add_sum_compl, U, V, sum_add_sum_compl]
  by_cases h2 : S.card = 2
  · have h0 : ∀ i ∈ S, xm z S i = 0 := fun i hi => by
      simp [xm, b, symmDiff_singleton_of_mem hi, card_erase_of_mem hi, h2]
    have hU : U z S = 0 := sum_eq_zero h0
    have hX : ∑ i ∈ S, xm z S i ^ 2 = 0 := sum_eq_zero fun i hi => by rw [h0 i hi]; ring
    rw [show blk z S = blk2 z S by simp [blk, h2], show extra z S = ext2 z S by simp [extra, h2],
      show cin S.card = 0 by rw [h2]; norm_num [cin, Nat.even_iff],
      show cin (S.card + 2) = 1 by rw [h2]; norm_num [cin, Nat.even_iff], hg, hU, hX, blk2, ext2]
    refine MvPolynomial.funext fun v => ?_
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, map_ofNat, map_zero, map_one]
    ring
  by_cases h4 : S.card = 4
  · rw [show blk z S = blk4 z S by simp [blk, h4], show extra z S = ext4 z S by simp [extra, h4],
      show cin S.card = 1 by rw [h4]; norm_num [cin, Nat.even_iff],
      show cin (S.card + 2) = 3 / 7 by rw [h4]; norm_num [cin, Nat.even_iff], hg, blk4, ext4,
      sum_xm_sub_U_sq, sum_sub_mul_sq, sum_sub_mul_sq, h4]
    refine MvPolynomial.funext fun v => ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, eval_C, map_ofNat, Nat.cast_ofNat]
    ring
  by_cases h6 : S.card = 6
  · rw [show blk z S = blk6 z S by simp [blk, h6], show extra z S = ext6 z S by simp [extra, h6],
      show cin S.card = 3 / 7 by rw [h6]; norm_num [cin, Nat.even_iff],
      show cin (S.card + 2) = 3 / 7 by rw [h6]; norm_num [cin, Nat.even_iff], hg, blk6, ext6,
      sum_xm_sub_U_sq, h6]
    refine MvPolynomial.funext fun v => ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, eval_C, map_ofNat, Nat.cast_ofNat]
    ring
  have hx : extra z S = 0 := by simp [extra, h2, h4, h6]
  by_cases hE : Even S.card ∧ 8 ≤ S.card
  · have hk : (8 : ℝ) ≤ S.card := by exact_mod_cast hE.2
    have c1 : cin S.card = 3 / ((S.card : ℝ) - 1) := by
      rw [cin, ite_eq_left ⟨hE.1, by omega⟩, ite_eq_right h6]
    have c2 : cin (S.card + 2) = 3 / ((S.card : ℝ) + 1) := by
      rw [cin, ite_eq_left ⟨by rw [Nat.even_add]; simp [hE.1], by omega⟩,
        ite_eq_right (by omega)]
      push_cast; ring
    rw [show blk z S = blkE z S by simp [blk, h2, h4, h6, hE], hx, c1, c2, hg, blkE,
      sum_xm_sub_U_sq]
    refine MvPolynomial.funext fun v => ?_
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, map_ofNat, map_natCast, map_zero]
    have h0 : (S.card : ℝ) ≠ 0 := by positivity
    have h1 : (S.card : ℝ) - 1 ≠ 0 := by linarith
    have h1' : (S.card : ℝ) + 1 ≠ 0 := by linarith
    have h2' : (S.card : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  · have hE' : ¬(S.card % 2 = 0 ∧ 8 ≤ S.card) := by rwa [← Nat.even_iff]
    have c1 : cin S.card = 0 := by
      rw [cin, ite_eq_right]
      rintro ⟨he, hk⟩
      rw [Nat.even_iff] at he
      omega
    have c2 : cin (S.card + 2) = 0 := by
      rw [cin, ite_eq_right]
      rintro ⟨he, hk⟩
      rw [Nat.even_iff] at he
      omega
    rw [show blk z S = gram z S by simp [blk, h2, h4, h6, hE], hx, c1, c2]
    simp

private theorem sum_extra :
    ∑ S, extra z S = ∑ S with S.card = 2, ext2 z S + ∑ S with S.card = 4, ext4 z S +
      ∑ S with S.card = 6, ext6 z S := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [extra]
  split_ifs <;> first | omega | simp

/-- `Q - R` is the sum of the blocks. -/
private theorem Q_sub_R_eq : Q z - R z = ∑ S, blk z S := by
  have h1 : ∑ S, blk z S = ∑ S, gram z S + ∑ S, extra z S := by
    rw [sum_congr rfl fun S _ => blk_eq z S, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
      sum_shift]
    ring
  have h2 : ∑ S, gram z S = s z * h z + ∑ S, (∑ i, xm z S i) ^ 2 := by
    rw [s_mul_h, ← sum_add_distrib]
    rfl
  have h3 : ∑ S with S.card = 2, ext2 z S = 2 * K z + 4 * (3 * E3 z) +
      C (1 / 2) * ∑ S with S.card = 4, U z S * V z S + ∑ S with S.card = 2, V z S * H z S +
      C (1 / 8) * ∑ S with S.card = 2, H z S ^ 2 := by
    rw [K]
    simp only [ext2, sum_add_distrib, ← mul_sum, sum_p_V, sum_p_H]
  have h4 : ∑ S with S.card = 4, ext4 z S = -(C (1 / 2) * ∑ S with S.card = 4, U z S * V z S) -
      2 * ∑ S with S.card = 4, ∑ i ∈ Sᶜ, xm z S i * J z S i -
      C (1 / 2) * ∑ S with S.card = 4, ∑ i ∈ S, xm z S i * L z S i +
      C (7 / 4) * ∑ S with S.card = 4, ∑ i ∈ Sᶜ, J z S i ^ 2 +
      C (5 / 34) * ∑ S with S.card = 4, ∑ i ∈ S, L z S i ^ 2 := by
    simp only [ext4, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  have h6 : ∑ S with S.card = 6, ext6 z S = -(C (1 / 2) * ∑ S with S.card = 6, U z S * N z S) +
      C (105 / 184) * ∑ S with S.card = 6, N z S ^ 2 := by
    simp only [ext6, sum_add_distrib, sum_neg_distrib, ← mul_sum]
  rw [h1, h2, sum_extra, h3, h4, h6, Q, R]
  linear_combination -cancel z

end Blocks

/-- `Q - R` is a sum of squares, for arbitrary Fourier coefficients `z`. -/
theorem isSumSq_Q_sub_R {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (z : Finset ι → MvPolynomial σ ℝ) : IsSumSq (Q z - R z) := by
  rw [Q_sub_R_eq z]
  exact IsSumSq.sum fun S _ => isSumSq_blk z S

end SoS.Cube.FKN
