/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Spike.SharpNaruseSpike

/-!
# Height-parametrized Naruse spike bound

For `n ≥ 10^10` and a diagram `Λ` with `|Λ| = n`, height `H = Λ'_1`, `Λ_{H-1} ≥ H` (so `Λ` contains
the `H × H` square) and width `Λ_1 ≤ C_* H` (`C_* = 4.076`), this file proves
`f^{ν/(r)} / f^ν ≤ 3^r / r!` for every `ν ⊆ Λ` with `|ν| ≥ 0.999 n` and every `1 ≤ r ≤ ν_1`, and
from it the rank-`k` spike bound `Re I_p(1 + Q) ≤ exp(3 tr Q)` for such `p ⊢ n` and PSD `Q` with
`rank(Q) p_1 ≤ n / 1000`.

## Main results

* `Lieb.skewSYTCount_row_div_le_0431`: the single-row bound `f^{ν/(r)} / f^ν ≤ 3^r / r!`.
* `Lieb.normImmanant_one_add_spike_le_0431`: `Re I_p(1 + Q) ≤ exp(3 tr Q)`.
* `Lieb.ofPartition_le_of_stripCoeff_ne_zero`: a nonzero strip coefficient `c^ν_{α,(r)}` forces
  `α ⊆ ν` (through the branching rule `f^{ν/α} = ∑_β c^ν_{α,β} f^β`).

## Method

1. *Separation inside `Λ`* (`Lieb.Sharp0431.hookLength_le_sep31`): the square and the area
outside it,
   `Δ = n - H²`, give `h_ν(i, j + i) ≤ g_j y_i` with `g_j = C_* H + m_j - (j + 1)`,
   `m_j = min(H, Δ/(j + 1 - H))` and `y_i = (Λ_i + H - 2 i)/((C_* + 1) H)`.
2. *Displacement cap* (`Lieb.Sharp0431.lt_capRows_of_mem_excited`): every row `i` of an
excited diagram of
   `(r)` satisfies `(i + 1)(r + i - H) ≤ Δ`, so the Naruse sum runs over the rows `i < D`
   (`Lieb.Sharp0431.sum_excited_row_le_rows`).
3. *Greedy profile by Lagrange duality* (`Lieb.Sharp0431.sum_neg_log_ySep31_le`): by concavity
of `log`,
   `-log(1 - c y_i) ≤ F(i/H) + θ_i log L` with `θ_i = (Λ_i - H)/((C_* - 1) H)` and `∑ θ_i ≤
   Δ/((C_* - 1) H)`, for every Lagrange multiplier `log L ≥ 0`.
4. *Regime 1* (`r ≤ √n / 64`, `Lieb.Sharp0431.regime1_bound31`): `c = r / (r + p_1(y))` with
   `(C_* + 1) H p_1(y) ≤ n + H`.
5. *Regime 2* (`r > √n / 64`): a fixed-point certificate (`Lieb.Sharp0431.certData0431`,
checked by the
   kernel in `Lieb.Sharp0431.certData0431_check`) covers `η = H/√n ∈ (507/1024, 1]` by 20 cells and
   `x = r/√n` by 212 ranges. On each range, tangent lines bound the content side, chords of the
   convex row function bound the row side, and Abel summation controls the floor effects
   (`Lieb.Sharp0431.rangeCheck_sound`). Logarithms are bounded by the `atanh` series with a
   geometric tail
   (`Lieb.Sharp0431.log_le_lnS`).
6. *Spike bound*: the backward induction of `Lieb.spikeSum_diagonal_succ`, in which every
   intermediate diagram stays inside `Λ` by the containment of step 0
   (`Lieb.spikeSum_re_le_0431`).
-/

public section

namespace Lieb

open Finset Equiv

section Containment

variable {N : ℕ}

/-- The embedding of `Fin m` as the first block. -/
@[expose] def inlEmb0431 {m : ℕ} (hm : m ≤ N) : Fin m ↪ Fin N :=
  ⟨fun j => blockEquiv hm (Sum.inl j), (blockEquiv hm).injective.comp Sum.inl_injective⟩

theorem blockPerm_one_right_eq_via {m : ℕ} (hm : m ≤ N) (σ : Perm (Fin m)) :
    blockPerm hm σ 1 = σ.viaFintypeEmbedding (inlEmb0431 hm) := by
  ext i
  obtain ⟨x, rfl⟩ := (blockEquiv hm).surjective i
  rcases x with j | x
  · have h := Perm.viaFintypeEmbedding_apply_image σ (inlEmb0431 hm) j
    change _ = (σ.viaFintypeEmbedding (inlEmb0431 hm) (inlEmb0431 hm j) : ℕ)
    rw [h]
    simp [blockPerm, Equiv.permCongr_apply, inlEmb0431]
  · rw [Perm.viaFintypeEmbedding_apply_notMem_range]
    · simp [blockPerm, Equiv.permCongr_apply]
    · rintro ⟨j, hj⟩
      have := (blockEquiv hm).injective hj
      simp at this

/-- **Branching through Littlewood–Richardson coefficients**:
`f^{ν/α} = ∑_β c^ν_{α,β} f^β`. -/
theorem skewSYTCount_eq_sum_lrCoeff {m : ℕ} (hm : m ≤ N) (ν : Nat.Partition N)
    (α : Nat.Partition m) :
    (skewSYTCount (YoungDiagram.ofPartition ν) (YoungDiagram.ofPartition α) : ℂ) =
      ∑ β : Nat.Partition (N - m), lrCoeff hm ν α β * spechtChar β 1 := by
  rw [← res_k_mult_eq_skewSYTCount hm ν α]
  have hf : ((m.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have key : ∀ σ : Perm (Fin m), spechtChar ν (embedPerm hm σ) =
      ∑ α' : Nat.Partition m, ∑ β : Nat.Partition (N - m),
        lrCoeff hm ν α' β * spechtChar α' σ * spechtChar β 1 := fun σ => by
    rw [← spechtChar_blockPerm_eq_sum, blockPerm_one_right_eq_via, spechtChar_viaFintypeEmbedding]
  simp_rw [key, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ α' : Nat.Partition m, ∑ σ : Perm (Fin m), ∑ β : Nat.Partition (N - m),
      lrCoeff hm ν α' β * spechtChar α' σ * spechtChar β 1 * spechtChar α σ⁻¹ =
        if α' = α then (m.factorial : ℂ) * ∑ β : Nat.Partition (N - m),
          lrCoeff hm ν α' β * spechtChar β 1 else 0 := fun α' => by
    rw [Finset.sum_comm]
    have e : ∀ β : Nat.Partition (N - m), ∑ σ : Perm (Fin m),
        lrCoeff hm ν α' β * spechtChar α' σ * spechtChar β 1 * spechtChar α σ⁻¹ =
          lrCoeff hm ν α' β * spechtChar β 1 *
            ∑ σ : Perm (Fin m), spechtChar α' σ * spechtChar α σ⁻¹ := fun β => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [e, sum_spechtChar_mul_spechtChar_inv]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · simp
  simp_rw [h2]
  rw [Finset.sum_ite_eq' Finset.univ α, ite_eq_left (Finset.mem_univ _), ← mul_assoc,
    inv_mul_cancel₀ hf, one_mul]

/-- **Containment**: a nonzero strip coefficient `c^ν_{α,(N-m)}` forces `α ⊆ ν`. -/
theorem ofPartition_le_of_stripCoeff_ne_zero (ν : Nat.Partition N) {m : ℕ}
    (α : Nat.Partition m) (h : stripCoeff ν α ≠ 0) :
    YoungDiagram.ofPartition α ≤ YoungDiagram.ofPartition ν := by
  obtain ⟨hm, -, -, -⟩ := stripCoeff_ne_zero ν α h
  have hc : lrCoeff hm ν α (Nat.Partition.indiscrete (N - m)) ≠ 0 := fun h0 => h (by
    unfold stripCoeff
    rw [dite_eq_left hm, h0, zero_mul])
  by_contra hle
  have h0 := skewSYTCount_eq_sum_lrCoeff hm ν α
  rw [skewSYTCount_of_not_le hle, Nat.cast_zero] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ β : Nat.Partition (N - m), 0 ≤ (lrCoeff hm ν α β * spechtChar β 1).re :=
    fun β => by
      rw [lrCoeff_eq_lrCoeffNat, spechtChar_one_eq_sytCount, ← Nat.cast_mul, Complex.natCast_re]
      exact Nat.cast_nonneg _
  have hpos : 0 < (lrCoeff hm ν α (Nat.Partition.indiscrete (N - m)) *
      spechtChar (Nat.Partition.indiscrete (N - m)) 1).re := by
    rw [lrCoeff_eq_lrCoeffNat, spechtChar_one_eq_sytCount, ← Nat.cast_mul, Complex.natCast_re]
    have h1 : lrCoeffNat hm ν α (Nat.Partition.indiscrete (N - m)) ≠ 0 := fun h1 => hc (by
      rw [lrCoeff_eq_lrCoeffNat, h1, Nat.cast_zero])
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h1) (sytCount_pos _)
  have := Finset.single_le_sum (fun β _ => hterm β) (Finset.mem_univ
    (Nat.Partition.indiscrete (N - m)))
  linarith

end Containment

namespace Sharp0431

/-! ### The separated Naruse bound over a prescribed range of rows -/

section MasterRows

/-- **Separated Naruse bound for a row, with a row cap.** As `Lieb.sum_excited_row_le`, but with the
product over the rows `i < D` for any `D` bounding the rows of every excited diagram. -/
theorem sum_excited_row_le_rows {ν : YoungDiagram} {r D : ℕ} (g y : ℕ → ℝ)
    (hg : ∀ j < r, 0 ≤ g j)
    (hD : ∀ E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)),
      ∀ u ∈ E, u.1 < D)
    (hy : ∀ i < D, 0 ≤ y i)
    (hH : ∀ i j, j < r → (i, j + i) ∈ ν → (hookLength ν (i, j + i) : ℝ) ≤ g j * y i)
    {c : ℝ} (hc : 0 < c) (hcy : ∀ i < D, c * y i < 1) :
    ∑ E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)),
        ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      (∏ j ∈ range r, g j) * (c⁻¹ ^ r * ∏ i ∈ range D, (1 - c * y i)⁻¹) := by
  classical
  set X := excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) with hX
  set G := ∏ j ∈ range r, g j with hG
  have hG0 : 0 ≤ G := prod_nonneg fun j hj => hg j (mem_range.1 hj)
  have hcard : ∀ E ∈ X, #E = r := fun E hE => by
    rw [card_of_mem_excitedDiagrams hE, card_ofPartition_indiscrete]
  let v : Finset (ℕ × ℕ) → Fin D → ℕ := fun E i => #(E.filter fun u => u.1 = (i : ℕ))
  have hsumv : ∀ E ∈ X, ∑ i : Fin D, v E i = r := by
    intro E hE
    rw [Fin.sum_univ_eq_sum_range (fun i => #(E.filter fun u => u.1 = i)),
      sum_card_fiberwise_eq_card_filter, filter_true_of_mem fun u hu => mem_range.2 (hD E hE u hu),
      hcard E hE]
  have hvle : ∀ E ∈ X, ∀ i, v E i ≤ r := fun E hE i =>
    (card_le_card (filter_subset _ _)).trans (hcard E hE).le
  have hstep : ∀ E ∈ X, ∏ u ∈ E, (hookLength ν u : ℝ) ≤
      G * (c⁻¹ ^ r * ∏ i : Fin D, (c * y i) ^ v E i) := by
    intro E hE
    obtain ⟨d, -, hEq, hmem⟩ := exists_row_excitation hE
    have hinj : Set.InjOn (fun j => (d j, j + d j)) (range r : Set ℕ) := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      omega
    have h1 : ∏ u ∈ E, (hookLength ν u : ℝ) ≤ ∏ u ∈ E, (g (u.2 - u.1) * y u.1) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun u hu => ?_
      rw [hEq, mem_image] at hu
      obtain ⟨j, hj, rfl⟩ := hu
      simp only [Nat.add_sub_cancel]
      exact hH (d j) j (mem_range.1 hj) (hmem j (mem_range.1 hj))
    have h2 : ∏ u ∈ E, g (u.2 - u.1) = G := by
      rw [hEq, prod_image hinj]
      exact prod_congr rfl fun j _ => by simp
    have h3 : ∏ u ∈ E, y u.1 = ∏ i : Fin D, y i ^ v E i := by
      rw [← prod_fiberwise_of_maps_to' (t := range D) (g := Prod.fst)
        (fun u hu => mem_range.2 (hD E hE u hu)) y]
      rw [← Fin.prod_univ_eq_prod_range (fun i => ∏ u ∈ E with u.1 = i, y i)]
      exact prod_congr rfl fun i _ => prod_const _
    have h4 : ∏ i : Fin D, (c * y i) ^ v E i = c ^ r * ∏ i : Fin D, y i ^ v E i := by
      simp_rw [mul_pow]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsumv E hE]
    calc ∏ u ∈ E, (hookLength ν u : ℝ) ≤ ∏ u ∈ E, (g (u.2 - u.1) * y u.1) := h1
      _ = G * ∏ i : Fin D, y i ^ v E i := by rw [prod_mul_distrib, h2, h3]
      _ = G * (c⁻¹ ^ r * ∏ i : Fin D, (c * y i) ^ v E i) := by
          rw [h4, ← mul_assoc (c⁻¹ ^ r), ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  have hvinj : Set.InjOn v (X : Set (Finset (ℕ × ℕ))) := by
    intro E hE E' hE' h
    refine eq_of_card_filter_fst_eq hE hE' fun i => ?_
    by_cases hi : i < D
    · exact congrFun h ⟨i, hi⟩
    · have h0 : ∀ F ∈ X, #(F.filter fun u => u.1 = i) = 0 := fun F hF => by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro u hu hui
        exact hi (hui ▸ hD F hF u hu)
      rw [h0 E hE, h0 E' hE']
  have hcy0 : ∀ i : Fin D, 0 ≤ c * y i := fun i => mul_nonneg hc.le (hy i i.2)
  calc ∑ E ∈ X, ∏ u ∈ E, (hookLength ν u : ℝ)
      ≤ ∑ E ∈ X, G * (c⁻¹ ^ r * ∏ i : Fin D, (c * y i) ^ v E i) := sum_le_sum hstep
    _ = G * c⁻¹ ^ r * ∑ w ∈ X.image v, ∏ i : Fin D, (c * y i) ^ w i := by
        rw [sum_image hvinj, mul_sum]
        exact sum_congr rfl fun E _ => by ring
    _ ≤ G * c⁻¹ ^ r * ∑ w ∈ Fintype.piFinset (fun _ : Fin D => range (r + 1)),
          ∏ i : Fin D, (c * y i) ^ w i := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          fun w _ _ => prod_nonneg fun i _ => pow_nonneg (hcy0 i) _) (by positivity)
        intro w hw
        obtain ⟨E, hE, rfl⟩ := mem_image.1 hw
        simp only [Fintype.mem_piFinset, mem_range]
        exact fun i => Nat.lt_succ_of_le (hvle E hE i)
    _ = G * c⁻¹ ^ r * ∏ i : Fin D, ∑ k ∈ range (r + 1), (c * y i) ^ k := by
        rw [prod_univ_sum]
    _ ≤ G * c⁻¹ ^ r * ∏ i : Fin D, (1 - c * y i)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun k _ =>
          pow_nonneg (hcy0 i) _) fun i _ => ?_) (by positivity)
        have h1 : 0 < 1 - c * y i := sub_pos.2 (hcy i i.2)
        rw [← one_div, le_div_iff₀ h1, geom_sum_mul_neg]
        linarith [pow_nonneg (hcy0 i) (r + 1)]
    _ = G * (c⁻¹ ^ r * ∏ i ∈ range D, (1 - c * y i)⁻¹) := by
        rw [Fin.prod_univ_eq_prod_range (fun i => (1 - c * y i)⁻¹), mul_assoc]

end MasterRows

/-! ### Geometry of a diagram containing the `H × H` square -/

section Square

/-- If `Λ` contains the `H × H` square, every cell `(a, b) ∈ Λ` spans a rectangle
`[0, a] × [H, b]` outside the square: `H² + (a + 1)(b + 1 - H) ≤ |Λ|`. -/
theorem sq_add_rect_le_card {Λ : YoungDiagram} {H : ℕ} (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    {a b : ℕ} (hab : (a, b) ∈ Λ) : H * H + (a + 1) * (b + 1 - H) ≤ Λ.card := by
  have hsub : (range H ×ˢ range H) ∪ (range (a + 1) ×ˢ Ico H (b + 1)) ⊆ Λ.cells := by
    rintro ⟨x, y⟩ h
    rw [YoungDiagram.mem_cells]
    rcases mem_union.1 h with h | h
    · rw [mem_product, mem_range, mem_range] at h
      exact YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_lt_of_le h.2 (hsq x h.1))
    · rw [mem_product, mem_range, mem_Ico] at h
      exact Λ.up_left_mem (Nat.lt_succ_iff.1 h.1) (Nat.lt_succ_iff.1 h.2.2) hab
  have hdisj : Disjoint (range H ×ˢ range H) (range (a + 1) ×ˢ Ico H (b + 1)) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rw [mem_product, mem_range, mem_range] at h1
    rw [mem_product, mem_Ico] at h2
    omega
  have := card_le_card hsub
  rwa [card_union_of_disjoint hdisj, card_product, card_product, card_range, card_range,
    Nat.card_Ico] at this

/-- A diagram with `colLen 0 = H` lies in the strip of its first `H` rows. -/
theorem lt_of_mem_colLen {Λ : YoungDiagram} {H : ℕ} (hH : Λ.colLen 0 = H) {a b : ℕ}
    (hab : (a, b) ∈ Λ) : a < H := by
  have h := Λ.up_left_mem le_rfl (Nat.zero_le b) hab
  rw [YoungDiagram.mem_iff_lt_colLen, hH] at h
  exact h

end Square

/-! ### The separated hook bound inside a bounded-box diagram -/

section Separation31

theorem rowLen_le_of_le31 {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra hlt
  push Not at hlt
  have : (i, ν.rowLen i) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 hlt
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.1 (h this))

theorem colLen_le_of_le31 {μ ν : YoungDiagram} (h : μ ≤ ν) (j : ℕ) : μ.colLen j ≤ ν.colLen j := by
  by_contra hlt
  push Not at hlt
  have : (ν.colLen j, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 hlt
  exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.1 (h this))

/-- The column cap `m_j`: `H` for `j < H`, and `min(H, Δ / (j + 1 - H))` beyond, with
`Δ = n - H²`. -/
noncomputable def mSep31 (n H j : ℕ) : ℝ :=
  if j + 1 ≤ H then (H : ℝ) else min (H : ℝ) (((n - H * H : ℕ) : ℝ) / ((j + 1 - H : ℕ) : ℝ))

/-- The content weight `g_j = C_* H + m_j - (j + 1)`. -/
noncomputable def gSep31 (n H j : ℕ) : ℝ := 1019 / 250 * (H : ℝ) + mSep31 n H j - ((j : ℝ) + 1)

/-- The row weight `y_i = (Λ_i + H - 2 i) / ((C_* + 1) H)`. -/
noncomputable def ySep31 (Λ : YoungDiagram) (H i : ℕ) : ℝ :=
  ((Λ.rowLen i : ℝ) + H - 2 * i) / (1269 / 250 * (H : ℝ))

theorem mSep31_nonneg (n H j : ℕ) : 0 ≤ mSep31 n H j := by
  unfold mSep31
  split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem mSep31_le (n H j : ℕ) : mSep31 n H j ≤ H := by
  unfold mSep31
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem colLen_le_mSep31 {Λ : YoungDiagram} {H : ℕ} (hH : Λ.colLen 0 = H)
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (i j : ℕ) :
    (Λ.colLen (j + i) : ℝ) ≤ mSep31 Λ.card H j := by
  have hle : Λ.colLen (j + i) ≤ H := hH ▸ Λ.colLen_anti 0 _ (Nat.zero_le _)
  unfold mSep31
  split_ifs with hj
  · exact_mod_cast hle
  · refine le_min (by exact_mod_cast hle) ?_
    have hpos : (0 : ℝ) < ((j + 1 - H : ℕ) : ℝ) := by
      have : 0 < j + 1 - H := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hpos]
    rcases Nat.eq_zero_or_pos (Λ.colLen (j + i)) with h0 | hpos'
    · rw [h0]
      simp
    · have hmem : (Λ.colLen (j + i) - 1, j + i) ∈ Λ :=
        YoungDiagram.mem_iff_lt_colLen.2 (by omega)
      have h1 := sq_add_rect_le_card hsq hmem
      rw [Nat.sub_add_cancel hpos'] at h1
      have h2 : Λ.colLen (j + i) * (j + 1 - H) ≤ Λ.card - H * H := by
        have : Λ.colLen (j + i) * (j + 1 - H) ≤ Λ.colLen (j + i) * (j + i + 1 - H) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      exact_mod_cast h2

/-- **Separated hook bound** for `ν ⊆ Λ`, where `Λ` has height `H`, contains the `H × H`
square and has width at most `C_* H`: `h_ν(i, j + i) ≤ g_j y_i`. -/
theorem hookLength_le_sep31 {Λ ν : YoungDiagram} (hν : ν ≤ Λ) {H : ℕ} (hH : Λ.colLen 0 = H)
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (hHpos : 0 < H)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ)) (i j : ℕ) (h : (i, j + i) ∈ ν) :
    (hookLength ν (i, j + i) : ℝ) ≤ gSep31 Λ.card H j * ySep31 Λ H i := by
  have ha := YoungDiagram.mem_iff_lt_rowLen.1 h
  have hb := YoungDiagram.mem_iff_lt_colLen.1 h
  have hN : hookLength ν (i, j + i) + j + 2 * i + 1 = ν.rowLen i + ν.colLen (j + i) := by
    unfold hookLength
    simp only
    omega
  have e : (hookLength ν (i, j + i) : ℝ) + j + 2 * i + 1 = ν.rowLen i + ν.colLen (j + i) := by
    exact_mod_cast hN
  have hcol : (ν.colLen (j + i) : ℝ) ≤ mSep31 Λ.card H j :=
    (Nat.cast_le.2 (colLen_le_of_le31 hν _)).trans (colLen_le_mSep31 hH hsq i j)
  have hrow : (ν.rowLen i : ℝ) ≤ Λ.rowLen i := Nat.cast_le.2 (rowLen_le_of_le31 hν i)
  have hrow0 : (Λ.rowLen i : ℝ) ≤ 1019 / 250 * (H : ℝ) :=
    (Nat.cast_le.2 (Λ.rowLen_anti 0 i (Nat.zero_le _))).trans hwid
  have hm0 := mSep31_nonneg Λ.card H j
  have hmH := mSep31_le Λ.card H j
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  unfold gSep31 ySep31
  set m := mSep31 Λ.card H j
  set A := (Λ.rowLen i : ℝ) + H - 2 * i
  set B := (j : ℝ) + 1 + H - m
  have hS : 0 < 1269 / 250 * (H : ℝ) := by positivity
  have hHAB : (hookLength ν (i, j + i) : ℝ) ≤ A - B := by
    simp only [A, B]
    linarith
  have hB : 0 ≤ B := by
    simp only [B]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hSA : A ≤ 1269 / 250 * (H : ℝ) := by
    simp only [A]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hg : 1019 / 250 * (H : ℝ) + m - ((j : ℝ) + 1) = 1269 / 250 * (H : ℝ) - B := by
    simp only [B]
    ring
  rw [hg, mul_div_assoc', le_div_iff₀ hS]
  nlinarith [mul_nonneg hB (sub_nonneg.2 hSA), mul_le_mul_of_nonneg_right hHAB hS.le]

end Separation31

/-! ### The displacement cap -/

section Cap

/-- The cap predicate `(i + 1)(r + i - H) ≤ n - H²` on the rows of an excited diagram. -/
def capPred (n H r i : ℕ) : Prop := (i + 1) * (r + i - H) ≤ n - H * H

instance (n H r i : ℕ) : Decidable (capPred n H r i) := inferInstanceAs (Decidable ((i + 1) *
    (r + i - H) ≤ n - H * H))

theorem capPred_anti {n H r : ℕ} {i i' : ℕ} (hii : i ≤ i') (h : capPred n H r i') :
    capPred n H r i := by
  unfold capPred at *
  exact (Nat.mul_le_mul (by omega) (by omega)).trans h

/-- The number of rows allowed by the cap. -/
def capRows (n H r : ℕ) : ℕ := #((range H).filter fun i => capPred n H r i)

theorem lt_capRows_iff {n H r i : ℕ} (hi : i < H) : i < capRows n H r ↔ capPred n H r i :=
  (lt_card_filter_iff (P := fun i => capPred n H r i)
    (fun _ _ hjj _ h => capPred_anti hjj h) hi).symm

theorem capRows_le (n H r : ℕ) : capRows n H r ≤ H :=
  (card_le_card (filter_subset _ _)).trans (card_range H).le

theorem lt_capRows_iff' {n H r i : ℕ} : i < capRows n H r ↔ i < H ∧ capPred n H r i := by
  constructor
  · intro h
    have hi : i < H := lt_of_lt_of_le h (capRows_le n H r)
    exact ⟨hi, (lt_capRows_iff hi).1 h⟩
  · rintro ⟨hi, h⟩
    exact (lt_capRows_iff hi).2 h

/-- **Displacement cap**: every row of an excited diagram of `(r)` in `ν ⊆ Λ` satisfies the cap. -/
theorem lt_capRows_of_mem_excited {Λ ν : YoungDiagram} (hν : ν ≤ Λ) {H : ℕ}
    (hH : Λ.colLen 0 = H) (hsq : ∀ i < H, H ≤ Λ.rowLen i) {r : ℕ} (hr : 1 ≤ r)
    {E : Finset (ℕ × ℕ)}
    (hE : E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)))
    {u : ℕ × ℕ} (hu : u ∈ E) : u.1 < capRows Λ.card H r := by
  obtain ⟨d, hd, hEq, hmem⟩ := exists_row_excitation hE
  rw [hEq, mem_image] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  rw [mem_range] at hj
  have hlast := hν (hmem (r - 1) (by omega))
  have hcap : capPred Λ.card H r (d (r - 1)) := by
    have h1 := sq_add_rect_le_card hsq hlast
    unfold capPred
    have e : r - 1 + d (r - 1) + 1 - H = r + d (r - 1) - H := by omega
    rw [e] at h1
    omega
  have hjH : d j < H := lt_of_mem_colLen hH (hν (hmem j hj))
  exact lt_capRows_iff'.2 ⟨hjH, capPred_anti (hd j (r - 1) (by omega) (by omega)) hcap⟩

end Cap

/-! ### The row side: a Lagrangian bound for the greedy profile -/

section RowLagrange

/-- `z₀(w) = 1 - 2 c (1 - w) / (C_* + 1)`, the value of `1 - c y` for an empty row excess. -/
noncomputable def z0R (c w : ℝ) : ℝ := 1 - 2 * c * (1 - w) / (1269 / 250)

/-- `z_M(w) = 1 - c (1 - 2 w / (C_* + 1))`, the value of `1 - c y` for a full row excess. -/
noncomputable def zMR (c w : ℝ) : ℝ := 1 - c * (1 - 2 * w / (1269 / 250))

/-- `F(w) = log max(1, 1/z₀(w), 1/(z_M(w) L))`. -/
noncomputable def FR (c L w : ℝ) : ℝ := Real.log (max 1 (max (z0R c w)⁻¹ ((zMR c w * L)⁻¹)))

theorem z0R_pos {c w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 0 ≤ w) : 0 < z0R c w := by
  unfold z0R
  have : 2 * c * (1 - w) / (1269 / 250) ≤ 2 * c / (1269 / 250) := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  have : 2 * c / (1269 / 250) < 1 := by rw [div_lt_one (by norm_num)]; linarith
  linarith

theorem zMR_pos {c w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 0 ≤ w) : 0 < zMR c w := by
  unfold zMR
  have : 0 ≤ 2 * w / (1269 / 250) := by positivity
  nlinarith

theorem FR_nonneg (c L w : ℝ) : 0 ≤ FR c L w :=
  Real.log_nonneg (le_max_left _ _)

theorem FR_anti {c L w w' : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hL : 0 < L) (hw : 0 ≤ w)
    (hww : w ≤ w') : FR c L w' ≤ FR c L w := by
  have hw' : 0 ≤ w' := hw.trans hww
  have h0 := z0R_pos hc0 hc1 hw
  have hM := zMR_pos hc0 hc1 hw
  have h1 : z0R c w ≤ z0R c w' := by
    unfold z0R
    have : 2 * c * (1 - w') / (1269 / 250) ≤ 2 * c * (1 - w) / (1269 / 250) :=
      div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    linarith
  have h2 : zMR c w ≤ zMR c w' := by
    unfold zMR
    have : 2 * w / (1269 / 250) ≤ 2 * w' / (1269 / 250) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    nlinarith
  unfold FR
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) ?_
  refine max_le_max le_rfl (max_le_max (inv_anti₀ h0 h1) (inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_right h2 hL.le)))

/-- **One row**: with `θ = (Λ_i - H)/((C_* - 1) H) ∈ [0, 1]`,
`-log(1 - c y_i) ≤ F(i/H) + θ log L`. -/
theorem neg_log_one_sub_ySep31_le {Λ : YoungDiagram} {H : ℕ} (hHpos : 0 < H) {i : ℕ}
    (hsq : H ≤ Λ.rowLen i) (hwid : (Λ.rowLen i : ℝ) ≤ 1019 / 250 * (H : ℝ))
    {c L : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hL : 1 ≤ L) :
    -Real.log (1 - c * ySep31 Λ H i) ≤
      FR c L ((i : ℝ) / H) + Real.log L * (((Λ.rowLen i : ℝ) - H) / (769 / 250 * (H : ℝ))) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  set w := (i : ℝ) / H with hw
  have hw0 : 0 ≤ w := by positivity
  set θ := ((Λ.rowLen i : ℝ) - H) / (769 / 250 * (H : ℝ)) with hθ
  have hsq' : (H : ℝ) ≤ Λ.rowLen i := by exact_mod_cast hsq
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have h0 := z0R_pos hc0.le hc1 hw0
  have hM := zMR_pos hc0.le hc1 hw0
  have hid : 1 - c * ySep31 Λ H i = (1 - θ) * z0R c w + θ * zMR c w := by
    simp only [ySep31, z0R, zMR, hθ, hw]
    field_simp
    ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 hM)
    (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hid]
  have hL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hα : -Real.log (z0R c w) ≤ FR c L w := by
    unfold FR
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 h0) ((le_max_left _ _).trans (le_max_right _ _))
  have hβ : -Real.log (zMR c w) - Real.log L ≤ FR c L w := by
    unfold FR
    have : -Real.log (zMR c w) - Real.log L = Real.log ((zMR c w * L)⁻¹) := by
      rw [Real.log_inv, Real.log_mul hM.ne' (by linarith)]
      ring
    rw [this]
    exact Real.log_le_log (inv_pos.2 (by positivity))
      ((le_max_right _ _).trans (le_max_right _ _))
  nlinarith [mul_le_mul_of_nonneg_left hα (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left hβ hθ0]

/-- **Rows**: `∑_{i < D} -log(1 - c y_i) ≤ ∑_{i < D} F(i/H) + log L ⋅ (n - H²)/((C_* - 1) H)`. -/
theorem sum_neg_log_ySep31_le {Λ : YoungDiagram} {H : ℕ} (hHpos : 0 < H)
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ))
    (hHH : H * H ≤ Λ.card) {D : ℕ} (hD : D ≤ H) {c L : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hL : 1 ≤ L) :
    ∑ i ∈ range D, -Real.log (1 - c * ySep31 Λ H i) ≤
      ∑ i ∈ range D, FR c L ((i : ℝ) / H) +
        Real.log L * (((Λ.card - H * H : ℕ) : ℝ) / (769 / 250 * (H : ℝ))) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hterm : ∀ i ∈ range D, -Real.log (1 - c * ySep31 Λ H i) ≤
      FR c L ((i : ℝ) / H) + Real.log L * (((Λ.rowLen i : ℝ) - H) / (769 / 250 * (H : ℝ))) :=
    fun i hi => by
      have hiH : i < H := lt_of_lt_of_le (mem_range.1 hi) hD
      exact neg_log_one_sub_ySep31_le hHpos (hsq i hiH)
        ((Nat.cast_le.2 (Λ.rowLen_anti 0 i (Nat.zero_le _))).trans hwid) hc0 hc1 hL
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_div]
  have hden : (0 : ℝ) ≤ 769 / 250 * (H : ℝ) := by positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ hden) hL0)
  have h1 : ∑ i ∈ range D, ((Λ.rowLen i : ℝ) - H) ≤ ∑ i ∈ range H, ((Λ.rowLen i : ℝ) - H) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hD) fun i hi _ => by
      have : (H : ℝ) ≤ Λ.rowLen i := by exact_mod_cast hsq i (mem_range.1 hi)
      linarith
  have h2 : ((∑ i ∈ range H, Λ.rowLen i : ℕ) : ℝ) ≤ Λ.card := by
    exact_mod_cast sum_rowLen_le_card Λ H
  push_cast at h2
  have h4 : ∑ i ∈ range H, ((Λ.rowLen i : ℝ) - H) = ∑ i ∈ range H, (Λ.rowLen i : ℝ) - H * H := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have h3 : ((Λ.card - H * H : ℕ) : ℝ) = Λ.card - (H : ℝ) * H := by
    rw [Nat.cast_sub hHH]
    push_cast
    ring
  rw [h3]
  linarith

end RowLagrange

/-! ### Fixed-point arithmetic for the certificate

Quantities are naturals or integers scaled by `2^40`. All functions use the raw operations
`Nat.add`, `Nat.mul`, `Nat.div`, which the kernel evaluates directly. -/

section FixedPoint

/-- The fixed-point unit `2^40`. -/
@[expose] def fxOne : ℕ := 1099511627776

theorem fxOne_eq : (fxOne : ℝ) = 2 ^ 40 := by norm_num [fxOne]

/-- Ceiling division `⌈a / b⌉`. -/
@[expose] def cdiv (a b : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add a b) 1) b

theorem cdiv_eq (a b : ℕ) : cdiv a b = (a + b - 1) / b := rfl

theorem div_le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  rw [cdiv_eq, div_le_iff₀ (by exact_mod_cast hb)]
  have h1 : a + b - 1 < (a + b - 1) / b * b + b := by
    have := Nat.lt_div_mul_add (a := a + b - 1) hb
    linarith
  have h2 : a ≤ (a + b - 1) / b * b := by omega
  exact_mod_cast h2

/-- Binary search for `⌊log₂ X⌋` among exponents below `lo + 2^d`. -/
@[expose] def lgGo : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | d + 1, lo, X => if Nat.ble (2 ^ (lo + 2 ^ d)) X then lgGo d (lo + 2 ^ d) X else lgGo d lo X

/-- An exponent `e` with `2^e ≤ X` (for `X ≥ 1`), close to `log₂ X`. -/
@[expose] def lg2 (X : ℕ) : ℕ := lgGo 8 0 X

theorem pow_lgGo_le (d lo X : ℕ) (h : 2 ^ lo ≤ X) : 2 ^ lgGo d lo X ≤ X := by
  induction d generalizing lo with
  | zero => exact h
  | succ d ih =>
    unfold lgGo
    split_ifs with hb
    · exact ih _ (Nat.le_of_ble_eq_true hb)
    · exact ih _ h

theorem pow_lg2_le {X : ℕ} (hX : 0 < X) : 2 ^ lg2 X ≤ X :=
  pow_lgGo_le 8 0 X (by rw [pow_zero]; exact hX)

/-- `2 ⋅ (z + z³/3 + z⁵/5 + z⁷/7) + 2 z⁹ / (9(1 - z²))` at `z = a/b`, as `num / den`:
the numerator. -/
@[expose] def lnNum (a b : ℕ) : ℕ :=
  let a2 := Nat.mul a a
  let b2 := Nat.mul b b
  let d := Nat.sub b2 a2
  Nat.mul (Nat.mul 2 a) (Nat.add (Nat.mul (Nat.mul 315 (Nat.mul b2 (Nat.mul b2 b2))) d)
    (Nat.mul a2 (Nat.add (Nat.mul (Nat.mul 105 (Nat.mul b2 b2)) d)
      (Nat.mul a2 (Nat.add (Nat.mul (Nat.mul 63 b2) d)
        (Nat.mul a2 (Nat.add (Nat.mul 45 d) (Nat.mul 35 a2))))))))

/-- The denominator `315 b⁷ (b² - a²)`. -/
@[expose] def lnDen (a b : ℕ) : ℕ :=
  Nat.mul (Nat.mul 315 (Nat.mul (Nat.mul b b) (Nat.mul (Nat.mul b b) (Nat.mul b b))))
    (Nat.mul b (Nat.sub (Nat.mul b b) (Nat.mul a a)))

theorem lnNum_eq (a b : ℕ) : lnNum a b = 2 * a * (315 * (b * b * (b * b * (b * b))) *
    (b * b - a * a) + a * a * (105 * (b * b * (b * b)) * (b * b - a * a) +
      a * a * (63 * (b * b) * (b * b - a * a) + a * a * (45 * (b * b - a * a) + 35 * (a * a))))) :=
  rfl

theorem lnDen_eq (a b : ℕ) : lnDen a b = 315 * (b * b * (b * b * (b * b))) * (b * (b * b - a *
    a)) :=
  rfl

/-- The tail bound for `log((1 + z)/(1 - z))`. -/
theorem log_div_le_series {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log (1 + z) - Real.log (1 - z) ≤
      2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7) + 2 * z ^ 9 / (9 * (1 - z ^ 2)) := by
  have habs : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one habs
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * (k : ℝ) + 1)) * z ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' 4).2 hS
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => 2 / 9 * z ^ 9 * (z ^ 2) ^ k) (2 / 9 * z ^ 9 * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hz2).mul_left _
  have hle : ∀ k : ℕ, f (k + 4) ≤ 2 / 9 * z ^ 9 * (z ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : z ^ (2 * (k + 4) + 1) = z ^ 9 * (z ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    rw [e]
    have hk : (1 : ℝ) / (2 * ((k + 4 : ℕ) : ℝ) + 1) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h0 : 0 ≤ z ^ 9 * (z ^ 2) ^ k := by positivity
    calc 2 * (1 / (2 * ((k + 4 : ℕ) : ℝ) + 1)) * (z ^ 9 * (z ^ 2) ^ k)
        ≤ 2 * (1 / 9) * (z ^ 9 * (z ^ 2) ^ k) := by gcongr
      _ = 2 / 9 * z ^ 9 * (z ^ 2) ^ k := by ring
  have := hasSum_le hle htail hgeo
  simp only [hf, sum_range_succ, sum_range_zero] at this
  have e2 : 2 / 9 * z ^ 9 * (1 - z ^ 2)⁻¹ = 2 * z ^ 9 / (9 * (1 - z ^ 2)) := by
    field_simp
  norm_num at this
  rw [e2] at this
  linarith

/-- `⌈2^40 ⋅ num/den⌉`, an upper bound for `2^40 log(X / 2^e)`. -/
@[expose] def lnS (X e : ℕ) : ℕ :=
  let a := Nat.sub X (2 ^ e)
  let b := Nat.add X (2 ^ e)
  cdiv (Nat.mul fxOne (lnNum a b)) (lnDen a b)

theorem log_le_lnS {X e : ℕ} (he : 2 ^ e ≤ X) :
    Real.log ((X : ℝ) / 2 ^ e) ≤ (lnS X e : ℝ) / 2 ^ 40 := by
  have hX : 0 < X := lt_of_lt_of_le (by positivity) he
  have h2pos : 0 < 2 ^ e := by positivity
  have hab : X - 2 ^ e < X + 2 ^ e := by omega
  have hb0 : 0 < X + 2 ^ e := by omega
  set a := X - 2 ^ e with ha
  set b := X + 2 ^ e with hb
  have ha' : (a : ℝ) = X - 2 ^ e := by rw [ha, Nat.cast_sub he]; push_cast; ring
  have hb' : (b : ℝ) = X + 2 ^ e := by rw [hb]; push_cast; ring
  set z : ℝ := (a : ℝ) / b with hz
  have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one hb0']; exact_mod_cast hab
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hlog : Real.log ((X : ℝ) / 2 ^ e) = Real.log (1 + z) - Real.log (1 - z) := by
    have h1 : (0 : ℝ) < 1 - z := by linarith
    rw [← Real.log_div (by positivity) h1.ne']
    congr 1
    rw [hz, ha', hb']
    field_simp
    ring
  rw [hlog]
  refine (log_div_le_series hz0 hz1).trans ?_
  have hd : a * a < b * b := Nat.mul_self_lt_mul_self hab
  have hden : 0 < lnDen a b := by
    rw [lnDen_eq]
    have : 0 < b * b - a * a := by omega
    positivity
  have key : (lnS X e : ℝ) / 2 ^ 40 ≥ (lnNum a b : ℝ) / lnDen a b := by
    have h := div_le_cdiv (Nat.mul fxOne (lnNum a b)) (lnDen a b) hden
    simp only [lnS]
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    have e1 : ((Nat.mul fxOne (lnNum a b) : ℕ) : ℝ) = 2 ^ 40 * lnNum a b := by
      rw [Nat.mul_eq]; push_cast; rw [fxOne_eq]
    rw [e1] at h
    have : (lnNum a b : ℝ) / lnDen a b * 2 ^ 40 = 2 ^ 40 * lnNum a b / lnDen a b := by ring
    rw [this]
    exact h
  refine le_trans (le_of_eq ?_) key
  have hd' : ((b * b - a * a : ℕ) : ℝ) = (b : ℝ) * b - a * a := by
    rw [Nat.cast_sub hd.le]; push_cast; ring
  rw [lnNum_eq, lnDen_eq]
  push_cast
  rw [hd', hz]
  have hab2 : (a : ℝ) * a < b * b := by exact_mod_cast hd
  have hbb : (b : ℝ) * b - a * a ≠ 0 := by linarith
  have h1z : 1 - ((a : ℝ) / b) ^ 2 = ((b : ℝ) * b - a * a) / (b * b) := by
    field_simp
  rw [h1z]
  have hb2 : (b : ℝ) ≠ 0 := hb0'.ne'
  have hD2 : -(a : ℝ) ^ 2 + b ^ 2 ≠ 0 := by nlinarith
  have hD3 : (b : ℝ) ^ 2 - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `⌈0.6931471808 ⋅ 2^40⌉`. -/
@[expose] def ln2U : ℕ := 762123385050

/-- `⌊0.6931471803 ⋅ 2^40⌋`. -/
@[expose] def ln2L : ℕ := 762123384499

theorem log_two_le_ln2U : Real.log 2 ≤ (ln2U : ℝ) / 2 ^ 40 := by
  have := Real.log_two_lt_d9
  norm_num [ln2U] at this ⊢
  linarith

theorem ln2L_le_log_two : (ln2L : ℝ) / 2 ^ 40 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [ln2L] at this ⊢
  linarith

/-- An upper bound for `2^40 log(M ⋅ 2^e)`. -/
@[expose] def logBound (M : ℕ) (e : ℤ) : ℤ :=
  (lnS M (lg2 M) : ℤ) + (lg2 M : ℤ) * ln2U + (if 0 ≤ e then e * ln2U else e * ln2L)

theorem log_le_logBound {M : ℕ} (hM : 0 < M) (e : ℤ) :
    Real.log ((M : ℝ) * 2 ^ e) ≤ (logBound M e : ℝ) / 2 ^ 40 := by
  have he := pow_lg2_le hM
  have h1 := log_le_lnS he
  have h2e : (0 : ℝ) < 2 ^ lg2 M := by positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsplit : Real.log ((M : ℝ) * 2 ^ e) =
      Real.log ((M : ℝ) / 2 ^ lg2 M) + (lg2 M : ℝ) * Real.log 2 + (e : ℝ) * Real.log 2 := by
    rw [Real.log_mul hM'.ne' (by positivity), Real.log_div hM'.ne' h2e.ne', Real.log_pow,
      Real.log_zpow]
    ring
  rw [hsplit]
  have hU := log_two_le_ln2U
  have hL := ln2L_le_log_two
  have hlg : (lg2 M : ℝ) * Real.log 2 ≤ (lg2 M : ℝ) * ((ln2U : ℝ) / 2 ^ 40) :=
    mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)
  have he2 : (e : ℝ) * Real.log 2 ≤
      ((if 0 ≤ e then e * (ln2U : ℤ) else e * (ln2L : ℤ) : ℤ) : ℝ) / 2 ^ 40 := by
    split_ifs with h
    · have : (0 : ℝ) ≤ e := by exact_mod_cast h
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hU this
    · have : (e : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonpos_left hL this
  unfold logBound
  push_cast
  rw [add_div, add_div]
  have : ((lg2 M : ℝ) * (ln2U : ℝ)) / 2 ^ 40 = (lg2 M : ℝ) * ((ln2U : ℝ) / 2 ^ 40) := by ring
  rw [this]
  push_cast at he2
  linarith

/-- An upper bound for `2^40 log(X / 2^40)`. -/
@[expose] def lnU (X : ℕ) : ℤ := logBound X (-40)

theorem log_le_lnU {X : ℕ} (hX : 0 < X) :
    Real.log ((X : ℝ) / 2 ^ 40) ≤ (lnU X : ℝ) / 2 ^ 40 := by
  have := log_le_logBound hX (-40)
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at this
  exact this

/-- A running product `M ⋅ 2^e`, multiplied by `Y / 2^40` and renormalized. -/
@[expose] def prodStep (st : ℕ × ℤ) (Y : ℕ) : ℕ × ℤ :=
  let M := Nat.mul st.1 Y
  if Nat.ble (2 ^ 128) M then (cdiv M (2 ^ 64), st.2 - 40 + 64) else (M, st.2 - 40)

theorem prodStep_spec {st : ℕ × ℤ} {Y : ℕ} {P y : ℝ} (hP : P ≤ (st.1 : ℝ) * 2 ^ st.2)
    (hy : y ≤ (Y : ℝ) / 2 ^ 40) (hy0 : 0 ≤ y) :
    P * y ≤ ((prodStep st Y).1 : ℝ) * 2 ^ (prodStep st Y).2 := by
  have h1 : P * y ≤ (st.1 : ℝ) * 2 ^ st.2 * ((Y : ℝ) / 2 ^ 40) :=
    mul_le_mul hP hy hy0 (by positivity)
  have e1 : (st.1 : ℝ) * 2 ^ st.2 * ((Y : ℝ) / 2 ^ 40) =
      ((Nat.mul st.1 Y : ℕ) : ℝ) * 2 ^ (st.2 - 40) := by
    rw [Nat.mul_eq, zpow_sub₀ (by norm_num)]
    push_cast
    ring
  rw [e1] at h1
  by_cases hcase : Nat.ble (2 ^ 128) (Nat.mul st.1 Y) = true
  · simp only [prodStep, hcase, ite_true]
    refine h1.trans ?_
    have h2 := div_le_cdiv (Nat.mul st.1 Y) (2 ^ 64) (by positivity)
    have e2 : (2 : ℝ) ^ (st.2 - 40 + 64) = 2 ^ (st.2 - 40) * 2 ^ 64 := by
      rw [zpow_add₀ (by norm_num)]
      norm_num
    rw [e2]
    push_cast at h2 ⊢
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith [show (0 : ℝ) < 2 ^ (st.2 - 40) by positivity]
  · simp only [prodStep, hcase]
    exact h1

end FixedPoint

/-! ### The Regime 2 certificate: definitions

Grids: `η ∈ [A/1024, B/1024]`, content cells `[k/64, (k+1)/64]`, row cells `[l/64, (l+1)/64]`,
`c = cN / 2^16`, `L = LN / 2^16`. -/

section CertDefs

/-- `W = 2^20 - A²`, so that `1 - η_a² = W / 2^20`. -/
@[expose] def wOf (A : ℕ) : ℕ := Nat.sub 1048576 (Nat.mul A A)

/-- Content cell `k`: `(N, D, S, T)` with `ℓ(m_k) = N / D` and `|ℓ'| = S / T`, where `ℓ` is an
affine upper bound for the scaled content profile on the cell (the line `(C_* + 1) η_b - u`, or the
chord of the hyperbolic branch). `N = 0` signals failure. -/
@[expose] def cellEll (A B k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let W := wOf A
  let a := Nat.sub (Nat.mul 16 k) B
  let b := Nat.sub (Nat.add (Nat.mul 16 k) 16) B
  let ab := Nat.mul a b
  if Nat.blt B (Nat.mul 16 k) && Nat.blt (Nat.mul W (Nat.add a b)) (Nat.mul (Nat.mul 2 B) ab) then
    (Nat.sub (Nat.add (Nat.mul (Nat.mul 1019 B) ab) (Nat.mul (Nat.mul 125 W) (Nat.add a b)))
      (Nat.mul (Nat.add (Nat.mul 4000 k) 2000) ab), Nat.mul 256000 ab, Nat.add ab W, ab)
  else (Nat.sub (Nat.mul 1269 B) (Nat.add (Nat.mul 4000 k) 2000), 256000, 1, 1)

/-- `⌈2^40 |p q' - p' q| / min(p q', p' q)⌉`, an upper bound for `2^40 |log((p'/q')/(p/q))|`. -/
@[expose] def ratErr (p q p' q' : ℕ) : ℕ :=
  let x := Nat.mul p q'
  let y := Nat.mul p' q
  if Nat.ble x y then cdiv (Nat.mul fxOne (Nat.sub y x)) x else cdiv (Nat.mul fxOne (Nat.sub x y)) y

/-- The content state after `k` cells: running product of `Y = m ℓ(m)`, the sum of the slope
bounds, the sum of the ratio errors, the last `Y` as a fraction, and a success flag. -/
structure CState where
  /-- The running content product in mantissa and exponent form. -/
  prod : ℕ × ℤ
  /-- The accumulated fixed-point upper bounds on the content slopes. -/
  kb : ℕ
  /-- The accumulated fixed-point variation between consecutive content values. -/
  tv : ℕ
  /-- The numerator of the last content grid value. -/
  lastN : ℕ
  /-- The denominator of the last content grid value. -/
  lastD : ℕ
  /-- Whether the content numerator was positive at every processed cell. -/
  ok : Bool

/-- One content cell. -/
@[expose] def cstep (A B k : ℕ) (st : CState) : CState :=
  let e := cellEll A B k
  let Nl := e.1
  let Dl := e.2.1
  let N := Nat.mul (Nat.add (Nat.mul 2 k) 1) Nl
  let D := Nat.mul 128 Dl
  { prod := prodStep st.prod (cdiv (Nat.mul fxOne N) D)
    kb := Nat.add st.kb (Nat.add (cdiv (Nat.mul fxOne 128) (Nat.add (Nat.mul 2 k) 1))
      (cdiv (Nat.mul fxOne (Nat.mul e.2.2.1 Dl)) (Nat.mul e.2.2.2 Nl)))
    tv := if k = 0 then st.tv else Nat.add st.tv (ratErr st.lastN st.lastD N D)
    lastN := N
    lastD := D
    ok := st.ok && Nat.blt 0 Nl }

/-- The content state after the cells `0, …, k - 1`. -/
@[expose] def cstate (A B : ℕ) : ℕ → CState
  | 0 => ⟨(1, 0), 0, 0, 1, 1, true⟩
  | k + 1 => cstep A B k (cstate A B k)

/-- `h(x_lo)` at `x_lo = K/64`, as a fraction. -/
@[expose] def hAt (A B K : ℕ) : ℕ × ℕ :=
  let W := wOf A
  let a := Nat.sub (Nat.mul 16 K) B
  if Nat.blt B (Nat.mul 16 K) && Nat.blt W (Nat.mul B a) then
    (Nat.sub (Nat.add (Nat.mul (Nat.mul 1019 B) a) (Nat.mul 250 W)) (Nat.mul (Nat.mul 4000 K) a),
      Nat.mul 256000 a)
  else (Nat.sub (Nat.mul 1269 B) (Nat.mul 4000 K), 256000)

/-- Row grid value `Z_l ≥ max(1, 1/z₀(w_l), 1/(z_M(w_l) L))` in fixed point, `w_l = 16 l / B`. -/
@[expose] def zRow (B cN LN l : ℕ) : ℕ :=
  let c0 := if Nat.ble (Nat.mul 16 l) B then
      cdiv (Nat.mul fxOne (Nat.mul 83165184 B))
        (Nat.sub (Nat.mul 83165184 B) (Nat.mul (Nat.mul 500 cN) (Nat.sub B (Nat.mul 16 l))))
    else fxOne
  let c1 := cdiv (Nat.mul fxOne (Nat.mul 5450313498624 B))
    (Nat.mul (Nat.add (Nat.mul (Nat.mul 1269 B) (Nat.sub 65536 cN)) (Nat.mul
      (Nat.mul 8000 l) cN)) LN)
  max fxOne (max c0 c1)

/-- Whether row cell `l` is kept: `v_l < η_b` and the displacement cap does not exclude it. -/
@[expose] def rowIncl (A B K l : ℕ) : Bool :=
  Nat.blt (Nat.mul 16 l) B &&
    !(Nat.ble B (Nat.add (Nat.mul 16 K) (Nat.mul 16 l)) &&
      Nat.blt (wOf A) (Nat.mul (Nat.mul 16 l) (Nat.sub (Nat.add (Nat.mul 16 K) (Nat.mul 16 l)) B)))

/-- The row product `∏_{l < L'} Z_l Z_{l+1}` over the kept prefix, returning the product and
`L'`. -/
@[expose] def rowProd (A B K cN LN : ℕ) : ℕ → ℕ → ℕ → ℕ × ℤ → ℕ × ℤ × ℕ
  | 0, l, _, st => (st.1, st.2, l)
  | f + 1, l, zl, st =>
    if rowIncl A B K l then
      let z' := zRow B cN LN (l + 1)
      rowProd A B K cN LN f (l + 1) z' (prodStep (prodStep st zl) z')
    else (st.1, st.2, l)

/-- The check of one range `x ∈ [K0/64, K1/64]` with parameters `c = cN/2^16`, `L = LN/2^16`,
given the content state after `K0` cells. -/
@[expose] def rangeCheck (A B K0 K1 cN LN : ℕ) (st : CState) : Bool :=
  let W := wOf A
  -- the content
  let Lc := lnU (cdiv (Nat.mul fxOne 655360000) (Nat.mul 29967 cN))
  let Lpc := logBound st.prod.1 st.prod.2
  let pa := Nat.mul st.lastN 655360000
  let qa := Nat.mul st.lastD (Nat.mul 29967 cN)
  let absA := ratErr 1 1 pa qa
  -- the partial range
  let hp := hAt A B K0
  let Xp := cdiv (Nat.mul fxOne (Nat.mul (Nat.mul K1 hp.1) 655360000))
    (Nat.mul (Nat.mul 64 hp.2) (Nat.mul 29967 cN))
  let lp : ℤ := if Nat.ble Xp fxOne then 0 else max 0 (lnU Xp)
  -- the rows
  let z0 := zRow B cN LN 0
  let rp := rowProd A B K0 cN LN 64 0 z0 (1, 0)
  let Lpr := logBound rp.1 rp.2.1
  let LG0 := lnU z0
  let LL := lnU (Nat.mul LN 16777216)
  let Q : ℤ := (Nat.mul (Nat.mul 769 1024) A : ℕ)
  let X : ℤ := Q * (2 * (Lpc + (K0 : ℤ) * Lc) + 2 * ((K1 : ℤ) - K0) * lp + Lpr) +
    32000 * (W : ℤ) * LL
  let E : ℤ := 12800000 * ((absA : ℤ) + st.tv + lp + 3 * LG0) + 100064 * (st.kb : ℤ)
  st.ok && Nat.ble 1 K0 && Nat.blt K0 K1 && Nat.blt 0 cN && Nat.blt cN 65536 &&
    Nat.ble 65536 LN && Nat.blt 0 hp.1 && Nat.blt 0 A &&
    decide (1280000000000 * X + 128 * Q * E ≤ 0)

end CertDefs

section CertRun

/-- Run over the content cells, checking each range `(K0, K1, cN, LN)` when `k = K0`. -/
@[expose] def runCell (A B : ℕ) : ℕ → ℕ → CState → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | f + 1, k, st, r :: rs =>
    if Nat.beq k r.1 then rangeCheck A B r.1 r.2.1 r.2.2.1 r.2.2.2 st && runCell A B f k st rs
    else runCell A B f (k + 1) (cstep A B k st) (r :: rs)

/-- The ranges chain from `K0 = 1` to `K1 ≥ 64 C_* η_b`. -/
@[expose] def chainOK (B : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | k, [] => Nat.ble (Nat.mul 65216 B) (Nat.mul 256000 k)
  | k, r :: rs => Nat.beq k r.1 && chainOK B r.2.1 rs

/-- The certificate for the `η`-cell `[A/1024, B/1024]`. -/
@[expose] def cellCheck (A B : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  chainOK B 1 rs && runCell A B 400 0 (cstate A B 0) rs

end CertRun

/-! ### Soundness of the content cells -/

section CellSound

/-- The real upper envelope of `g_{t-1}/s` at `u = t/s` on the `η`-cell `[A/1024, B/1024]`:
`C_* η_b - u + bar(μ)(u)` with `bar(μ)(u) = η_b` for `u ≤ η_b`, and `min(η_b, (1 - η_a²)/(u - η_b))`
beyond. -/
noncomputable def hR (A B : ℕ) (u : ℝ) : ℝ :=
  1019 / 250 * ((B : ℝ) / 1024) - u + (if u ≤ (B : ℝ) / 1024 then (B : ℝ) / 1024 else
    min ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / (u - (B : ℝ) / 1024)))

theorem wOf_cast {A : ℕ} (hA : A ≤ 1024) : (wOf A : ℝ) = 1048576 - (A : ℝ) ^ 2 := by
  have h : A * A ≤ 1048576 := (Nat.mul_le_mul hA hA).trans (by norm_num)
  simp only [wOf, Nat.sub_eq, Nat.mul_eq]
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem cellEll_eq (A B k : ℕ) : cellEll A B k =
    if (Nat.blt B (16 * k) && Nat.blt (wOf A * (16 * k - B + (16 * k + 16 - B)))
      (2 * B * ((16 * k - B) * (16 * k + 16 - B)))) = true then
      (1019 * B * ((16 * k - B) * (16 * k + 16 - B)) + 125 * wOf A * (16 * k - B + (16 * k +
        16 - B)) -
        (4000 * k + 2000) * ((16 * k - B) * (16 * k + 16 - B)),
        256000 * ((16 * k - B) * (16 * k + 16 - B)),
        (16 * k - B) * (16 * k + 16 - B) + wOf A, (16 * k - B) * (16 * k + 16 - B))
    else (1269 * B - (4000 * k + 2000), 256000, 1, 1) := rfl

theorem hR_le_affine (A B : ℕ) (u : ℝ) :
    hR A B u ≤ 1269 / 250 * ((B : ℝ) / 1024) - u := by
  unfold hR
  split_ifs
  · linarith
  · have := min_le_left ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / (u - (B : ℝ) / 1024))
    linarith

theorem hR_le_hyp (A B : ℕ) {u : ℝ} (hu : (B : ℝ) / 1024 < u) :
    hR A B u ≤ 1019 / 250 * ((B : ℝ) / 1024) - u +
      (wOf A : ℝ) / 1048576 / (u - (B : ℝ) / 1024) := by
  unfold hR
  rw [ite_eq_right (not_le.2 hu)]
  have := min_le_right ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / (u - (B : ℝ) / 1024))
  linarith

theorem hR_anti (A B : ℕ) {u v : ℝ} (huv : u ≤ v) : hR A B v ≤ hR A B u := by
  have hmono : ∀ x y : ℝ, x ≤ y →
      (if y ≤ (B : ℝ) / 1024 then (B : ℝ) / 1024 else
        min ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / (y - (B : ℝ) / 1024))) ≤
      (if x ≤ (B : ℝ) / 1024 then (B : ℝ) / 1024 else
        min ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / (x - (B : ℝ) / 1024))) := by
    intro x y hxy
    have hW : (0 : ℝ) ≤ (wOf A : ℝ) / 1048576 := by positivity
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · exact min_le_left _ _
    · refine min_le_min le_rfl (div_le_div_of_nonneg_left hW (by linarith) (by linarith))
  unfold hR
  linarith [hmono u v huv]

/-- **Content cell envelope**: on the cell `[k/64, (k+1)/64]`, `h ≤ N/D - (S/T)(u - m_k)`. -/
theorem cellEll_spec {A B k : ℕ} (hA : A ≤ 1024) (hpos : 0 < (cellEll A B k).1) {u : ℝ}
    (hu1 : (k : ℝ) / 64 ≤ u) (hu2 : u ≤ ((k : ℝ) + 1) / 64) :
    0 < (cellEll A B k).2.1 ∧ 0 < (cellEll A B k).2.2.2 ∧
    hR A B u ≤ ((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1 -
      ((cellEll A B k).2.2.1 : ℝ) / (cellEll A B k).2.2.2 * (u - (2 * (k : ℝ) + 1) / 128) := by
  have hW := wOf_cast hA
  have hW0 : (0 : ℝ) ≤ wOf A := Nat.cast_nonneg _
  rw [cellEll_eq] at hpos ⊢
  by_cases hc : (Nat.blt B (16 * k) && Nat.blt (wOf A * (16 * k - B + (16 * k + 16 - B)))
      (2 * B * ((16 * k - B) * (16 * k + 16 - B)))) = true
  · rw [ite_eq_left hc] at hpos ⊢
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨hBk, -⟩ := hc
    set a := 16 * k - B with ha
    set b := 16 * k + 16 - B with hb
    have ha' : (a : ℝ) = 16 * k - B := by rw [ha, Nat.cast_sub hBk.le]; push_cast; ring
    have hb' : (b : ℝ) = 16 * k + 16 - B := by
      rw [hb, Nat.cast_sub (by omega)]; push_cast; ring
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hab0 : 0 < a * b := Nat.mul_pos ha0 hb0
    refine ⟨by positivity, hab0, ?_⟩
    have hsub : (4000 * k + 2000) * (a * b) < 1019 * B * (a * b) + 125 * wOf A * (a + b) := by
      omega
    rw [Nat.cast_sub hsub.le]
    push_cast
    have hBk' : (B : ℝ) < 16 * k := by exact_mod_cast hBk
    have hu0 : (B : ℝ) / 1024 < u := by
      have : (B : ℝ) / 1024 < (k : ℝ) / 64 := by
        rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
      linarith
    refine (hR_le_hyp A B hu0).trans ?_
    set X := u - (B : ℝ) / 1024 with hX
    have hX0 : 0 < X := by linarith
    have hXa : (a : ℝ) ≤ 1024 * X := by rw [ha', hX]; linarith
    have hXb : 1024 * X ≤ (b : ℝ) := by rw [hb', hX]; linarith
    have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
    have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
    -- reduce to the chord inequality for `1/X`
    have hkey : (wOf A : ℝ) / 1048576 / X ≤
        (wOf A : ℝ) * ((a : ℝ) + b - 1024 * X) / (1024 * ((a : ℝ) * b)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (a : ℝ) * b ≤ 1024 * X * ((a : ℝ) + b - 1024 * X) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hXa) (sub_nonneg.2 hXb)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (wOf A : ℝ) * 1024)
      calc (wOf A : ℝ) * (1024 * ((a : ℝ) * b)) = (wOf A : ℝ) * 1024 * ((a : ℝ) * b) := by ring
        _ ≤ (wOf A : ℝ) * 1024 * (1024 * X * ((a : ℝ) + b - 1024 * X)) := h2
        _ = (wOf A : ℝ) * ((a : ℝ) + b - 1024 * X) * (1048576 * X) := by ring
    have hm : (2 * (k : ℝ) + 1) / 128 = (B : ℝ) / 1024 + ((a : ℝ) + b) / 2048 := by
      rw [ha', hb']; ring
    have hab : (a : ℝ) * b ≠ 0 := by positivity
    have e : ((1019 * (B : ℝ) * (a * b) + 125 * (wOf A : ℝ) * (a + b) - (4000 * k + 2000) * (a *
      b)) /
        (256000 * (a * b)) - ((a : ℝ) * b + wOf A) / (a * b) * (u - (2 * (k : ℝ) + 1) / 128)) -
        (1019 / 250 * ((B : ℝ) / 1024) - u) =
        (wOf A : ℝ) * ((a : ℝ) + b - 1024 * X) / (1024 * ((a : ℝ) * b)) := by
      rw [hm, hX]
      field_simp
      rw [ha', hb']
      ring
    linarith
  · rw [ite_eq_right hc] at hpos ⊢
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hsub : 4000 * k + 2000 < 1269 * B := by omega
    rw [Nat.cast_sub hsub.le]
    push_cast
    have := hR_le_affine A B u
    have e : ((1269 * (B : ℝ) - (4000 * k + 2000)) / 256000 - 1 / 1 * (u - (2 * (k : ℝ) +
      1) / 128)) =
        1269 / 250 * ((B : ℝ) / 1024) - u := by ring
    linarith

/-- The tangent line of `log(u (L - S(u - m)))` at `u = m`. -/
theorem log_tangent {m Lm S u : ℝ} (hm : 0 < m) (hL : 0 < Lm) (hu : 0 < u)
    (hl : 0 < Lm - S * (u - m)) :
    Real.log (u * (Lm - S * (u - m))) ≤ Real.log (m * Lm) + (1 / m - S / Lm) * (u - m) := by
  rw [Real.log_mul hu.ne' hl.ne', Real.log_mul hm.ne' hL.ne']
  have h1 : Real.log u - Real.log m ≤ u / m - 1 := by
    rw [← Real.log_div hu.ne' hm.ne']; exact Real.log_le_sub_one_of_pos (div_pos hu hm)
  have h2 : Real.log (Lm - S * (u - m)) - Real.log Lm ≤ (Lm - S * (u - m)) / Lm - 1 := by
    rw [← Real.log_div hl.ne' hL.ne']; exact Real.log_le_sub_one_of_pos (div_pos hl hL)
  have e1 : u / m - 1 = 1 / m * (u - m) := by field_simp
  have e2 : (Lm - S * (u - m)) / Lm - 1 = -(S / Lm) * (u - m) := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

end CellSound

/-! ### Soundness of the content state -/

section CStateSound

/-- `Y_k = m_k ℓ(m_k)` for content cell `k`. -/
noncomputable def Ycell (A B k : ℕ) : ℝ :=
  (((2 * k + 1) * (cellEll A B k).1 : ℕ) : ℝ) / ((128 * (cellEll A B k).2.1 : ℕ) : ℝ)

/-- The slope bound `1/m_k + S/ℓ(m_k)`. -/
noncomputable def KbCell (A B k : ℕ) : ℝ :=
  128 / (2 * (k : ℝ) + 1) + ((cellEll A B k).2.2.1 : ℝ) * (cellEll A B k).2.1 /
    (((cellEll A B k).2.2.2 : ℝ) * (cellEll A B k).1)

theorem ratErr_spec {p q p' q' : ℕ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    |Real.log ((p' : ℝ) / q') - Real.log ((p : ℝ) / q)| ≤ (ratErr p q p' q' : ℝ) / 2 ^ 40 := by
  have hx : 0 < p * q' := Nat.mul_pos hp hq'
  have hy : 0 < p' * q := Nat.mul_pos hp' hq
  have hx' : (0 : ℝ) < (p : ℝ) * q' := by exact_mod_cast hx
  have hy' : (0 : ℝ) < (p' : ℝ) * q := by exact_mod_cast hy
  have e : Real.log ((p' : ℝ) / q') - Real.log ((p : ℝ) / q) =
      Real.log (((p' : ℝ) * q) / ((p : ℝ) * q')) := by
    rw [Real.log_div hy'.ne' hx'.ne', Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [e]
  unfold ratErr
  simp only [Nat.mul_eq, Nat.sub_eq]
  by_cases hc : Nat.ble (p * q') (p' * q) = true
  · rw [ite_eq_left hc]
    have hle : p * q' ≤ p' * q := Nat.le_of_ble_eq_true hc
    have h1 : (1 : ℝ) ≤ ((p' : ℝ) * q) / ((p : ℝ) * q') := by
      rw [one_le_div hx']; exact_mod_cast hle
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have h2 := div_le_cdiv (fxOne * (p' * q - p * q')) (p * q') hx
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)]
    have e2 : ((fxOne * (p' * q - p * q') : ℕ) : ℝ) = 2 ^ 40 * ((p' : ℝ) * q - p * q') := by
      rw [Nat.cast_mul, Nat.cast_sub hle, fxOne_eq]; push_cast; ring
    rw [e2] at h2
    have e3 : ((p' : ℝ) * q) / ((p : ℝ) * q') - 1 = ((p' : ℝ) * q - p * q') / ((p : ℝ) * q') := by
      field_simp
    rw [e3]
    push_cast at h2 ⊢
    have : 2 ^ 40 * ((p' : ℝ) * q - p * q') / ((p : ℝ) * q') =
        ((p' : ℝ) * q - p * q') / ((p : ℝ) * q') * 2 ^ 40 := by ring
    linarith
  · rw [ite_eq_right hc]
    have hle : p' * q < p * q' := by
      by_contra h
      exact hc (Nat.ble_eq_true_of_le (not_lt.1 h))
    have h1 : ((p' : ℝ) * q) / ((p : ℝ) * q') < 1 := by
      rw [div_lt_one hx']; exact_mod_cast hle
    rw [abs_of_neg (Real.log_neg (by positivity) h1), ← Real.log_inv, inv_div]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have h2 := div_le_cdiv (fxOne * (p * q' - p' * q)) (p' * q) hy
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)]
    have e2 : ((fxOne * (p * q' - p' * q) : ℕ) : ℝ) = 2 ^ 40 * ((p : ℝ) * q' - p' * q) := by
      rw [Nat.cast_mul, Nat.cast_sub hle.le, fxOne_eq]; push_cast; ring
    rw [e2] at h2
    have e3 : ((p : ℝ) * q') / ((p' : ℝ) * q) - 1 = ((p : ℝ) * q' - p' * q) / ((p' : ℝ) * q) := by
      field_simp
    rw [e3]
    push_cast at h2 ⊢
    have : 2 ^ 40 * ((p : ℝ) * q' - p' * q) / ((p' : ℝ) * q) =
        ((p : ℝ) * q' - p' * q) / ((p' : ℝ) * q) * 2 ^ 40 := by ring
    linarith

theorem cstate_ok_of_succ {A B K : ℕ} (h : (cstate A B (K + 1)).ok = true) :
    (cstate A B K).ok = true ∧ 0 < (cellEll A B K).1 := by
  simp only [cstate, cstep, Bool.and_eq_true, Nat.blt_eq] at h
  exact h

/-- **Invariants of the content state.** -/
theorem cstate_spec {A : ℕ} (hA : A ≤ 1024) (B : ℕ) : ∀ K : ℕ, (cstate A B K).ok = true →
    (∀ k < K, 0 < (cellEll A B k).1) ∧
    (∏ k ∈ range K, Ycell A B k) ≤ ((cstate A B K).prod.1 : ℝ) * 2 ^ (cstate A B K).prod.2 ∧
    (∑ k ∈ range K, KbCell A B k) ≤ ((cstate A B K).kb : ℝ) / 2 ^ 40 ∧
    (∑ k ∈ range (K - 1), |Real.log (Ycell A B (k + 1)) - Real.log (Ycell A B k)|) ≤
      ((cstate A B K).tv : ℝ) / 2 ^ 40 ∧
    (1 ≤ K → ((cstate A B K).lastN : ℝ) / (cstate A B K).lastD = Ycell A B (K - 1) ∧
      0 < (cstate A B K).lastN ∧ 0 < (cstate A B K).lastD) := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero _), ?_, ?_, ?_, fun h => absurd h (by omega)⟩
    · simp [cstate]
    · simp [cstate]
    · simp [cstate]
  | succ K ih =>
    intro hok
    obtain ⟨hok', hNl⟩ := cstate_ok_of_succ hok
    obtain ⟨hall, hprod, hkb, htv, hlast⟩ := ih hok'
    have hsp := cellEll_spec (A := A) (B := B) (k := K) (u := (K : ℝ) / 64) hA hNl le_rfl
      (by linarith [show (0:ℝ) ≤ 1/64 by norm_num])
    obtain ⟨hDl, hSd, -⟩ := hsp
    set st := cstate A B K with hst
    have hstep : cstate A B (K + 1) = cstep A B K st := rfl
    rw [hstep]
    set Nl := (cellEll A B K).1 with hNldef
    set Dl := (cellEll A B K).2.1 with hDldef
    set Sn := (cellEll A B K).2.2.1 with hSndef
    set Sd := (cellEll A B K).2.2.2 with hSddef
    have hN : 0 < (2 * K + 1) * Nl := Nat.mul_pos (by omega) hNl
    have hD : 0 < 128 * Dl := Nat.mul_pos (by norm_num) hDl
    have hY : Ycell A B K = (((2 * K + 1) * Nl : ℕ) : ℝ) / ((128 * Dl : ℕ) : ℝ) := rfl
    have hY0 : 0 ≤ Ycell A B K := by rw [hY]; positivity
    refine ⟨fun k hk => ?_, ?_, ?_, ?_, fun _ => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact hall k h
      · rw [h]; exact hNl
    · rw [prod_range_succ]
      have hpdef : (cstep A B K st).prod =
          prodStep st.prod (cdiv (fxOne * ((2 * K + 1) * Nl)) (128 * Dl)) := rfl
      rw [hpdef]
      refine prodStep_spec hprod ?_ hY0
      have h := div_le_cdiv (fxOne * ((2 * K + 1) * Nl)) (128 * Dl) hD
      rw [hY, le_div_iff₀ (by positivity)]
      have e : ((fxOne * ((2 * K + 1) * Nl) : ℕ) : ℝ) = 2 ^ 40 * (((2 * K + 1) * Nl : ℕ) : ℝ) := by
        rw [Nat.cast_mul, fxOne_eq]
      rw [e] at h
      have : (((2 * K + 1) * Nl : ℕ) : ℝ) / ((128 * Dl : ℕ) : ℝ) * 2 ^ 40 =
          2 ^ 40 * (((2 * K + 1) * Nl : ℕ) : ℝ) / ((128 * Dl : ℕ) : ℝ) := by ring
      rw [this]
      exact h
    · rw [sum_range_succ]
      have h1 := div_le_cdiv (fxOne * 128) (2 * K + 1) (by omega)
      have h2 := div_le_cdiv (fxOne * (Sn * Dl)) (Sd * Nl) (Nat.mul_pos hSd hNl)
      have e1 : ((fxOne * 128 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ) =
          2 ^ 40 * (128 / (2 * (K : ℝ) + 1)) := by
        push_cast; rw [fxOne_eq]; ring
      have e2 : ((fxOne * (Sn * Dl) : ℕ) : ℝ) / ((Sd * Nl : ℕ) : ℝ) =
          2 ^ 40 * ((Sn : ℝ) * Dl / ((Sd : ℝ) * Nl)) := by
        push_cast; rw [fxOne_eq]; ring
      rw [e1] at h1
      rw [e2] at h2
      have hkbdef : (cstep A B K st).kb = st.kb + (cdiv (fxOne * 128) (2 * K + 1) +
          cdiv (fxOne * (Sn * Dl)) (Sd * Nl)) := rfl
      rw [hkbdef]
      have hKb : KbCell A B K = 128 / (2 * (K : ℝ) + 1) + (Sn : ℝ) * Dl / ((Sd : ℝ) * Nl) := rfl
      rw [hKb]
      push_cast
      rw [add_div, add_div]
      have h1' : 128 / (2 * (K : ℝ) + 1) ≤ ((cdiv (fxOne * 128) (2 * K + 1) : ℕ) : ℝ) / 2 ^ 40 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2' : (Sn : ℝ) * Dl / ((Sd : ℝ) * Nl) ≤
          ((cdiv (fxOne * (Sn * Dl)) (Sd * Nl) : ℕ) : ℝ) / 2 ^ 40 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · rcases Nat.eq_zero_or_pos K with hK0 | hK0
      · subst hK0
        simp only [Nat.sub_self, range_zero, sum_empty]
        exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      · have hK : K + 1 - 1 = (K - 1) + 1 := by omega
        rw [hK, sum_range_succ, Nat.sub_add_cancel hK0]
        obtain ⟨hlY, hlN, hlD⟩ := hlast hK0
        have htvdef : (cstep A B K st).tv = st.tv +
            ratErr st.lastN st.lastD ((2 * K + 1) * Nl) (128 * Dl) := by
          change (if K = 0 then st.tv else st.tv + ratErr st.lastN st.lastD ((2 * K + 1) * Nl)
            (128 * Dl)) = _
          rw [ite_eq_right (by omega)]
        rw [htvdef]
        push_cast
        have hr := ratErr_spec hlN hlD hN hD
        rw [hY, ← hlY, add_div]
        linarith
    · refine ⟨rfl, hN, hD⟩

end CStateSound

/-! ### The content side of a range -/

section ContentSide

theorem Ycell_eq (A B k : ℕ) : Ycell A B k =
    (2 * (k : ℝ) + 1) / 128 * (((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1) := by
  unfold Ycell
  push_cast
  ring

theorem Ycell_pos {A B k : ℕ} (hA : A ≤ 1024) (h : 0 < (cellEll A B k).1) : 0 < Ycell A B k := by
  have hD := (cellEll_spec (A := A) (B := B) (k := k) (u := (k : ℝ) / 64) hA h le_rfl
    (by linarith [show (0:ℝ) ≤ 1/64 by norm_num])).1
  rw [Ycell_eq]
  have : (0 : ℝ) < (cellEll A B k).1 := by exact_mod_cast h
  have : (0 : ℝ) < (cellEll A B k).2.1 := by exact_mod_cast hD
  positivity

/-- **The content prefix** `∑_{t ≤ ⌊K₀ s/64⌋} log(ψ_t / T c)` against the cells. -/
theorem content_prefix_le {A B K0 : ℕ} (hA : A ≤ 1024) (hK0 : 1 ≤ K0)
    (hok : ∀ k < K0, 0 < (cellEll A B k).1) {s : ℝ} (hs : 0 < s) {Tc : ℝ} (hTc : 0 < Tc)
    (ψ : ℕ → ℝ)
    (hψ : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (K0 : ℝ) / 64 * s →
      0 < ψ t ∧ ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s)) :
    ∑ t ∈ Ioc 0 ⌊(K0 : ℝ) / 64 * s⌋₊, Real.log (ψ t / Tc) ≤
      s * ∑ k ∈ range K0, (1 / 64 : ℝ) * Real.log (Ycell A B k / Tc) +
      (|Real.log (Ycell A B (K0 - 1) / Tc)| +
        ∑ k ∈ range (K0 - 1), |Real.log (Ycell A B (k + 1) / Tc) - Real.log (Ycell A B k / Tc)| +
        ∑ k ∈ range K0, KbCell A B k * ((1 / 64 : ℝ) + 1 / s) / 2) := by
  obtain ⟨K, rfl⟩ : ∃ K, K0 = K + 1 := ⟨K0 - 1, by omega⟩
  have hu0 : (fun k : ℕ => (k : ℝ) / 64) 0 = 0 := by simp
  have hmono : Monotone (fun k : ℕ => (k : ℝ) / 64) := fun a b hab => by
    simp only
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)
  set κ : ℕ → ℝ := fun k => 128 / (2 * (k : ℝ) + 1) -
    ((cellEll A B k).2.2.1 : ℝ) / (cellEll A B k).2.2.2 /
      (((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1) with hκ
  have h := sum_cells_le hs (fun k : ℕ => (k : ℝ) / 64) hu0 hmono K (fun t => Real.log (ψ t / Tc))
    (fun k => Real.log (Ycell A B k / Tc)) κ (KbCell A B) ?_ ?_
  · have e1 : ((K + 1 : ℕ) : ℝ) / 64 = (fun k : ℕ => (k : ℝ) / 64) (K + 1) := rfl
    rw [e1]
    refine h.trans (le_of_eq ?_)
    have hw : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) / 64 - (k : ℝ) / 64) = 1 / 64 := fun k => by
      push_cast; ring
    simp only [hw, Nat.add_sub_cancel]
  · intro k hk
    have hk' : k < K + 1 := mem_range.1 hk
    have hN := hok k hk'
    have hD := (cellEll_spec (A := A) (B := B) (k := k) (u := (k : ℝ) / 64) hA hN le_rfl
      (by linarith [show (0:ℝ) ≤ 1/64 by norm_num])).1
    have hSd := (cellEll_spec (A := A) (B := B) (k := k) (u := (k : ℝ) / 64) hA hN le_rfl
      (by linarith [show (0:ℝ) ≤ 1/64 by norm_num])).2.1
    have hN' : (0 : ℝ) < (cellEll A B k).1 := by exact_mod_cast hN
    have hD' : (0 : ℝ) < (cellEll A B k).2.1 := by exact_mod_cast hD
    have hSd' : (0 : ℝ) < (cellEll A B k).2.2.2 := by exact_mod_cast hSd
    have hx : 0 ≤ ((cellEll A B k).2.2.1 : ℝ) / (cellEll A B k).2.2.2 /
        (((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1) := by positivity
    have hm : (0 : ℝ) < 128 / (2 * (k : ℝ) + 1) := by positivity
    simp only [hκ, KbCell]
    have e : ((cellEll A B k).2.2.1 : ℝ) / (cellEll A B k).2.2.2 /
        (((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1) =
        ((cellEll A B k).2.2.1 : ℝ) * (cellEll A B k).2.1 /
          (((cellEll A B k).2.2.2 : ℝ) * (cellEll A B k).1) := by
      field_simp
    rw [← e]
    rw [abs_le]
    constructor <;> linarith
  · intro k hk t ht
    have hk' : k < K + 1 := mem_range.1 hk
    have hN := hok k hk'
    rw [mem_Ioc] at ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / 64 * s := by positivity
    have ht1 : (k : ℝ) / 64 * s < t := (Nat.floor_lt hk0).1 ht.1
    have ht2 : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 64 * s :=
      (Nat.le_floor_iff (by positivity)).1 ht.2
    have htpos : (0 : ℝ) < t := lt_of_le_of_lt hk0 ht1
    have ht1' : 1 ≤ t := by exact_mod_cast htpos
    have htK : (t : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / 64 * s := by
      refine ht2.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk') (by norm_num)
    obtain ⟨hψ0, hψ1⟩ := hψ t ht1' htK
    set u := (t : ℝ) / s with hu
    have hu0' : 0 < u := div_pos htpos hs
    have hu1 : (k : ℝ) / 64 ≤ u := by rw [hu, le_div_iff₀ hs]; linarith
    have hu2 : u ≤ ((k : ℝ) + 1) / 64 := by
      rw [hu, div_le_iff₀ hs]; push_cast at ht2; linarith
    obtain ⟨hD, hSd, hell⟩ := cellEll_spec hA hN hu1 hu2
    have hN' : (0 : ℝ) < (cellEll A B k).1 := by exact_mod_cast hN
    have hD' : (0 : ℝ) < (cellEll A B k).2.1 := by exact_mod_cast hD
    set Lm := ((cellEll A B k).1 : ℝ) / (cellEll A B k).2.1 with hLm
    set S := ((cellEll A B k).2.2.1 : ℝ) / (cellEll A B k).2.2.2 with hS
    set m := (2 * (k : ℝ) + 1) / 128 with hmdef
    have hLm0 : 0 < Lm := div_pos hN' hD'
    have hm0 : 0 < m := by positivity
    have hpos : 0 < u * hR A B u := lt_of_lt_of_le hψ0 hψ1
    have hhR : 0 < hR A B u := pos_of_mul_pos_right hpos hu0'.le
    have hl : 0 < Lm - S * (u - m) := lt_of_lt_of_le hhR hell
    have h1 : ψ t ≤ u * (Lm - S * (u - m)) :=
      hψ1.trans (mul_le_mul_of_nonneg_left hell hu0'.le)
    have h2 := log_tangent hm0 hLm0 hu0' hl
    have h3 : Real.log (ψ t) ≤ Real.log (u * (Lm - S * (u - m))) :=
      Real.log_le_log hψ0 h1
    have hY : Ycell A B k = m * Lm := Ycell_eq A B k
    have hmid : ((k : ℝ) / 64 + ((k + 1 : ℕ) : ℝ) / 64) / 2 = m := by
      rw [hmdef]; push_cast; ring
    rw [hmid, Real.log_div hψ0.ne' hTc.ne', hY, Real.log_div (by positivity) hTc.ne']
    have e2 : 1 / m = 128 / (2 * (k : ℝ) + 1) := by rw [hmdef]; field_simp
    have hκk : κ k = 1 / m - S / Lm := by rw [hκ, e2]
    rw [hκk]
    linarith

end ContentSide

/-! ### The row side of a range -/

section RowSide

/-- `max(1, 1/z₀(w), 1/(z_M(w) L))`. -/
noncomputable def Zr (c L w : ℝ) : ℝ := max 1 (max (z0R c w)⁻¹ ((zMR c w * L)⁻¹))

theorem Zr_pos (c L w : ℝ) : 0 < Zr c L w := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem FR_eq_log_Zr (c L w : ℝ) : FR c L w = Real.log (Zr c L w) := by
  simp only [FR, Zr]

theorem zRow_eq (B cN LN l : ℕ) : zRow B cN LN l = max fxOne (max
    (if Nat.ble (16 * l) B = true then
      cdiv (fxOne * (83165184 * B)) (83165184 * B - 500 * cN * (B - 16 * l)) else fxOne)
    (cdiv (fxOne * (5450313498624 * B)) ((1269 * B * (65536 - cN) + 8000 * l * cN) * LN))) := rfl

theorem zRow_spec {B cN LN l : ℕ} (hB : 0 < B) (hc0 : 0 < cN) (hc1 : cN < 65536)
    (hL : 65536 ≤ LN) :
    Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * (l : ℝ) / B) ≤
      (zRow B cN LN l : ℝ) / 2 ^ 40 := by
  set c := (cN : ℝ) / 65536 with hc
  set L := (LN : ℝ) / 65536 with hLdef
  set w := 16 * (l : ℝ) / B with hw
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hcN : (0 : ℝ) < cN := by exact_mod_cast hc0
  have hcN1 : (cN : ℝ) < 65536 := by exact_mod_cast hc1
  have hL' : (65536 : ℝ) ≤ LN := by exact_mod_cast hL
  have hw0 : 0 ≤ w := by positivity
  have hcc0 : 0 ≤ c := by positivity
  have hcc1 : c < 1 := by rw [hc, div_lt_one (by norm_num)]; exact hcN1
  have hz0 := z0R_pos hcc0 hcc1 hw0
  have hzM := zMR_pos hcc0 hcc1 hw0
  have hone : (1 : ℝ) ≤ (fxOne : ℝ) / 2 ^ 40 := by rw [fxOne_eq]; norm_num
  -- the second candidate
  have hc1b : (zMR c w * L)⁻¹ ≤ ((cdiv (fxOne * (5450313498624 * B))
      ((1269 * B * (65536 - cN) + 8000 * l * cN) * LN) : ℕ) : ℝ) / 2 ^ 40 := by
    have hden : 0 < (1269 * B * (65536 - cN) + 8000 * l * cN) * LN := by
      have : 0 < 1269 * B * (65536 - cN) := by
        have : 0 < 65536 - cN := by omega
        positivity
      have : 0 < LN := by omega
      positivity
    have h := div_le_cdiv (fxOne * (5450313498624 * B)) _ hden
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h
    have hden' : (0 : ℝ) <
        (1269 * (B : ℝ) * (65536 - (cN : ℝ)) + 8000 * (l : ℝ) * cN) * LN := by
      have hcast : (0 : ℝ) < ((1269 * B * (65536 - cN) + 8000 * l * cN) * LN : ℕ) :=
        Nat.cast_pos.mpr hden
      push_cast [Nat.cast_sub hc1.le] at hcast
      exact hcast
    have hLpos : 0 < L := by rw [hLdef]; positivity
    push_cast [Nat.cast_sub hc1.le]
    rw [fxOne_eq]
    field_simp [hzM.ne', hLpos.ne', hden'.ne']
    simp only [zMR, hc, hLdef, hw]
    field_simp [hB'.ne']
    ring
  -- the first candidate
  have hc0b : (z0R c w)⁻¹ ≤ ((if Nat.ble (16 * l) B = true then
      cdiv (fxOne * (83165184 * B)) (83165184 * B - 500 * cN * (B - 16 * l)) else fxOne : ℕ) : ℝ) /
        2 ^ 40 := by
    split_ifs with hl
    · have hl' := Nat.le_of_ble_eq_true hl
      have hlt : 500 * cN * (B - 16 * l) < 83165184 * B := by
        have : 500 * cN * (B - 16 * l) ≤ 500 * cN * B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have : 500 * cN * B < 83165184 * B := Nat.mul_lt_mul_of_pos_right (by omega) hB
        omega
      have hden : 0 < 83165184 * B - 500 * cN * (B - 16 * l) := by omega
      have h := div_le_cdiv (fxOne * (83165184 * B)) _ hden
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h
      push_cast [Nat.cast_sub hlt.le, Nat.cast_sub hl']
      rw [fxOne_eq]
      simp only [z0R, hc, hw]
      field_simp
      ring
    · have hl' : (B : ℝ) < 16 * l := by
        have : ¬ 16 * l ≤ B := fun h => hl (Nat.ble_eq_true_of_le h)
        exact_mod_cast not_le.1 this
      have hw1 : 1 < w := by rw [hw, one_lt_div hB']; exact hl'
      have : 1 ≤ z0R c w := by
        unfold z0R
        have : 2 * c * (1 - w) / (1269 / 250) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by norm_num)
        linarith
      exact (inv_le_one_of_one_le₀ this).trans hone
  rw [zRow_eq, Nat.cast_max, Nat.cast_max, ← max_div_div_right (by positivity),
    ← max_div_div_right (by positivity)]
  exact max_le_max hone (max_le_max hc0b hc1b)

/-- `F` is convex: the chord bound between `w₁, w₂ ≥ 0`. -/
theorem FR_chord {c L : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hL : 0 < L) {w₁ w₂ θ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    FR c L ((1 - θ) * w₁ + θ * w₂) ≤ (1 - θ) * FR c L w₁ + θ * FR c L w₂ := by
  set R := (1 - θ) * FR c L w₁ + θ * FR c L w₂ with hR
  have hF1 := FR_nonneg c L w₁
  have hF2 := FR_nonneg c L w₂
  have hR0 : 0 ≤ R := by positivity
  -- a piece `-log z` with `z` affine and positive lies below the chord
  have piece : ∀ z : ℝ → ℝ, (∀ w, z w = z 0 + (z 1 - z 0) * w) → 0 < z w₁ → 0 < z w₂ →
      -Real.log (z w₁) ≤ FR c L w₁ → -Real.log (z w₂) ≤ FR c L w₂ →
      -Real.log (z ((1 - θ) * w₁ + θ * w₂)) ≤ R := by
    intro z hz h1 h2 hb1 hb2
    have e : z ((1 - θ) * w₁ + θ * w₂) = (1 - θ) * z w₁ + θ * z w₂ := by
      rw [hz, hz w₁, hz w₂]; ring
    have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2)
      (sub_nonneg.2 hθ1) hθ0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left hb2 hθ0]
  have hw : 0 ≤ (1 - θ) * w₁ + θ * w₂ := by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have hz0 : ∀ w, z0R c w = z0R c 0 + (z0R c 1 - z0R c 0) * w := fun w => by
    unfold z0R; ring
  have hzM : ∀ w, zMR c w * L = zMR c 0 * L + (zMR c 1 * L - zMR c 0 * L) * w := fun w => by
    unfold zMR; ring
  have hb0 : ∀ w, 0 ≤ w → -Real.log (z0R c w) ≤ FR c L w := fun w hw => by
    rw [FR_eq_log_Zr, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 (z0R_pos hc0 hc1 hw)) ((le_max_left _ _).trans
      (le_max_right _ _))
  have hbM : ∀ w, 0 ≤ w → -Real.log (zMR c w * L) ≤ FR c L w := fun w hw => by
    rw [FR_eq_log_Zr, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 (mul_pos (zMR_pos hc0 hc1 hw) hL))
      ((le_max_right _ _).trans (le_max_right _ _))
  have p0 := piece (z0R c) hz0 (z0R_pos hc0 hc1 hw₁) (z0R_pos hc0 hc1 hw₂) (hb0 w₁ hw₁) (hb0 w₂ hw₂)
  have pM := piece (fun w => zMR c w * L) hzM (mul_pos (zMR_pos hc0 hc1 hw₁) hL)
    (mul_pos (zMR_pos hc0 hc1 hw₂) hL) (hbM w₁ hw₁) (hbM w₂ hw₂)
  rw [FR_eq_log_Zr]
  have hZ : Zr c L ((1 - θ) * w₁ + θ * w₂) ≤ Real.exp R := by
    unfold Zr
    refine max_le (by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 hR0) (max_le ?_ ?_)
    · rw [← Real.exp_log (inv_pos.2 (z0R_pos hc0 hc1 hw)), Real.exp_le_exp, Real.log_inv]
      exact p0
    · rw [← Real.exp_log (inv_pos.2 (mul_pos (zMR_pos hc0 hc1 hw) hL)), Real.exp_le_exp,
        Real.log_inv]
      exact pM
  have hZ0 : 0 < Zr c L ((1 - θ) * w₁ + θ * w₂) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc Real.log (Zr c L ((1 - θ) * w₁ + θ * w₂)) ≤ Real.log (Real.exp R) := Real.log_le_log hZ0 hZ
    _ = R := Real.log_exp R


theorem rowIncl_eq (A B K l : ℕ) : rowIncl A B K l =
    (Nat.blt (16 * l) B && !(Nat.ble B (16 * K + 16 * l) &&
      Nat.blt (wOf A) (16 * l * (16 * K + 16 * l - B)))) := rfl

theorem rowIncl_iff (A B K l : ℕ) : rowIncl A B K l = true ↔
    (16 * l < B ∧ ¬(B ≤ 16 * K + 16 * l ∧ wOf A < 16 * l * (16 * K + 16 * l - B))) := by
  rw [rowIncl_eq, ← Nat.blt_eq, ← Nat.ble_eq, ← Nat.blt_eq]
  cases Nat.blt (16 * l) B <;> cases Nat.ble B (16 * K + 16 * l) <;>
    cases Nat.blt (wOf A) (16 * l * (16 * K + 16 * l - B)) <;> simp

theorem rowIncl_false_iff (A B K l : ℕ) : rowIncl A B K l = false ↔
    (B ≤ 16 * l ∨ (B ≤ 16 * K + 16 * l ∧ wOf A < 16 * l * (16 * K + 16 * l - B))) := by
  rw [← Bool.not_eq_true, rowIncl_iff]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨h'.1, fun h2 => absurd h2.2 (not_lt.2 (h'.2 h2.1))⟩
  · rintro (h | h) ⟨h1, h2⟩
    · omega
    · exact h2 h

theorem lt_of_rowIncl {A B K l : ℕ} (h : rowIncl A B K l = true) : 16 * l < B :=
  ((rowIncl_iff A B K l).1 h).1

theorem rowIncl_false_mono {A B K l l' : ℕ} (h : rowIncl A B K l = false) (hll : l ≤ l') :
    rowIncl A B K l' = false := by
  rw [rowIncl_false_iff] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · left; omega
  · right
    refine ⟨by omega, lt_of_lt_of_le h2 ?_⟩
    exact Nat.mul_le_mul (by omega) (by omega)

/-- An excluded row cell contains no row `i < D`. -/
theorem not_lt_of_rowIncl_false {A B K0 l : ℕ} (h : rowIncl A B K0 l = false)
    {s : ℝ} (hs : 0 < s) {r : ℕ} (hr : (K0 : ℝ) / 64 * s ≤ r) {D : ℕ}
    (hD : ∀ i < D, (i : ℝ) < (B : ℝ) / 1024 * s ∧
      ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ (wOf A : ℝ) / 1048576 * s ^ 2)
    {i : ℕ} (hi : (l : ℝ) / 64 * s < i) : ¬ i < D := by
  intro hiD
  obtain ⟨h1, h2⟩ := hD i hiD
  rw [rowIncl_false_iff] at h
  rcases h with h | ⟨hb1, hb2⟩
  · have h' : (B : ℝ) ≤ 16 * l := by exact_mod_cast h
    have : (B : ℝ) / 1024 * s ≤ (l : ℝ) / 64 * s := by
      apply mul_le_mul_of_nonneg_right _ hs.le
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    linarith
  · have hb1' : (B : ℝ) ≤ 16 * K0 + 16 * l := by exact_mod_cast hb1
    have hb2' : (wOf A : ℝ) < 16 * l * (16 * K0 + 16 * l - B) := by
      have e : ((16 * l * (16 * K0 + 16 * l - B) : ℕ) : ℝ) = 16 * l * (16 * K0 + 16 * l - B) := by
        rw [Nat.cast_mul, Nat.cast_sub hb1]; push_cast; ring
      rw [← e]; exact_mod_cast hb2
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hx : (0 : ℝ) ≤ (16 * K0 + 16 * l - B) / 1024 * s := by
      apply mul_nonneg _ hs.le; apply div_nonneg _ (by norm_num); linarith
    have hy1 : (l : ℝ) / 64 * s < (i : ℝ) + 1 := by linarith
    have hy2 : (16 * (K0 : ℝ) + 16 * l - B) / 1024 * s < r + i - (B : ℝ) / 1024 * s := by
      have : (16 * (K0 : ℝ) + 16 * l - B) / 1024 * s = (K0 : ℝ) / 64 * s + (l : ℝ) / 64 * s -
        (B : ℝ) / 1024 * s := by ring
      rw [this]; linarith
    have hprod : (l : ℝ) / 64 * s * ((16 * (K0 : ℝ) + 16 * l - B) / 1024 * s) ≤
        ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) := by
      apply mul_le_mul hy1.le hy2.le hx (by linarith)
    have e2 : (l : ℝ) / 64 * s * ((16 * (K0 : ℝ) + 16 * l - B) / 1024 * s) =
        16 * l * (16 * K0 + 16 * l - B) / 1048576 * s ^ 2 := by ring
    rw [e2] at hprod
    have : (wOf A : ℝ) / 1048576 * s ^ 2 < 16 * l * (16 * K0 + 16 * l - B) / 1048576 * s ^ 2 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact div_lt_div_of_pos_right hb2' (by norm_num)
    linarith

/-- Invariant of the row product. -/
theorem rowProd_spec {A B K cN LN : ℕ} (hB : 0 < B) (hB1 : B ≤ 1024) (hc0 : 0 < cN)
    (hc1 : cN < 65536) (hL : 65536 ≤ LN) : ∀ (f l : ℕ) (st : ℕ × ℤ) (P : ℝ), l + f = 64 →
    P ≤ (st.1 : ℝ) * 2 ^ st.2 → 0 ≤ P →
    P * ∏ j ∈ Ico l (rowProd A B K cN LN f l (zRow B cN LN l) st).2.2,
        (Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * (j : ℝ) / B) *
          Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * ((j : ℝ) + 1) / B)) ≤
      ((rowProd A B K cN LN f l (zRow B cN LN l) st).1 : ℝ) *
        2 ^ (rowProd A B K cN LN f l (zRow B cN LN l) st).2.1 ∧
    l ≤ (rowProd A B K cN LN f l (zRow B cN LN l) st).2.2 ∧
    (∀ j, l ≤ j → j < (rowProd A B K cN LN f l (zRow B cN LN l) st).2.2 →
      rowIncl A B K j = true) ∧
    rowIncl A B K (rowProd A B K cN LN f l (zRow B cN LN l) st).2.2 = false := by
  intro f
  induction f with
  | zero =>
    intro l st P hl hP _
    simp only [rowProd, Ico_self, prod_empty, mul_one]
    refine ⟨hP, le_rfl, fun j h1 h2 => absurd h2 (not_lt.2 h1), ?_⟩
    rw [rowIncl_eq]
    have : ¬ 16 * l < B := by omega
    simp [Nat.blt_eq, this]
  | succ f ih =>
    intro l st P hl hP hP0
    have hZ0 : ∀ j : ℕ, 0 ≤ Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * (j : ℝ) / B) :=
      fun j => le_trans zero_le_one (le_max_left _ _)
    by_cases hinc : rowIncl A B K l = true
    · have hdef : rowProd A B K cN LN (f + 1) l (zRow B cN LN l) st =
          rowProd A B K cN LN f (l + 1) (zRow B cN LN (l + 1))
            (prodStep (prodStep st (zRow B cN LN l)) (zRow B cN LN (l + 1))) := by
        simp only [rowProd, hinc, ite_true]
      rw [hdef]
      have h1 := prodStep_spec hP (zRow_spec (l := l) hB hc0 hc1 hL) (hZ0 l)
      have h2 := prodStep_spec h1 (zRow_spec (l := l + 1) hB hc0 hc1 hL) (hZ0 (l + 1))
      obtain ⟨r1, r2, r3, r4⟩ := ih (l + 1) _ _ (by omega) h2
        (mul_nonneg (mul_nonneg hP0 (hZ0 l)) (hZ0 (l + 1)))
      refine ⟨?_, by omega, fun j hj1 hj2 => ?_, r4⟩
      · rw [prod_eq_prod_Ico_succ_bot (by omega)]
        push_cast at r1 h2 ⊢
        rw [← mul_assoc]
        refine le_trans (le_of_eq ?_) r1
        ring
      · rcases Nat.eq_or_lt_of_le hj1 with h | h
        · rw [← h]; exact hinc
        · exact r3 j h hj2
    · have hf : rowIncl A B K l = false := by simpa using hinc
      have hdef : rowProd A B K cN LN (f + 1) l (zRow B cN LN l) st = (st.1, st.2, l) := by
        simp only [rowProd, hf]
        rfl
      rw [hdef]
      simp only [Ico_self, prod_empty, mul_one]
      exact ⟨hP, le_rfl, fun j h1 h2 => absurd h2 (not_lt.2 h1), hf⟩


theorem sum_range_ite_lt (a : ℕ → ℝ) {Lp N : ℕ} (h : Lp ≤ N) :
    ∑ l ∈ range N, (if l < Lp then a l else 0) = ∑ l ∈ range Lp, a l := by
  rw [← sum_filter]
  congr 1
  ext l
  simp only [mem_filter, mem_range]
  omega

theorem tv_antitone (α : ℕ → ℝ) (hα : ∀ l, α (l + 1) ≤ α l) (hα0 : ∀ l, 0 ≤ α l) (K : ℕ) :
    |α K| + ∑ l ∈ range K, |α (l + 1) - α l| = α 0 := by
  have e : ∑ l ∈ range K, |α (l + 1) - α l| = ∑ l ∈ range K, (α l - α (l + 1)) :=
    sum_congr rfl fun l _ => by rw [abs_of_nonpos (by linarith [hα l])]; ring
  rw [e, sum_range_sub', abs_of_nonneg (hα0 K)]
  ring

/-- **The rows of a range**: `∑_{i < D} F((i/s)/η_b) ≤ (s/128) log ∏_{l < L'} Z_l Z_{l+1} + 3
F(0)`. -/
theorem rows_le {A B K0 cN LN : ℕ} (hB : 0 < B) (hB1 : B ≤ 1024) (hc0 : 0 < cN)
    (hc1 : cN < 65536) (hL : 65536 ≤ LN) {s : ℝ} (hs : 10 ^ 5 ≤ s) {r : ℕ}
    (hr : (K0 : ℝ) / 64 * s ≤ r) {D : ℕ}
    (hD : ∀ i < D, (i : ℝ) < (B : ℝ) / 1024 * s ∧
      ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ (wOf A : ℝ) / 1048576 * s ^ 2) :
    ∑ i ∈ range D, FR ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) ((i : ℝ) / s / ((B : ℝ) / 1024)) ≤
      s * (1 / 128 * Real.log (∏ j ∈ range (rowProd A B K0 cN LN 64 0 (zRow B cN LN 0) (1, 0)).2.2,
        (Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * (j : ℝ) / B) *
          Zr ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) (16 * ((j : ℝ) + 1) / B)))) +
      3 * FR ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) 0 := by
  set c := (cN : ℝ) / 65536 with hc
  set L := (LN : ℝ) / 65536 with hLdef
  set Lp := (rowProd A B K0 cN LN 64 0 (zRow B cN LN 0) (1, 0)).2.2 with hLpdef
  have hs0 : 0 < s := by linarith
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hcc0 : 0 ≤ c := by positivity
  have hcc1 : c < 1 := by
    rw [hc, div_lt_one (by norm_num)]; exact_mod_cast hc1
  have hLpos : 0 < L := by
    rw [hLdef]; have : (65536 : ℝ) ≤ LN := by exact_mod_cast hL
    positivity
  obtain ⟨-, -, hincl, hexcl⟩ := rowProd_spec (A := A) (K := K0) hB hB1 hc0 hc1 hL 64 0 (1, 0) 1
    rfl (by simp) zero_le_one
  rw [← hLpdef] at hincl hexcl
  have hLp : Lp ≤ 64 := by
    by_contra h
    have := lt_of_rowIncl (hincl 64 (by omega) (by omega))
    omega
  set g : ℕ → ℝ := fun l => FR c L (16 * (l : ℝ) / B) with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => FR_nonneg _ _ _
  have hganti : ∀ l, g (l + 1) ≤ g l := fun l => by
    simp only [hg]
    refine FR_anti hcc0 hcc1 hLpos (by positivity) ?_
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) hB'.le
  set G : ℝ → ℝ := fun v => FR c L (v / ((B : ℝ) / 1024)) with hG
  set f : ℕ → ℝ := fun i => if i < D then G ((i : ℝ) / s) else 0 with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [hf]; split_ifs
    · exact FR_nonneg _ _ _
    · exact le_rfl
  -- step 1: isolate `i = 0`
  have hstep1 : ∑ i ∈ range D, G ((i : ℝ) / s) ≤
      G 0 + ∑ i ∈ Ioc 0 ⌊(((63 + 1 : ℕ) : ℝ) / 64) * s⌋₊, f i := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD0
    · rw [hD0, range_zero, sum_empty]
      exact add_nonneg (FR_nonneg _ _ _) (sum_nonneg fun i _ => hf0 i)
    · obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
      rw [sum_range_succ', add_comm]
      simp only [Nat.cast_zero, zero_div]
      refine add_le_add le_rfl ?_
      have hd : (d : ℝ) < s := by
        have := (hD d (by omega)).1
        have : (B : ℝ) / 1024 * s ≤ s := by
          have : (B : ℝ) / 1024 ≤ 1 := by
            rw [div_le_one (by norm_num)]; exact_mod_cast hB1
          exact mul_le_of_le_one_left hs0.le this
        linarith
      have hd' : d ≤ ⌊(((63 + 1 : ℕ) : ℝ) / 64) * s⌋₊ := by
        apply Nat.le_floor
        norm_num
        linarith
      rw [← sum_Ioc_zero_eq_sum_range (fun i => G ((i : ℝ) / s)) d]
      calc ∑ i ∈ Ioc 0 d, G ((i : ℝ) / s) = ∑ i ∈ Ioc 0 d, f i :=
            sum_congr rfl fun i hi => by
              simp only [hf]
              rw [ite_eq_left (by have := (mem_Ioc.1 hi).2; omega)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hd') fun i _ _ => hf0 i
  -- step 2: the cells
  set α : ℕ → ℝ := fun l => if l < Lp then (g l + g (l + 1)) / 2 else 0 with hα
  set κ : ℕ → ℝ := fun l => if l < Lp then (g (l + 1) - g l) * 64 else 0 with hκ
  have hu0 : (fun l : ℕ => (l : ℝ) / 64) 0 = 0 := by simp
  have hmono : Monotone (fun l : ℕ => (l : ℝ) / 64) := fun a b hab => by
    simp only
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)
  have hcells := sum_cells_le hs0 (fun l : ℕ => (l : ℝ) / 64) hu0 hmono 63 f α κ (fun l => |κ l|)
    (fun _ _ => le_rfl) ?_
  · -- step 3: the error terms
    have hαanti : ∀ l, α (l + 1) ≤ α l := fun l => by
      simp only [hα]
      split_ifs with h1 h2 h2
      · linarith [hganti l, hganti (l + 1)]
      · omega
      · linarith [hg0 l, hg0 (l + 1)]
      · exact le_rfl
    have hα0 : ∀ l, 0 ≤ α l := fun l => by
      simp only [hα]; split_ifs
      · linarith [hg0 l, hg0 (l + 1)]
      · exact le_rfl
    have htv := tv_antitone α hαanti hα0 63
    have hα00 : α 0 ≤ g 0 := by
      simp only [hα]; split_ifs
      · linarith [hganti 0]
      · exact hg0 0
    have hκsum : ∑ l ∈ range (63 + 1), |κ l| * (((((l + 1 : ℕ) : ℝ) / 64) - (l : ℝ) / 64) +
      1 / s) / 2 ≤
        g 0 := by
      have hw : ∀ l : ℕ, (((l + 1 : ℕ) : ℝ) / 64 - (l : ℝ) / 64) = 1 / 64 := fun l => by
        push_cast; ring
      simp only [hw]
      have h1s : 1 / s ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have habs : ∀ l, |κ l| = if l < Lp then (g l - g (l + 1)) * 64 else 0 := fun l => by
        simp only [hκ]; split_ifs
        · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [hganti l])
            (by norm_num))]; ring
        · simp
      calc ∑ l ∈ range (63 + 1), |κ l| * (1 / 64 + 1 / s) / 2
          ≤ ∑ l ∈ range (63 + 1), |κ l| * (1 / 64) := sum_le_sum fun l _ => by
            have := mul_le_mul_of_nonneg_left (add_le_add_left h1s (1 / 64 : ℝ)) (abs_nonneg (κ l))
            linarith
        _ = ∑ l ∈ range Lp, (g l - g (l + 1)) := by
            simp only [habs]
            rw [← sum_mul, sum_range_ite_lt _ hLp, ← sum_mul]
            ring
        _ = g 0 - g Lp := sum_range_sub' g Lp
        _ ≤ g 0 := by linarith [hg0 Lp]
    have hmain : s * ∑ k ∈ range (63 + 1), (((k + 1 : ℕ) : ℝ) / 64 - (k : ℝ) / 64) * α k =
        s * (1 / 128 * Real.log (∏ j ∈ range Lp,
          (Zr c L (16 * (j : ℝ) / B) * Zr c L (16 * ((j : ℝ) + 1) / B)))) := by
      have hw : ∀ l : ℕ, (((l + 1 : ℕ) : ℝ) / 64 - (l : ℝ) / 64) = 1 / 64 := fun l => by
        push_cast; ring
      simp only [hw]
      congr 1
      rw [← mul_sum]
      simp only [hα]
      rw [sum_range_ite_lt _ hLp, Real.log_prod (fun j _ => by
        have h1 : 0 < Zr c L (16 * (j : ℝ) / B) := lt_of_lt_of_le one_pos (le_max_left _ _)
        have h2 : 0 < Zr c L (16 * ((j : ℝ) + 1) / B) := lt_of_lt_of_le one_pos (le_max_left _ _)
        positivity)]
      rw [← sum_div]
      have : ∀ j ∈ range Lp, Real.log (Zr c L (16 * (j : ℝ) / B) * Zr c L (16 * ((j : ℝ) +
        1) / B)) =
          g j + g (j + 1) := fun j _ => by
        simp only [hg, FR_eq_log_Zr]
        rw [Real.log_mul (Zr_pos _ _ _).ne' (Zr_pos _ _ _).ne']
        push_cast
        ring_nf
      rw [sum_congr rfl this]
      ring
    have hG0 : G 0 = FR c L 0 := by simp only [hG, zero_div]
    have hg00 : g 0 = FR c L 0 := by simp only [hg, Nat.cast_zero, mul_zero, zero_div]
    calc ∑ i ∈ range D, FR c L ((i : ℝ) / s / ((B : ℝ) / 1024))
        = ∑ i ∈ range D, G ((i : ℝ) / s) := rfl
      _ ≤ G 0 + ∑ i ∈ Ioc 0 ⌊(((63 + 1 : ℕ) : ℝ) / 64) * s⌋₊, f i := hstep1
      _ ≤ G 0 + (s * ∑ k ∈ range (63 + 1), (((k + 1 : ℕ) : ℝ) / 64 - (k : ℝ) / 64) * α k +
          (|α 63| + ∑ k ∈ range 63, |α (k + 1) - α k| +
            ∑ k ∈ range (63 + 1), |κ k| * ((((k + 1 : ℕ) : ℝ) / 64 - (k : ℝ) / 64) + 1 / s) / 2)) :=
          add_le_add le_rfl hcells
      _ ≤ _ := by rw [hmain, htv, hG0]; linarith
  · -- the cell bound
    intro l hl i hi
    have hl' : l < 64 := mem_range.1 hl
    rw [mem_Ioc] at hi
    have hl0 : (0 : ℝ) ≤ (l : ℝ) / 64 * s := by positivity
    have hi1 : (l : ℝ) / 64 * s < i := (Nat.floor_lt hl0).1 hi.1
    have hi2 : (i : ℝ) ≤ ((l + 1 : ℕ) : ℝ) / 64 * s := (Nat.le_floor_iff (by positivity)).1 hi.2
    by_cases hlL : l < Lp
    · set θ := 64 * ((i : ℝ) / s) - l with hθ
      have hθ0 : 0 ≤ θ := by
        rw [hθ]; have : (l : ℝ) / 64 < (i : ℝ) / s := by rw [lt_div_iff₀ hs0]; linarith
        linarith
      have hθ1 : θ ≤ 1 := by
        rw [hθ]; have : (i : ℝ) / s ≤ ((l : ℝ) + 1) / 64 := by
          rw [div_le_iff₀ hs0]; push_cast at hi2; linarith
        linarith
      have hchord : 0 ≤ (1 - θ) * g l + θ * g (l + 1) := by
        have := hg0 l; have := hg0 (l + 1); have : 0 ≤ 1 - θ := by linarith
        positivity
      have hrhs : α l + κ l * ((i : ℝ) / s - ((l : ℝ) / 64 + ((l + 1 : ℕ) : ℝ) / 64) / 2) =
          (1 - θ) * g l + θ * g (l + 1) := by
        simp only [hα, hκ, ite_eq_left hlL, hθ]
        push_cast
        ring
      rw [hrhs]
      simp only [hf]
      split_ifs
      · simp only [hG, hg]
        have e : (i : ℝ) / s / ((B : ℝ) / 1024) =
            (1 - θ) * (16 * (l : ℝ) / B) + θ * (16 * ((l + 1 : ℕ) : ℝ) / B) := by
          rw [hθ]; push_cast; field_simp; ring
        rw [e]
        exact FR_chord hcc0 hcc1 hLpos (by positivity) (by positivity) hθ0 hθ1
      · exact hchord
    · have hexc : rowIncl A B K0 l = false := rowIncl_false_mono hexcl (not_lt.1 hlL)
      have hiD := not_lt_of_rowIncl_false hexc hs0 hr hD hi1
      simp only [hf, hα, hκ, ite_eq_right hlL, ite_eq_right hiD]
      ring_nf
      exact le_rfl

end RowSide

/-! ### The partial range and the soundness of a range check -/

section RangeSound

theorem hAt_eq (A B K : ℕ) : hAt A B K =
    if (Nat.blt B (16 * K) && Nat.blt (wOf A) (B * (16 * K - B))) = true then
      (1019 * B * (16 * K - B) + 250 * wOf A - 4000 * K * (16 * K - B), 256000 * (16 * K - B))
    else (1269 * B - 4000 * K, 256000) := rfl

theorem hAt_spec {A B K : ℕ} (hpos : 0 < (hAt A B K).1) :
    0 < (hAt A B K).2 ∧ hR A B ((K : ℝ) / 64) ≤ ((hAt A B K).1 : ℝ) / (hAt A B K).2 := by
  rw [hAt_eq] at hpos ⊢
  by_cases hc : (Nat.blt B (16 * K) && Nat.blt (wOf A) (B * (16 * K - B))) = true
  · rw [ite_eq_left hc] at hpos ⊢
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨h1, -⟩ := hc
    have ha0 : 0 < 16 * K - B := by omega
    refine ⟨by positivity, ?_⟩
    have hBK : (B : ℝ) / 1024 < (K : ℝ) / 64 := by
      have : (B : ℝ) < 16 * K := by exact_mod_cast h1
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
    refine (hR_le_hyp A B hBK).trans (le_of_eq ?_)
    have hsub : 4000 * K * (16 * K - B) < 1019 * B * (16 * K - B) + 250 * wOf A := by omega
    rw [Nat.cast_sub hsub.le]
    push_cast [Nat.cast_sub h1.le]
    have hne : (16 * (K : ℝ) - B) ≠ 0 := by
      have : (B : ℝ) < 16 * K := by exact_mod_cast h1
      linarith
    have e1 : (K : ℝ) / 64 - (B : ℝ) / 1024 = (16 * (K : ℝ) - B) / 1024 := by ring
    have e2 : (K : ℝ) = ((16 * (K : ℝ) - B) + B) / 16 := by ring
    rw [e1]
    generalize ha : 16 * (K : ℝ) - B = a at hne ⊢
    rw [e2, ha]
    field_simp
    ring
  · rw [ite_eq_right hc] at hpos ⊢
    refine ⟨by norm_num, (hR_le_affine A B _).trans (le_of_eq ?_)⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **The partial range** `(⌊x_lo s⌋, r]`. -/
theorem partial_le {A B K0 K1 : ℕ} (hhp : 0 < (hAt A B K0).1) {s Tc : ℝ} (hs : 0 < s)
    (hTc : 0 < Tc) {r : ℕ} (hr1 : (K0 : ℝ) / 64 * s ≤ r) (hr2 : (r : ℝ) ≤ (K1 : ℝ) / 64 * s)
    (ψ : ℕ → ℝ) (hψ : ∀ t : ℕ, 1 ≤ t → t ≤ r →
      0 < ψ t ∧ ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s)) {lp : ℝ} (hlp0 : 0 ≤ lp)
    (hlp : Real.log ((K1 : ℝ) / 64 * (((hAt A B K0).1 : ℝ) / (hAt A B K0).2) / Tc) ≤ lp) :
    ∑ t ∈ Ioc ⌊(K0 : ℝ) / 64 * s⌋₊ r, Real.log (ψ t / Tc) ≤ (((K1 : ℝ) - K0) / 64 * s + 1) *
      lp := by
  obtain ⟨hD, hh⟩ := hAt_spec hhp
  have hx0 : (0 : ℝ) ≤ (K0 : ℝ) / 64 * s := by positivity
  have hfl : ⌊(K0 : ℝ) / 64 * s⌋₊ ≤ r := by
    have : (⌊(K0 : ℝ) / 64 * s⌋₊ : ℝ) ≤ r := (Nat.floor_le hx0).trans hr1
    exact_mod_cast this
  have hterm : ∀ t ∈ Ioc ⌊(K0 : ℝ) / 64 * s⌋₊ r, Real.log (ψ t / Tc) ≤ lp := by
    intro t ht
    rw [mem_Ioc] at ht
    have ht1 : (K0 : ℝ) / 64 * s < t := (Nat.floor_lt hx0).1 ht.1
    have ht0 : (0 : ℝ) < t := lt_of_le_of_lt hx0 ht1
    obtain ⟨hψ0, hψ1⟩ := hψ t (by exact_mod_cast ht0) ht.2
    have hu : (K0 : ℝ) / 64 ≤ (t : ℝ) / s := by rw [le_div_iff₀ hs]; linarith
    have hu2 : (t : ℝ) / s ≤ (K1 : ℝ) / 64 := by
      rw [div_le_iff₀ hs]; have : (t : ℝ) ≤ r := by exact_mod_cast ht.2
      linarith
    have hpos : 0 < (t : ℝ) / s * hR A B ((t : ℝ) / s) := lt_of_lt_of_le hψ0 hψ1
    have hhR : 0 < hR A B ((t : ℝ) / s) := pos_of_mul_pos_right hpos (by positivity)
    have h1 : ψ t ≤ (K1 : ℝ) / 64 * (((hAt A B K0).1 : ℝ) / (hAt A B K0).2) := by
      calc ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s) := hψ1
        _ ≤ (K1 : ℝ) / 64 * hR A B ((t : ℝ) / s) := mul_le_mul_of_nonneg_right hu2 hhR.le
        _ ≤ (K1 : ℝ) / 64 * hR A B ((K0 : ℝ) / 64) :=
            mul_le_mul_of_nonneg_left (hR_anti A B hu) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    refine le_trans ?_ hlp
    exact Real.log_le_log (div_pos hψ0 hTc) (div_le_div_of_nonneg_right h1 hTc.le)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hfl]
  refine mul_le_mul_of_nonneg_right ?_ hlp0
  have := Nat.lt_floor_add_one ((K0 : ℝ) / 64 * s)
  have e : ((K1 : ℝ) - K0) / 64 * s = (K1 : ℝ) / 64 * s - (K0 : ℝ) / 64 * s := by ring
  rw [e]
  linarith


theorem log_le_of_le_fx {x : ℝ} {X : ℕ} (hx : 0 < x) (h : x ≤ (X : ℝ) / 2 ^ 40) :
    Real.log x ≤ (lnU X : ℝ) / 2 ^ 40 := by
  have hX : 0 < X := by
    have : (0 : ℝ) < X / 2 ^ 40 := lt_of_lt_of_le hx h
    have : (0 : ℝ) < X := by
      by_contra h'; push Not at h'
      have : (X : ℝ) / 2 ^ 40 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' (by positivity)
      linarith
    exact_mod_cast this
  exact (Real.log_le_log hx h).trans (log_le_lnU hX)

private theorem log_last_cell_bound {cN lastNum lastDen : ℕ} {y : ℝ}
    (hc0 : 0 < cN) (hlNum : 0 < lastNum) (hlDen : 0 < lastDen)
    (hlY : (lastNum : ℝ) / lastDen = y) :
    |Real.log (y / (29967 / 10000 * ((cN : ℝ) / 65536)))| ≤
      (ratErr 1 1 (lastNum.mul 655360000) (lastDen.mul (Nat.mul 29967 cN)) : ℝ) / 2 ^ 40 := by
  have h := ratErr_spec (p := 1) (q := 1) one_pos one_pos (p' := lastNum.mul 655360000)
    (q' := lastDen.mul (Nat.mul 29967 cN)) (Nat.mul_pos hlNum (by norm_num))
    (Nat.mul_pos hlDen (Nat.mul_pos (by norm_num) hc0))
  rw [Nat.cast_one, div_one, Real.log_one, sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  rw [← hlY]
  simp only [Nat.mul_eq]
  push_cast
  have : (lastDen : ℝ) ≠ 0 := by exact_mod_cast hlDen.ne'
  field_simp
  ring

private theorem content_slope_sum_bound {s bound : ℝ} {K0 : ℕ} {f : ℕ → ℝ}
    (hs : 10 ^ 5 ≤ s) (hf : ∀ k < K0, 0 ≤ f k) (hkb : (∑ k ∈ range K0, f k) ≤ bound) :
    ∑ k ∈ range K0, f k * ((1 / 64 : ℝ) + 1 / s) / 2 ≤
      bound * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 := by
  have h1s : 1 / s ≤ 1 / 10 ^ 5 := one_div_le_one_div_of_le (by norm_num) hs
  calc ∑ k ∈ range K0, f k * ((1 / 64 : ℝ) + 1 / s) / 2
      ≤ ∑ k ∈ range K0, f k * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 :=
        sum_le_sum fun k hk => by
          have := hf k (mem_range.1 hk)
          gcongr
    _ = (∑ k ∈ range K0, f k) * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 := by
        rw [sum_mul, sum_div]
    _ ≤ _ := by gcongr

/-- **Soundness of a range check.** If `rangeCheck` accepts the range `x ∈ [K0/64, K1/64]` on the
`η`-cell `[A/1024, B/1024]`, then for every `s ≥ 10^5`, every `r ∈ [K0 s/64, K1 s/64]`, every
content profile `ψ` below `(t/s) h(t/s)` and every row count `D` obeying the displacement cap, the
logarithm of the separated bound is nonpositive. -/
theorem rangeCheck_sound {A B K0 K1 cN LN : ℕ} (hA1 : A ≤ 1024) (hB : 0 < B) (hB1 : B ≤ 1024)
    (hchk : rangeCheck A B K0 K1 cN LN (cstate A B K0) = true)
    {s : ℝ} (hs : 10 ^ 5 ≤ s) {r : ℕ} (hr1 : (K0 : ℝ) / 64 * s ≤ r)
    (hr2 : (r : ℝ) ≤ (K1 : ℝ) / 64 * s) (ψ : ℕ → ℝ)
    (hψ : ∀ t : ℕ, 1 ≤ t → t ≤ r → 0 < ψ t ∧ ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s))
    {D : ℕ} (hD : ∀ i < D, (i : ℝ) < (B : ℝ) / 1024 * s ∧
      ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ (wOf A : ℝ) / 1048576 * s ^ 2) :
    ∑ t ∈ Ioc 0 r, Real.log (ψ t / (29967 / 10000 * ((cN : ℝ) / 65536))) +
      ∑ i ∈ range D, FR ((cN : ℝ) / 65536) ((LN : ℝ) / 65536) ((i : ℝ) / s / ((B : ℝ) / 1024)) +
      s * ((wOf A : ℝ) * 250 / (769 * 1024 * A)) * Real.log ((LN : ℝ) / 65536) ≤ 0 := by
  have hs0 : 0 < s := by linarith
  simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hok, hK0⟩, hK01⟩, hc0⟩, hc1⟩, hL⟩, hhp⟩, hA⟩, hfin⟩ := hchk
  obtain ⟨hall, hprod, hkb, htv, hlast⟩ := cstate_spec hA1 B K0 hok
  obtain ⟨hlY, hlN, hlD⟩ := hlast hK0
  set st := cstate A B K0 with hst
  set c := (cN : ℝ) / 65536 with hc
  set L := (LN : ℝ) / 65536 with hLdef
  set Tc := 29967 / 10000 * c with hTc
  have hcN : (0 : ℝ) < cN := by exact_mod_cast hc0
  have hTc0 : 0 < Tc := by positivity
  set Xc := cdiv (fxOne.mul 655360000) (Nat.mul 29967 cN) with hXc
  set Xp := cdiv (fxOne.mul ((K1.mul (hAt A B K0).1).mul 655360000))
    ((Nat.mul 64 (hAt A B K0).2).mul (Nat.mul 29967 cN)) with hXp
  set lp : ℤ := if Xp ≤ fxOne then 0 else max 0 (lnU Xp) with hlp
  set Lpc := logBound st.prod.1 st.prod.2 with hLpc
  set Lc := lnU Xc with hLc
  set rp := rowProd A B K0 cN LN 64 0 (zRow B cN LN 0) (1, 0) with hrp
  set Lpr := logBound rp.1 rp.2.1 with hLpr
  set LL := lnU (LN.mul 16777216) with hLL
  set absA := ratErr 1 1 (st.lastN.mul 655360000) (st.lastD.mul (Nat.mul 29967 cN)) with habsA
  set LG0 := lnU (zRow B cN LN 0) with hLG0
  clear_value Lc Lpc Lpr LL absA LG0 lp
  -- F1: `log(1/(T c)) ≤ Lc`
  have F1 : Real.log (1 / Tc) ≤ (Lc : ℝ) / 2 ^ 40 := by
    rw [hLc]
    refine log_le_of_le_fx (x := 1 / Tc) (by positivity) ?_
    have h := div_le_cdiv (fxOne.mul 655360000) (Nat.mul 29967 cN) (by simp; omega)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h
    simp only [hTc, hc, Nat.mul_eq]
    push_cast
    rw [fxOne_eq]
    field_simp
    ring
  -- F2: the content product
  have hYpos : ∀ k < K0, 0 < Ycell A B k := fun k hk => Ycell_pos hA1 (hall k hk)
  have hPpos : 0 < ∏ k ∈ range K0, Ycell A B k := prod_pos fun k hk => hYpos k (mem_range.1 hk)
  have hM : 0 < st.prod.1 := by
    by_contra h0
    have : st.prod.1 = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hprod
    linarith
  have F2 : Real.log (∏ k ∈ range K0, Ycell A B k) ≤ (Lpc : ℝ) / 2 ^ 40 := by
    rw [hLpc]
    exact (Real.log_le_log hPpos hprod).trans (log_le_logBound hM _)
  -- F3: the last cell
  have F3 : |Real.log (Ycell A B (K0 - 1) / Tc)| ≤ (absA : ℝ) / 2 ^ 40 := by
    rw [habsA]
    exact log_last_cell_bound hc0 hlN hlD hlY
  -- F4: the ratio errors
  have F4 : ∑ k ∈ range (K0 - 1),
      |Real.log (Ycell A B (k + 1) / Tc) - Real.log (Ycell A B k / Tc)| ≤ (st.tv : ℝ) / 2 ^ 40 := by
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) htv
    have hk : k + 1 < K0 := by have := mem_range.1 hk; omega
    rw [Real.log_div (hYpos _ hk).ne' hTc0.ne', Real.log_div (hYpos _ (by omega)).ne' hTc0.ne']
    ring_nf
  -- F5: the slopes
  have F5 : ∑ k ∈ range K0, KbCell A B k * ((1 / 64 : ℝ) + 1 / s) / 2 ≤
      (st.kb : ℝ) / 2 ^ 40 * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 :=
    content_slope_sum_bound hs (fun k _ => by unfold KbCell; positivity) hkb
  -- the content prefix
  have hψ' : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ≤ (K0 : ℝ) / 64 * s →
      0 < ψ t ∧ ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s) := fun t ht1 ht2 =>
    hψ t ht1 (by have : (t : ℝ) ≤ r := ht2.trans hr1
                 exact_mod_cast this)
  have hC := content_prefix_le hA1 hK0 hall hs0 hTc0 ψ hψ'
  have hCmain : ∑ k ∈ range K0, (1 / 64 : ℝ) * Real.log (Ycell A B k / Tc) ≤
      ((Lpc : ℝ) / 2 ^ 40 + K0 * ((Lc : ℝ) / 2 ^ 40)) / 64 := by
    have e : ∑ k ∈ range K0, (1 / 64 : ℝ) * Real.log (Ycell A B k / Tc) =
        (Real.log (∏ k ∈ range K0, Ycell A B k) + K0 * Real.log (1 / Tc)) / 64 := by
      rw [Real.log_prod (fun k hk => (hYpos k (mem_range.1 hk)).ne'), ← mul_sum]
      have : ∀ k ∈ range K0, Real.log (Ycell A B k / Tc) =
          Real.log (Ycell A B k) + Real.log (1 / Tc) := fun k hk => by
        rw [Real.log_div (hYpos k (mem_range.1 hk)).ne' hTc0.ne', one_div, Real.log_inv]; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left F1 (Nat.cast_nonneg (α := ℝ) K0)
    linarith
  -- F6: the partial range
  have hlp0 : (0 : ℝ) ≤ (lp : ℝ) := by
    simp only [hlp]; split_ifs
    · simp
    · exact_mod_cast le_max_left _ _
  have F6 := partial_le hhp hs0 hTc0 hr1 hr2 ψ hψ (lp := (lp : ℝ) / 2 ^ 40)
    (div_nonneg hlp0 (by norm_num)) ?_
  rotate_left
  · have hpos : 0 < (K1 : ℝ) / 64 * (((hAt A B K0).1 : ℝ) / (hAt A B K0).2) / Tc := by
      have := (hAt_spec hhp).1
      have : (0 : ℝ) < (hAt A B K0).1 := by exact_mod_cast hhp
      have : (0 : ℝ) < K1 := by exact_mod_cast (show 0 < K1 by omega)
      positivity
    have hle : (K1 : ℝ) / 64 * (((hAt A B K0).1 : ℝ) / (hAt A B K0).2) / Tc ≤
      (Xp : ℝ) / 2 ^ 40 := by
      have hD2 := (hAt_spec hhp).1
      have h := div_le_cdiv (fxOne.mul ((K1.mul (hAt A B K0).1).mul 655360000))
        ((Nat.mul 64 (hAt A B K0).2).mul (Nat.mul 29967 cN))
        (Nat.mul_pos (Nat.mul_pos (by norm_num) hD2) (Nat.mul_pos (by norm_num) hc0))
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h
      simp only [hTc, hc, Nat.mul_eq]
      push_cast
      rw [fxOne_eq]
      have : ((hAt A B K0).2 : ℝ) ≠ 0 := by exact_mod_cast hD2.ne'
      field_simp
      ring
    simp only [hlp]
    split_ifs with hX
    · have : (Xp : ℝ) / 2 ^ 40 ≤ 1 := by
        rw [div_le_one (by positivity)]; rw [fxOne_eq.symm]; exact_mod_cast hX
      have := Real.log_nonpos hpos.le (hle.trans this)
      simp only [Int.cast_zero, zero_div]
      exact this
    · refine (log_le_of_le_fx hpos hle).trans ?_
      have : ((lnU Xp : ℤ) : ℝ) ≤ ((max 0 (lnU Xp) : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 40)]
  -- F7: the rows
  have hR7 := rows_le (A := A) (K0 := K0) hB hB1 hc0 hc1 hL hs hr1 hD
  obtain ⟨hrp1, -, -, -⟩ := rowProd_spec (A := A) (K := K0) hB hB1 hc0 hc1 hL 64 0 (1, 0) 1
    rfl (by simp) zero_le_one
  rw [one_mul] at hrp1
  have hRpos : 0 < ∏ j ∈ Ico 0 rp.2.2, (Zr c L (16 * (j : ℝ) / B) * Zr c L (16 * ((j : ℝ) +
    1) / B)) :=
    prod_pos fun j _ => mul_pos (Zr_pos _ _ _) (Zr_pos _ _ _)
  have hMr : 0 < rp.1 := by
    by_contra h0
    have : rp.1 = 0 := by omega
    have h' := hrp1
    rw [← hrp, this, Nat.cast_zero, zero_mul] at h'
    linarith
  have F7a : Real.log (∏ j ∈ range rp.2.2,
      (Zr c L (16 * (j : ℝ) / B) * Zr c L (16 * ((j : ℝ) + 1) / B))) ≤ (Lpr : ℝ) / 2 ^ 40 := by
    rw [range_eq_Ico, hLpr]
    exact (Real.log_le_log hRpos hrp1).trans (log_le_logBound hMr _)
  have F7b : FR c L 0 ≤ (LG0 : ℝ) / 2 ^ 40 := by
    rw [FR_eq_log_Zr, hLG0]
    refine log_le_of_le_fx (Zr_pos _ _ _) ?_
    have := zRow_spec (l := 0) hB hc0 hc1 hL
    simpa using this
  -- F8: the Lagrange term
  have F8 : Real.log L ≤ (LL : ℝ) / 2 ^ 40 := by
    rw [hLL]
    refine log_le_of_le_fx (x := L) (by positivity) (le_of_eq ?_)
    simp only [hLdef, Nat.mul_eq]
    push_cast
    ring
  have hκ0 : 0 ≤ (wOf A : ℝ) * 250 / (769 * 1024 * A) := by positivity
  -- assemble
  set V : ℝ := (((Lpc : ℝ) / 2 ^ 40 + K0 * ((Lc : ℝ) / 2 ^ 40)) / 64 +
    ((K1 : ℝ) - K0) / 64 * ((lp : ℝ) / 2 ^ 40) + 1 / 128 * ((Lpr : ℝ) / 2 ^ 40) +
    (wOf A : ℝ) * 250 / (769 * 1024 * A) * ((LL : ℝ) / 2 ^ 40)) with hV
  set E : ℝ := (absA : ℝ) / 2 ^ 40 + (st.tv : ℝ) / 2 ^ 40 +
    (st.kb : ℝ) / 2 ^ 40 * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 + (lp : ℝ) / 2 ^ 40 +
    3 * ((LG0 : ℝ) / 2 ^ 40) with hE
  have hfin' : (10 : ℝ) ^ 5 * V + E ≤ 0 := by
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA
    have hQ : (((Nat.mul 769 1024).mul A : ℕ) : ℝ) = 769 * 1024 * (A : ℝ) := by
      simp only [Nat.mul_eq]; push_cast; ring
    have h := (Int.cast_le (R := ℝ)).2 hfin
    push_cast at h
    rw [hQ] at h
    have key : (1280000000000 : ℝ) * (769 * 1024 * (A : ℝ) * (2 * ((Lpc : ℝ) + K0 * Lc) +
        2 * ((K1 : ℝ) - K0) * lp + Lpr) + 32000 * (wOf A : ℝ) * LL) +
        128 * (769 * 1024 * (A : ℝ)) * (12800000 * ((absA : ℝ) + st.tv + lp + 3 * LG0) +
          100064 * (st.kb : ℝ)) =
        (128 * (769 * 1024 * (A : ℝ)) * 2 ^ 40 * 12800000) * ((10 : ℝ) ^ 5 * V + E) := by
      simp only [hV, hE]
      field_simp
      ring
    have hpos : (0 : ℝ) < 128 * (769 * 1024 * (A : ℝ)) * 2 ^ 40 * 12800000 := by positivity
    have : (128 * (769 * 1024 * (A : ℝ)) * 2 ^ 40 * 12800000) * ((10 : ℝ) ^ 5 * V + E) ≤ 0 := by
      rw [← key]
      convert h using 2
    by_contra hcon
    push Not at hcon
    have := mul_pos hpos hcon
    linarith
  have hE0 : 0 ≤ E := by
    have h1 : (0 : ℝ) ≤ (LG0 : ℝ) / 2 ^ 40 := le_trans (FR_nonneg _ _ _) F7b
    simp only [hE]
    have : (0 : ℝ) ≤ (lp : ℝ) / 2 ^ 40 := div_nonneg hlp0 (by norm_num)
    have : (0 : ℝ) ≤ (absA : ℝ) / 2 ^ 40 := by positivity
    have : (0 : ℝ) ≤ (st.tv : ℝ) / 2 ^ 40 := by positivity
    have : (0 : ℝ) ≤ (st.kb : ℝ) / 2 ^ 40 * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 := by positivity
    linarith
  have hV0 : V ≤ 0 := by linarith only [hfin', hE0]
  have hsV : s * V ≤ 10 ^ 5 * V := mul_le_mul_of_nonpos_right hs hV0
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (by
    have : (⌊(K0 : ℝ) / 64 * s⌋₊ : ℝ) ≤ r := (Nat.floor_le (by positivity)).trans hr1
    exact_mod_cast this : ⌊(K0 : ℝ) / 64 * s⌋₊ ≤ r)]
  have hκL := mul_le_mul_of_nonneg_left F8 (mul_nonneg hs0.le hκ0)
  have m1 := mul_le_mul_of_nonneg_left hCmain hs0.le
  have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F7a
    (by norm_num : (0 : ℝ) ≤ 1 / 128)) hs0.le
  have F6' : ∑ t ∈ Ioc ⌊(K0 : ℝ) / 64 * s⌋₊ r, Real.log (ψ t / Tc) ≤
      s * (((K1 : ℝ) - K0) / 64 * ((lp : ℝ) / 2 ^ 40)) + (lp : ℝ) / 2 ^ 40 := by
    refine F6.trans (le_of_eq ?_); ring
  have hsVeq : s * V = s * (((Lpc : ℝ) / 2 ^ 40 + K0 * ((Lc : ℝ) / 2 ^ 40)) / 64) +
      s * (((K1 : ℝ) - K0) / 64 * ((lp : ℝ) / 2 ^ 40)) + s * (1 / 128 * ((Lpr : ℝ) / 2 ^ 40)) +
      s * ((wOf A : ℝ) * 250 / (769 * 1024 * A)) * ((LL : ℝ) / 2 ^ 40) := by
    rw [hV]; ring
  have hEeq : E = (absA : ℝ) / 2 ^ 40 + (st.tv : ℝ) / 2 ^ 40 +
      (st.kb : ℝ) / 2 ^ 40 * ((1 / 64 : ℝ) + 1 / 10 ^ 5) / 2 + (lp : ℝ) / 2 ^ 40 +
      3 * ((LG0 : ℝ) / 2 ^ 40) := hE
  have hR7' := hR7
  have h3 : 3 * FR c L 0 ≤ 3 * ((LG0 : ℝ) / 2 ^ 40) := by linarith only [F7b]
  linarith only [hC, m1, F3, F4, F5, F6', hR7', m2, h3, hκL, hsVeq, hEeq, hsV, hfin']

end RangeSound

/-! ### Soundness of the cell runner and the global certificate -/

section GlobalCert

theorem runCell_sound (A B : ℕ) : ∀ (f k : ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ)),
    runCell A B f k (cstate A B k) rs = true →
    ∀ q ∈ rs, rangeCheck A B q.1 q.2.1 q.2.2.1 q.2.2.2 (cstate A B q.1) = true := by
  intro f
  induction f with
  | zero =>
    intro k rs h q hq
    cases rs with
    | nil => simp at hq
    | cons r rs => simp [runCell] at h
  | succ f ih =>
    intro k rs h q hq
    cases rs with
    | nil => simp at hq
    | cons r rs =>
      by_cases hk : Nat.beq k r.1 = true
      · have hk' : k = r.1 := Nat.eq_of_beq_eq_true hk
        have h2 : rangeCheck A B r.1 r.2.1 r.2.2.1 r.2.2.2 (cstate A B k) = true ∧
            runCell A B f k (cstate A B k) rs = true := by
          simpa [runCell, hk] using h
        rcases List.mem_cons.1 hq with hqr | hq
        · rw [hqr]
          have h3 := h2.1
          rw [hk'] at h3
          exact h3
        · exact ih k rs h2.2 q hq
      · have h2 : runCell A B f (k + 1) (cstep A B k (cstate A B k)) (r :: rs) = true := by
          simpa [runCell, hk] using h
        exact ih (k + 1) (r :: rs) h2 q hq

theorem chainOK_cover (B : ℕ) : ∀ (rs : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ), chainOK B k rs = true →
    ∀ x : ℝ, (k : ℝ) / 64 < x → x ≤ 1019 / 250 * ((B : ℝ) / 1024) →
    ∃ q ∈ rs, (q.1 : ℝ) / 64 < x ∧ x ≤ (q.2.1 : ℝ) / 64 := by
  intro rs
  induction rs with
  | nil =>
    intro k h x hx1 hx2
    simp only [chainOK, Nat.ble_eq, Nat.mul_eq] at h
    have h' : (65216 * B : ℝ) ≤ 256000 * k := by exact_mod_cast h
    exfalso
    have : 1019 / 250 * ((B : ℝ) / 1024) ≤ (k : ℝ) / 64 := by linarith
    linarith
  | cons q rs ih =>
    intro k h x hx1 hx2
    simp only [chainOK, Bool.and_eq_true] at h
    have hk : k = q.1 := Nat.eq_of_beq_eq_true h.1
    by_cases hx : x ≤ (q.2.1 : ℝ) / 64
    · exact ⟨q, List.mem_cons_self .., by rw [← hk]; exact hx1, hx⟩
    · obtain ⟨q', hq', h1, h2⟩ := ih q.2.1 h.2 x (not_le.1 hx) hx2
      exact ⟨q', List.mem_cons_of_mem _ hq', h1, h2⟩

/-- The certificate data: `η`-cells `[A/1024, B/1024]` and their ranges `(K0, K1, cN, LN)`. -/
@[expose] def certData0431 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
    (507, 600, [
      (1, 5, 5055, 68765),
      (5, 26, 25730, 86624),
      (26, 73, 53218, 135494),
      (73, 139, 60782, 161363),
      (139, 153, 61525, 65536)]),
    (600, 700, [
      (1, 5, 5902, 69387),
      (5, 25, 28975, 92571),
      (25, 63, 52427, 152403),
      (63, 104, 58472, 186635),
      (104, 143, 61264, 208976),
      (143, 179, 61366, 65536)]),
    (700, 780, [
      (1, 6, 7895, 70881),
      (6, 29, 37386, 110549),
      (29, 65, 55023, 189494),
      (65, 97, 59141, 232790),
      (97, 120, 60880, 258515),
      (120, 142, 61990, 278458),
      (142, 176, 63108, 302225),
      (176, 199, 63164, 65536)]),
    (780, 840, [
      (1, 6, 8505, 71386),
      (6, 30, 41724, 126329),
      (30, 65, 57022, 236816),
      (65, 94, 60258, 298949),
      (94, 114, 61589, 336361),
      (114, 129, 62297, 360703),
      (129, 140, 62699, 376281),
      (140, 150, 63012, 389440),
      (150, 162, 63320, 403380),
      (162, 190, 63871, 431150),
      (190, 214, 63884, 431854)]),
    (840, 879, [
      (1, 6, 8902, 71722),
      (6, 31, 45163, 143640),
      (31, 67, 58983, 301262),
      (67, 81, 60759, 357555),
      (81, 96, 61552, 390790),
      (96, 117, 62611, 447061),
      (117, 133, 63161, 483675),
      (133, 144, 63452, 505729),
      (144, 151, 63610, 518613),
      (151, 158, 63753, 530881),
      (158, 167, 63915, 545536),
      (167, 185, 64180, 571422),
      (185, 224, 64186, 572038)]),
    (879, 890, [
      (1, 7, 10516, 73065),
      (7, 36, 52926, 206989),
      (36, 74, 60867, 398684),
      (74, 103, 62696, 517870),
      (103, 130, 63572, 606643),
      (130, 152, 64019, 665481),
      (152, 176, 64353, 717837),
      (176, 227, 64784, 799516)]),
    (890, 913, [
      (1, 7, 10788, 73298),
      (7, 35, 52819, 206269),
      (35, 72, 60984, 407687),
      (72, 100, 62753, 528524),
      (100, 123, 63536, 610254),
      (123, 140, 63916, 660279),
      (140, 152, 64123, 691298),
      (152, 161, 64252, 712206),
      (161, 170, 64365, 731628),
      (170, 181, 64481, 752740),
      (181, 213, 64744, 805612),
      (213, 233, 64747, 806259)]),
    (913, 930, [
      (1, 7, 10990, 73484),
      (7, 36, 55365, 248045),
      (36, 73, 61755, 483055),
      (73, 101, 63250, 632591),
      (101, 126, 63926, 737759),
      (126, 144, 64241, 800276),
      (144, 157, 64414, 839509),
      (157, 166, 64513, 863798),
      (166, 174, 64588, 883185),
      (174, 187, 64698, 913296),
      (187, 225, 64924, 982301),
      (225, 237, 64932, 984940)]),
    (930, 940, [
      (1, 7, 11108, 73597),
      (7, 37, 57428, 301913),
      (37, 75, 62418, 582782),
      (75, 106, 63731, 785667),
      (106, 132, 64261, 916542),
      (132, 151, 64514, 996310),
      (151, 165, 64650, 1045385),
      (165, 178, 64754, 1086391),
      (178, 199, 64888, 1144350),
      (199, 240, 64890, 1145263)]),
    (940, 952, [
      (1, 7, 11251, 73723),
      (7, 37, 58049, 320989),
      (37, 75, 62706, 620052),
      (75, 106, 63908, 829824),
      (106, 132, 64385, 960704),
      (132, 150, 64588, 1030272),
      (150, 162, 64709, 1076886),
      (162, 171, 64780, 1106306),
      (171, 178, 64813, 1120547),
      (178, 185, 64858, 1140583),
      (185, 204, 64969, 1193285),
      (204, 243, 64969, 1193285)]),
    (952, 962, [
      (1, 7, 11369, 73837),
      (7, 37, 58877, 364678),
      (37, 75, 63097, 746570),
      (75, 107, 64156, 1030181),
      (107, 135, 64583, 1219485),
      (135, 154, 64763, 1322493),
      (154, 166, 64849, 1378249),
      (166, 173, 64891, 1407258),
      (173, 181, 64938, 1441231),
      (181, 190, 64982, 1474585),
      (190, 213, 65074, 1549664),
      (213, 246, 65076, 1551383)]),
    (962, 971, [
      (1, 7, 11476, 73932),
      (7, 38, 59811, 410290),
      (38, 77, 63446, 823168),
      (77, 111, 64373, 1123339),
      (111, 138, 64721, 1303897),
      (138, 157, 64865, 1397244),
      (157, 169, 64953, 1461311),
      (169, 176, 64976, 1479054),
      (176, 181, 64989, 1489277),
      (181, 189, 65038, 1529141),
      (189, 204, 65098, 1581012),
      (204, 248, 65096, 1579226)]),
    (971, 979, [
      (1, 7, 11571, 74028),
      (7, 38, 60490, 477946),
      (38, 77, 63778, 1047509),
      (77, 112, 64580, 1500182),
      (112, 140, 64857, 1766500),
      (140, 159, 64979, 1916939),
      (159, 170, 65030, 1987821),
      (170, 179, 65069, 2045715),
      (179, 185, 65092, 2081488),
      (185, 191, 65112, 2113640),
      (191, 204, 65151, 2179319),
      (204, 250, 65153, 2182799)]),
    (979, 985, [
      (1, 7, 11642, 74091),
      (7, 38, 61125, 532959),
      (38, 78, 64059, 1173098),
      (78, 115, 64747, 1654974),
      (115, 144, 64977, 1921040),
      (144, 163, 65068, 2051953),
      (163, 175, 65115, 2126909),
      (175, 184, 65144, 2175990),
      (184, 195, 65177, 2234705),
      (195, 219, 65232, 2340028),
      (219, 251, 65232, 2340028)]),
    (985, 992, [
      (1, 7, 11725, 74166),
      (7, 39, 61757, 602929),
      (39, 79, 64259, 1284406),
      (79, 117, 64858, 1780038),
      (117, 146, 65044, 2024391),
      (146, 164, 65121, 2146684),
      (164, 176, 65160, 2214516),
      (176, 184, 65174, 2239936),
      (184, 190, 65198, 2284915),
      (190, 197, 65212, 2312006),
      (197, 217, 65251, 2391019),
      (217, 253, 65256, 2401546)]),
    (992, 999, [
      (1, 7, 11808, 74252),
      (7, 39, 62348, 756903),
      (39, 79, 64462, 1794380),
      (79, 118, 64979, 2734048),
      (118, 148, 65132, 3239293),
      (148, 167, 65193, 3497511),
      (167, 178, 65221, 3630465),
      (178, 185, 65237, 3711112),
      (185, 189, 65244, 3747541),
      (189, 197, 65261, 3839084),
      (197, 214, 65290, 4006093),
      (214, 255, 65290, 4006093)]),
    (999, 1006, [
      (1, 7, 11891, 74327),
      (7, 39, 62976, 912012),
      (39, 80, 64719, 2167881),
      (80, 121, 65107, 3154749),
      (121, 151, 65216, 3619895),
      (151, 169, 65259, 3843800),
      (169, 181, 65282, 3975408),
      (181, 189, 65295, 4053889),
      (189, 195, 65304, 4110074),
      (195, 204, 65316, 4187471),
      (204, 235, 65351, 4430948),
      (235, 257, 65351, 4430948)]),
    (1006, 1013, [
      (1, 7, 11974, 74402),
      (7, 40, 63691, 1194058),
      (40, 81, 64929, 2615898),
      (81, 123, 65204, 3575403),
      (123, 153, 65281, 3986187),
      (153, 172, 65313, 4186281),
      (172, 183, 65328, 4287203),
      (183, 190, 65336, 4343056),
      (190, 196, 65343, 4393143),
      (196, 203, 65350, 4444405),
      (203, 224, 65369, 4589811),
      (224, 259, 65370, 4597729)]),
    (1013, 1021, [
      (1, 7, 12069, 74500),
      (7, 41, 64354, 2227770),
      (41, 83, 65124, 6343061),
      (83, 127, 65297, 10915791),
      (127, 157, 65331, 12721933),
      (157, 176, 65368, 15518100),
      (176, 187, 65370, 15704754),
      (187, 195, 65379, 16603546),
      (195, 202, 65386, 17377173),
      (202, 217, 65391, 17975496),
      (217, 261, 65400, 19163342)]),
    (1021, 1024, [
      (1, 8, 13834, 76163),
      (8, 44, 65241, 8848544),
      (44, 87, 65431, 24813468),
      (87, 135, 65476, 43404202),
      (135, 167, 65488, 54248797),
      (167, 188, 65493, 60553794),
      (188, 207, 65497, 66761791),
      (207, 248, 65504, 81360285),
      (248, 261, 65504, 81360285)])]


/-- The global check: the `η`-cells chain from `a` to `1024`, and each cell passes. -/
@[expose] def etaChain : ℕ → List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)) → Bool
  | a, [] => Nat.beq a 1024
  | a, d :: ds => Nat.beq a d.1 && Nat.blt d.1 d.2.1 && Nat.ble d.2.1 1024 &&
      cellCheck d.1 d.2.1 d.2.2 && etaChain d.2.1 ds

/-- **The Regime 2 certificate**, checked by the kernel. -/
theorem certData0431_check : etaChain 507 certData0431 = true := by
  decide +kernel

theorem etaChain_cover : ∀ (ds : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))) (a : ℕ),
    etaChain a ds = true → ∀ η : ℝ, (a : ℝ) / 1024 < η → η ≤ 1 →
    ∃ d ∈ ds, (d.1 : ℝ) / 1024 < η ∧ η ≤ (d.2.1 : ℝ) / 1024 ∧ d.1 < d.2.1 ∧ d.2.1 ≤ 1024 ∧
      cellCheck d.1 d.2.1 d.2.2 = true := by
  intro ds
  induction ds with
  | nil =>
    intro a h η h1 h2
    simp only [etaChain] at h
    have : a = 1024 := Nat.eq_of_beq_eq_true h
    subst this
    norm_num at h1
    linarith
  | cons d ds ih =>
    intro a h η h1 h2
    simp only [etaChain, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨ha, hAB⟩, hB⟩, hc⟩, hrest⟩ := h
    have ha' : a = d.1 := Nat.eq_of_beq_eq_true ha
    by_cases hη : η ≤ (d.2.1 : ℝ) / 1024
    · exact ⟨d, List.mem_cons_self .., by rw [← ha']; exact h1, hη, hAB, hB, hc⟩
    · obtain ⟨d', hd', r1, r2, r3, r4, r5⟩ := ih d.2.1 hrest η (not_le.1 hη) h2
      exact ⟨d', List.mem_cons_of_mem _ hd', r1, r2, r3, r4, r5⟩

/-- **Regime 2 from the certificate**: for `η ∈ (507/1024, 1]` and `x ∈ (1/64, C_* η]`, there are an
`η`-cell and a range whose check passes. -/
theorem exists_range_check {η x : ℝ} (hη1 : 507 / 1024 < η) (hη2 : η ≤ 1) (hx1 : 1 / 64 < x)
    (hx2 : x ≤ 1019 / 250 * η) :
    ∃ A B K0 K1 cN LN : ℕ, (A : ℝ) / 1024 < η ∧ η ≤ (B : ℝ) / 1024 ∧ A < B ∧ B ≤ 1024 ∧
      (K0 : ℝ) / 64 < x ∧ x ≤ (K1 : ℝ) / 64 ∧
      rangeCheck A B K0 K1 cN LN (cstate A B K0) = true := by
  obtain ⟨d, -, h1, h2, h3, h4, h5⟩ := etaChain_cover certData0431 507 certData0431_check η
    (by norm_num; linarith) hη2
  simp only [cellCheck, Bool.and_eq_true] at h5
  obtain ⟨hch, hrun⟩ := h5
  obtain ⟨q, hq, hq1, hq2⟩ := chainOK_cover d.2.1 d.2.2 1 hch x (by norm_num; linarith) (by
    have : 1019 / 250 * η ≤ 1019 / 250 * ((d.2.1 : ℝ) / 1024) := by linarith
    linarith)
  exact ⟨d.1, d.2.1, q.1, q.2.1, q.2.2.1, q.2.2.2, h1, h2, h3, h4, hq1, hq2,
    runCell_sound d.1 d.2.1 400 0 d.2.2 hrun q hq⟩

end GlobalCert

/-! ### The single-row bound with `C_spike = 3` -/

section MainBound31

theorem card_le_of_le31 {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.card ≤ ν.card :=
  card_le_card fun _x hx => (YoungDiagram.mem_cells _).2 (h ((YoungDiagram.mem_cells _).1 hx))

theorem card_le_colLen_mul_rowLen (Λ : YoungDiagram) : Λ.card ≤ Λ.colLen 0 * Λ.rowLen 0 := by
  have hsub : Λ.cells ⊆ range (Λ.colLen 0) ×ˢ range (Λ.rowLen 0) := by
    rintro ⟨a, b⟩ h
    rw [YoungDiagram.mem_cells] at h
    rw [mem_product, mem_range, mem_range]
    exact ⟨YoungDiagram.mem_iff_lt_colLen.1 (Λ.up_left_mem le_rfl (Nat.zero_le b) h),
      YoungDiagram.mem_iff_lt_rowLen.1 (Λ.up_left_mem (Nat.zero_le a) le_rfl h)⟩
  have := card_le_card hsub
  rwa [card_product, card_range, card_range] at this

/-- **Key reduction with the cap**: for `0 < c < 1`,
`f^{ν/(r)}/f^ν ≤ (N^{\underline r})⁻¹ (∏_{j<r} g_j) c^{-r} ∏_{i < D} (1 - c y_i)⁻¹`. -/
theorem skew_div_le_sep31 {Λ ν : YoungDiagram} (hν : ν ≤ Λ) {H : ℕ} (hH : Λ.colLen 0 = H)
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (hHpos : 0 < H)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ ν.rowLen 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
        (sytCount ν : ℝ) ≤
      ((ν.card.descFactorial r : ℕ) : ℝ)⁻¹ * ((∏ j ∈ range r, gSep31 Λ.card H j) *
        (c⁻¹ ^ r * ∏ i ∈ range (capRows Λ.card H r), (1 - c * ySep31 Λ H i)⁻¹)) := by
  have hμ : YoungDiagram.ofPartition (Nat.Partition.indiscrete r) ≤ ν := by
    intro u hu
    rw [mem_ofPartition_indiscrete] at hu
    obtain ⟨a, b⟩ := u
    simp only at hu
    obtain ⟨rfl, hb⟩ := hu
    exact YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have hkey := sum_excitedDiagrams_mul_sytCount ν
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete r))
  rw [card_ofPartition_indiscrete] at hkey
  have hf : (sytCount ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sytCount_pos ν).ne'
  have hD : ((ν.card.descFactorial r : ℕ) : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 ?_).ne'
    have := succ_mul_rowLen_le_card ν 0
    omega
  have heq : (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
      (sytCount ν : ℝ) = ((ν.card.descFactorial r : ℕ) : ℝ)⁻¹ *
        ∑ E ∈ excitedDiagrams ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)),
          ∏ u ∈ E, (hookLength ν u : ℝ) := by
    field_simp
    linarith [hkey]
  rw [heq]
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hrow0 : (r : ℝ) ≤ Λ.rowLen 0 := by
    exact_mod_cast hr.trans (rowLen_le_of_le31 hν 0)
  refine mul_le_mul_of_nonneg_left (sum_excited_row_le_rows _ _ (fun j hj => ?_)
    (fun E hE u hu => lt_capRows_of_mem_excited hν hH hsq hr1 hE hu) (fun i hi => ?_)
    (fun i j _ h => hookLength_le_sep31 hν hH hsq hHpos hwid i j h) hc0 fun i hi => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  · unfold gSep31
    have := mSep31_nonneg Λ.card H j
    have : ((j : ℝ) + 1) ≤ r := by exact_mod_cast (show j + 1 ≤ r by omega)
    linarith
  · have hiH : i < H := lt_of_lt_of_le hi (capRows_le _ _ _)
    unfold ySep31
    have h1 : (H : ℝ) ≤ Λ.rowLen i := by exact_mod_cast hsq i hiH
    have h2 : (i : ℝ) + 1 ≤ H := by exact_mod_cast hiH
    exact div_nonneg (by linarith) (by positivity)
  · have hy : ySep31 Λ H i ≤ 1 := by
      unfold ySep31
      rw [div_le_one (by positivity)]
      have : (Λ.rowLen i : ℝ) ≤ Λ.rowLen 0 := by exact_mod_cast Λ.rowLen_anti 0 i (Nat.zero_le _)
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have := mul_le_mul_of_nonneg_left hy hc0.le
    linarith

/-- **Regime 1** (`r ≤ √n / 64`) with `C_spike = 3`. -/
theorem regime1_bound31 {s : ℝ} (hs : 10 ^ 5 ≤ s) {n : ℕ} (hn : (n : ℝ) = s ^ 2) {r : ℕ}
    (hr0 : 1 ≤ r) (hr : (r : ℝ) ≤ s / 64) {H : ℝ} (hH0 : 0 < H) (hHs : H ≤ s) {δ : ℕ}
    (y : ℕ → ℝ) (hy0 : ∀ i < δ, 0 ≤ y i) (hy1 : ∀ i < δ, y i ≤ 1) (hp0 : 0 < ∑ i ∈ range δ, y i)
    (hp : 1269 / 250 * H * ∑ i ∈ range δ, y i ≤ n + H) (G : ℝ) (hG0 : 0 ≤ G)
    (hG : G ≤ (1269 / 250 * H) ^ r) (D : ℝ) (hD : (9989 / 10000 * (n : ℝ)) ^ r ≤ D) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (r.factorial : ℝ) *
      (D⁻¹ * (G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹))) ≤ (3 : ℝ) ^ r := by
  set p := ∑ i ∈ range δ, y i with hpdef
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrp : 0 < (r : ℝ) + p := by linarith
  set c := (r : ℝ) / (r + p) with hcdef
  have hc0 : 0 < c := div_pos (by linarith) hrp
  have hc1 : c < 1 := by rw [hcdef, div_lt_one hrp]; linarith
  refine ⟨c, hc0, hc1, ?_⟩
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < (n : ℝ) := by rw [hn]; positivity
  have hProd : ∏ i ∈ range δ, (1 - c * y i)⁻¹ ≤ Real.exp 1 ^ r := by
    calc ∏ i ∈ range δ, (1 - c * y i)⁻¹ ≤ ∏ i ∈ range δ, Real.exp (c * y i / (1 - c)) := by
          refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
          · have := hy1 i (mem_range.1 hi)
            have : c * y i ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0.le
            exact inv_nonneg.2 (by linarith)
          · refine inv_one_sub_le_exp (mul_nonneg hc0.le (hy0 i (mem_range.1 hi))) ?_ hc1
            simpa using mul_le_mul_of_nonneg_left (hy1 i (mem_range.1 hi)) hc0.le
      _ = Real.exp (c * p / (1 - c)) := by
          rw [← Real.exp_sum, hpdef, mul_sum, sum_div]
      _ = Real.exp 1 ^ r := by
          rw [← Real.exp_nat_mul, mul_one]
          congr 1
          have hp0' : p ≠ 0 := hp0.ne'
          have e : (r : ℝ) + p - r = p := by ring
          rw [hcdef]
          field_simp
          rw [e, div_self hp0']
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hA : 0 < (9989 / 10000 * (n : ℝ)) ^ r := by positivity
  have hcinv : c⁻¹ = ((r : ℝ) + p) / r := by rw [hcdef, inv_div]
  have hProd0 : 0 ≤ ∏ i ∈ range δ, (1 - c * y i)⁻¹ := prod_nonneg fun i hi => by
    have := hy1 i (mem_range.1 hi)
    have : c * y i ≤ c * 1 := mul_le_mul_of_nonneg_left this hc0.le
    exact inv_nonneg.2 (by linarith)
  calc (r.factorial : ℝ) * (D⁻¹ * (G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹)))
      ≤ (r : ℝ) ^ r * (((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ *
          ((1269 / 250 * H) ^ r * (c⁻¹ ^ r * Real.exp 1 ^ r))) := by
        have hD0 : 0 < D := lt_of_lt_of_le hA hD
        have h1 : D⁻¹ ≤ ((9989 / 10000 * (n : ℝ)) ^ r)⁻¹ := inv_anti₀ hA hD
        have h2 : G * (c⁻¹ ^ r * ∏ i ∈ range δ, (1 - c * y i)⁻¹) ≤
            (1269 / 250 * H) ^ r * (c⁻¹ ^ r * Real.exp 1 ^ r) :=
          mul_le_mul hG (mul_le_mul_of_nonneg_left hProd (by positivity))
            (mul_nonneg (by positivity) hProd0) (by positivity)
        have h3 := mul_le_mul h1 h2 (mul_nonneg hG0 (mul_nonneg (by positivity) hProd0))
          (inv_nonneg.2 hA.le)
        exact mul_le_mul hfac h3 (mul_nonneg (inv_nonneg.2 hD0.le)
          (mul_nonneg hG0 (mul_nonneg (by positivity) hProd0))) (by positivity)
    _ = (1269 / 250 * H * ((r : ℝ) + p) * Real.exp 1 / (9989 / 10000 * (n : ℝ))) ^ r := by
        have hr0' : (r : ℝ) ≠ 0 := by positivity
        rw [hcinv, ← inv_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        field_simp
    _ ≤ (3 : ℝ) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        rw [div_le_iff₀ (by positivity)]
        have he := Real.exp_one_lt_d9
        have he0 : 0 < Real.exp 1 := Real.exp_pos 1
        have hZ : 1269 / 250 * H * ((r : ℝ) + p) ≤ 1269 / 250 * s * (s / 64) + n + s := by
          have : 1269 / 250 * H * (r : ℝ) ≤ 1269 / 250 * s * (s / 64) := by
            apply mul_le_mul (by linarith) hr (by positivity) (by positivity)
          linarith
        have hZ0 : 0 ≤ 1269 / 250 * H * ((r : ℝ) + p) := by positivity
        calc 1269 / 250 * H * ((r : ℝ) + p) * Real.exp 1
            ≤ (1269 / 250 * s * (s / 64) + n + s) * 2.7182818286 := by
              apply mul_le_mul hZ he.le he0.le (by positivity)
          _ ≤ 3 * (9989 / 10000 * (n : ℝ)) := by
              rw [hn]
              nlinarith [mul_le_mul_of_nonneg_left hs hs0.le]


theorem rangeCheck_params {A B K0 K1 cN LN : ℕ} {st : CState}
    (h : rangeCheck A B K0 K1 cN LN st = true) : 0 < cN ∧ cN < 65536 ∧ 65536 ≤ LN ∧ 0 < A := by
  simp only [rangeCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hc0⟩, hc1⟩, hL⟩, -⟩, hA⟩, -⟩ := h
  exact ⟨hc0, hc1, hL, hA⟩


/-- The content weight against the envelope `h` of the `η`-cell. -/
theorem gSep31_div_le_hR {n H A B t : ℕ} {s : ℝ} (hs0 : 0 < s) (hn' : (n : ℝ) = s ^ 2)
    (hHH : H * H ≤ n) (hH0 : 0 < H) (hA1024 : A ≤ 1024) (hAη : (A : ℝ) / 1024 ≤ (H : ℝ) / s)
    (hHB : (H : ℝ) ≤ (B : ℝ) / 1024 * s) (ht1 : 1 ≤ t) (htC : (t : ℝ) ≤ 1019 / 250 * H)
    (hΔpos : H < t → 1 ≤ n - H * H) :
    0 < gSep31 n H (t - 1) ∧ gSep31 n H (t - 1) / s ≤ hR A B ((t : ℝ) / s) := by
  have hH0' : (0 : ℝ) < H := by exact_mod_cast hH0
  have ht : ((t - 1 : ℕ) : ℝ) + 1 = t := by rw [Nat.cast_sub ht1]; push_cast; ring
  have hmH := mSep31_le n H (t - 1)
  have hm0 := mSep31_nonneg n H (t - 1)
  have hg : gSep31 n H (t - 1) = 1019 / 250 * H + mSep31 n H (t - 1) - t := by
    unfold gSep31; rw [ht]
  have hΔnat : ((n - H * H : ℕ) : ℝ) = (n : ℝ) - H * H := by
    rw [Nat.cast_sub hHH]; push_cast; ring
  have ha0 : (0 : ℝ) ≤ (A : ℝ) / 1024 := by positivity
  have hW : (wOf A : ℝ) / 1048576 = 1 - ((A : ℝ) / 1024) ^ 2 := by rw [wOf_cast hA1024]; ring
  have hΔ : (n : ℝ) - H * H ≤ (wOf A : ℝ) / 1048576 * s ^ 2 := by
    have h1 : (H : ℝ) * H = ((H : ℝ) / s) ^ 2 * s ^ 2 := by field_simp
    rw [hW, hn', h1]
    have h2 : ((A : ℝ) / 1024) ^ 2 ≤ ((H : ℝ) / s) ^ 2 := pow_le_pow_left₀ ha0 hAη 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
    linarith
  constructor
  · rw [hg]
    by_cases htH : t ≤ H
    · have : mSep31 n H (t - 1) = H := by
        unfold mSep31; rw [ite_eq_left (by omega)]
      rw [this]
      have : (t : ℝ) ≤ H := by exact_mod_cast htH
      linarith
    · have hΔ1 := hΔpos (by omega)
      have : 0 < mSep31 n H (t - 1) := by
        unfold mSep31; rw [ite_eq_right (by omega)]
        refine lt_min hH0' (div_pos ?_ ?_)
        · exact_mod_cast (show 0 < n - H * H by omega)
        · exact_mod_cast (show 0 < t - 1 + 1 - H by omega)
      linarith
  · rw [hg]
    have hm : mSep31 n H (t - 1) / s ≤ (if (t : ℝ) / s ≤ (B : ℝ) / 1024 then (B : ℝ) / 1024 else
        min ((B : ℝ) / 1024) ((wOf A : ℝ) / 1048576 / ((t : ℝ) / s - (B : ℝ) / 1024))) := by
      have hmB : mSep31 n H (t - 1) / s ≤ (B : ℝ) / 1024 := by
        rw [div_le_iff₀ hs0]; linarith
      split_ifs with hts
      · exact hmB
      · refine le_min hmB ?_
        push Not at hts
        have hts' : (B : ℝ) / 1024 * s < t := by rwa [lt_div_iff₀ hs0] at hts
        have htH : (H : ℝ) < t := by linarith
        have htH' : H < t := by exact_mod_cast htH
        have hmle : mSep31 n H (t - 1) ≤ ((n - H * H : ℕ) : ℝ) / ((t - 1 + 1 - H : ℕ) : ℝ) := by
          unfold mSep31; rw [ite_eq_right (by omega)]; exact min_le_right _ _
        have ecast : ((t - 1 + 1 - H : ℕ) : ℝ) = (t : ℝ) - H := by
          have : t - 1 + 1 - H = t - H := by omega
          rw [this, Nat.cast_sub (by omega)]
        rw [ecast, hΔnat] at hmle
        have hpos1 : (0 : ℝ) < (t : ℝ) - H := by linarith
        have hpos3 : 0 < (t : ℝ) - (B : ℝ) / 1024 * s := by linarith
        rw [div_le_iff₀ hs0]
        have hW0 : (0 : ℝ) ≤ (wOf A : ℝ) / 1048576 * s ^ 2 :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg s)
        calc mSep31 n H (t - 1) ≤ ((n : ℝ) - H * H) / ((t : ℝ) - H) := hmle
          _ ≤ (wOf A : ℝ) / 1048576 * s ^ 2 / ((t : ℝ) - (B : ℝ) / 1024 * s) :=
              div_le_div₀ hW0 hΔ hpos3 (by linarith)
          _ = (wOf A : ℝ) / 1048576 / ((t : ℝ) / s - (B : ℝ) / 1024) * s := by
              field_simp
    have hCB : 1019 / 250 * (H : ℝ) / s ≤ 1019 / 250 * ((B : ℝ) / 1024) := by
      rw [div_le_iff₀ hs0]
      have := mul_le_mul_of_nonneg_left hHB (by norm_num : (0 : ℝ) ≤ 1019 / 250)
      linarith
    unfold hR
    have e2 : (1019 / 250 * (H : ℝ) + mSep31 n H (t - 1) - t) / s =
        1019 / 250 * (H : ℝ) / s + mSep31 n H (t - 1) / s - (t : ℝ) / s := by ring
    rw [e2]
    linarith

/-- The displacement cap in real form. -/
theorem capRows_real {n H r A B : ℕ} {s : ℝ} (hHH : H * H ≤ n)
    (hHB : (H : ℝ) ≤ (B : ℝ) / 1024 * s)
    (hΔ : (n : ℝ) - H * H ≤ (wOf A : ℝ) / 1048576 * s ^ 2) :
    ∀ i < capRows n H r, (i : ℝ) < (B : ℝ) / 1024 * s ∧
      ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ (wOf A : ℝ) / 1048576 * s ^ 2 := by
  have hΔnat : ((n - H * H : ℕ) : ℝ) = (n : ℝ) - H * H := by
    rw [Nat.cast_sub hHH]; push_cast; ring
  intro i hi
  obtain ⟨hiH, hcap⟩ := lt_capRows_iff'.1 hi
  refine ⟨lt_of_lt_of_le (by exact_mod_cast hiH) hHB, ?_⟩
  unfold capPred at hcap
  by_cases hri : H ≤ r + i
  · have hc' : (((i + 1) * (r + i - H) : ℕ) : ℝ) ≤ ((n - H * H : ℕ) : ℝ) := by
      exact_mod_cast hcap
    rw [hΔnat, Nat.cast_mul, Nat.cast_sub hri] at hc'
    push_cast at hc'
    have : ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ ((i : ℝ) + 1) * (r + i - H) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have h1 : (r : ℝ) + i < H := by exact_mod_cast not_le.1 hri
    have : ((i : ℝ) + 1) * (r + i - (B : ℝ) / 1024 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have : (0 : ℝ) ≤ (wOf A : ℝ) / 1048576 * s ^ 2 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (sq_nonneg s)
    linarith

/-- The rows against the certificate's row function. -/
theorem rows_bound31 {Λ : YoungDiagram} {H : ℕ} (hHpos : 0 < H) (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ)) (hHH : H * H ≤ Λ.card) {D : ℕ}
    (hD : D ≤ H) {A B : ℕ} (hA1024 : A ≤ 1024) (hApos : 0 < A) {s : ℝ} (hs0 : 0 < s)
    (hn' : (Λ.card : ℝ) = s ^ 2) (hAη : (A : ℝ) / 1024 ≤ (H : ℝ) / s)
    (hHB : (H : ℝ) ≤ (B : ℝ) / 1024 * s) {c L : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hL : 1 ≤ L) :
    ∑ i ∈ range D, -Real.log (1 - c * ySep31 Λ H i) ≤
      ∑ i ∈ range D, FR c L ((i : ℝ) / s / ((B : ℝ) / 1024)) +
        s * ((wOf A : ℝ) * 250 / (769 * 1024 * A)) * Real.log L := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hAr : (0 : ℝ) < A := by exact_mod_cast hApos
  have h1 := sum_neg_log_ySep31_le hHpos hsq hwid hHH hD hc0 hc1 hL
  refine h1.trans (add_le_add (sum_le_sum fun i _ => ?_) ?_)
  · refine FR_anti hc0.le hc1 (by linarith) (by positivity) ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hH0
    rw [mul_comm]; exact hHB
  · have hL0 : 0 ≤ Real.log L := Real.log_nonneg hL
    have hΔnat : ((Λ.card - H * H : ℕ) : ℝ) = (Λ.card : ℝ) - H * H := by
      rw [Nat.cast_sub hHH]; push_cast; ring
    rw [hΔnat, mul_comm (Real.log L)]
    refine mul_le_mul_of_nonneg_right ?_ hL0
    set η := (H : ℝ) / s with hη
    have hH_eq : (H : ℝ) = η * s := by rw [hη]; field_simp
    have hη0 : 0 < η := by positivity
    set a := (A : ℝ) / 1024 with ha
    have ha0 : 0 < a := by positivity
    have hW : (wOf A : ℝ) = 1048576 * (1 - a ^ 2) := by rw [wOf_cast hA1024, ha]; ring
    rw [hn', hH_eq, hW]
    have e1 : (s ^ 2 - η * s * (η * s)) / (769 / 250 * (η * s)) = s * ((1 - η ^ 2) / η) *
      (250 / 769) := by
      field_simp
    have e2 : s * (1048576 * (1 - a ^ 2) * 250 / (769 * 1024 * A)) = s * ((1 - a ^ 2) / a) *
      (250 / 769) := by
      rw [ha]; field_simp; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hs0.le
    rw [div_le_div_iff₀ hη0 ha0]
    have hAη' : a ≤ η := hAη
    nlinarith [mul_nonneg (sub_nonneg.2 hAη') (by positivity : (0 : ℝ) ≤ 1 + a * η)]

/-- `r! ∏_{j < r} g_j = n^r (T c)^r exp(∑_t log(ψ_t / (T c)))` for positive `ψ_t = t g_{t-1}/n`. -/
theorem factorial_mul_prod_gSep31 {n H r : ℕ} (hn0 : (0 : ℝ) < n) {Tc : ℝ} (hTc : 0 < Tc)
    (hψ : ∀ t ∈ Ioc 0 r, 0 < (t : ℝ) * gSep31 n H (t - 1) / n) :
    (r.factorial : ℝ) * ∏ j ∈ range r, gSep31 n H j = (n : ℝ) ^ r * (Tc ^ r *
      Real.exp (∑ t ∈ Ioc 0 r, Real.log ((t : ℝ) * gSep31 n H (t - 1) / n / Tc))) := by
  have h1 : (r.factorial : ℝ) * ∏ j ∈ range r, gSep31 n H j =
      ∏ t ∈ Ioc 0 r, ((t : ℝ) * gSep31 n H (t - 1)) := by
    rw [prod_Ioc_zero_eq_prod_range, ← prod_range_add_one_eq_factorial, Nat.cast_prod,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    push_cast
    simp
  rw [h1, Real.exp_sum]
  have h2 : ∀ t ∈ Ioc 0 r, Real.exp (Real.log ((t : ℝ) * gSep31 n H (t - 1) / n / Tc)) =
      (t : ℝ) * gSep31 n H (t - 1) / n / Tc := fun t ht => Real.exp_log (div_pos (hψ t ht) hTc)
  have e : ∏ t ∈ Ioc 0 r, ((t : ℝ) * gSep31 n H (t - 1) / n / Tc) =
      (∏ t ∈ Ioc 0 r, ((t : ℝ) * gSep31 n H (t - 1))) / ((n : ℝ) ^ r * Tc ^ r) := by
    rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, Nat.card_Ioc, Nat.sub_zero,
      div_div]
  rw [prod_congr rfl h2, e]
  have hn' : (n : ℝ) ^ r ≠ 0 := pow_ne_zero _ hn0.ne'
  have hT' : Tc ^ r ≠ 0 := pow_ne_zero _ hTc.ne'
  field_simp

/-- The final assembly of Regime 2. -/
theorem final_bound31 {r : ℕ} {n Dd G P c S1 S2 : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hD : (9989 / 10000 * n) ^ r ≤ Dd)
    (hG : (r.factorial : ℝ) * G = n ^ r * ((29967 / 10000 * c) ^ r * Real.exp S1))
    (hP0 : 0 ≤ P) (hP : P ≤ Real.exp S2) (hS : S1 + S2 ≤ 0) :
    (r.factorial : ℝ) * (Dd⁻¹ * (G * (c⁻¹ ^ r * P))) ≤ 3 ^ r := by
  have hA : 0 < (9989 / 10000 * n) ^ r := by positivity
  have hDd : 0 < Dd := lt_of_lt_of_le hA hD
  have e : (r.factorial : ℝ) * (Dd⁻¹ * (G * (c⁻¹ ^ r * P))) =
      Dd⁻¹ * ((r.factorial : ℝ) * G) * c⁻¹ ^ r * P := by ring
  rw [e, hG]
  have hc' : c⁻¹ ^ r * c ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  have e2 : Dd⁻¹ * (n ^ r * ((29967 / 10000 * c) ^ r * Real.exp S1)) * c⁻¹ ^ r * P =
      Dd⁻¹ * (3 * (9989 / 10000 * n)) ^ r * (Real.exp S1 * P) := by
    have e3 : (3 * (9989 / 10000 * n)) ^ r = n ^ r * (29967 / 10000) ^ r := by
      rw [← mul_pow]; congr 1; ring
    rw [e3, mul_pow]
    calc Dd⁻¹ * (n ^ r * ((29967 / 10000) ^ r * c ^ r * Real.exp S1)) * c⁻¹ ^ r * P
        = Dd⁻¹ * (n ^ r * (29967 / 10000) ^ r) * (Real.exp S1 * P) * (c⁻¹ ^ r * c ^ r) := by ring
      _ = _ := by rw [hc', mul_one]
  rw [e2]
  have h1 : Real.exp S1 * P ≤ 1 := by
    calc Real.exp S1 * P ≤ Real.exp S1 * Real.exp S2 :=
          mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
      _ = Real.exp (S1 + S2) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.2 hS
  have h2 : Dd⁻¹ * (3 * (9989 / 10000 * n)) ^ r ≤ 3 ^ r := by
    rw [mul_pow, ← mul_assoc, mul_comm Dd⁻¹, mul_assoc]
    calc (3 : ℝ) ^ r * (Dd⁻¹ * (9989 / 10000 * n) ^ r) ≤ 3 ^ r * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [inv_mul_le_iff₀ hDd]; linarith
      _ = 3 ^ r := mul_one _
  have h3 : 0 ≤ Real.exp S1 * P := mul_nonneg (Real.exp_pos _).le hP0
  calc Dd⁻¹ * (3 * (9989 / 10000 * n)) ^ r * (Real.exp S1 * P)
      ≤ Dd⁻¹ * (3 * (9989 / 10000 * n)) ^ r * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 3 ^ r := by rw [mul_one]; exact h2

/-- Common facts about the row weights `y_i` and the content weights `g_j`. -/
theorem ySep31_facts {Λ : YoungDiagram} {H : ℕ} (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ)) (hHpos : 0 < H) :
    (∀ i < H, ((Λ.rowLen i : ℝ) + H - 2 * i) = 1269 / 250 * H * ySep31 Λ H i) ∧
    (∀ i < H, 0 < (Λ.rowLen i : ℝ) + H - 2 * i) ∧ (∀ i < H, 0 < ySep31 Λ H i) ∧
    (∀ i, ySep31 Λ H i ≤ 1) := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hyA : ∀ i < H, ((Λ.rowLen i : ℝ) + H - 2 * i) = 1269 / 250 * H * ySep31 Λ H i :=
    fun i _ => by simp only [ySep31]; field_simp
  have hyA0 : ∀ i < H, 0 < (Λ.rowLen i : ℝ) + H - 2 * i := fun i hi => by
    have h1 : (H : ℝ) ≤ Λ.rowLen i := by exact_mod_cast hsq i hi
    have h2 : (i : ℝ) + 1 ≤ H := by exact_mod_cast hi
    linarith
  refine ⟨hyA, hyA0, fun i hi => ?_, fun i => ?_⟩
  · have := hyA0 i hi
    rw [hyA i hi] at this
    exact pos_of_mul_pos_right this (by positivity)
  · simp only [ySep31]
    rw [div_le_one (by positivity)]
    have : (Λ.rowLen i : ℝ) ≤ Λ.rowLen 0 := by exact_mod_cast Λ.rowLen_anti 0 i (Nat.zero_le _)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith

theorem gSep31_nonneg_le {n H r : ℕ} (hrC : (r : ℝ) ≤ 1019 / 250 * H) {j : ℕ} (hj : j < r) :
    0 ≤ gSep31 n H j ∧ gSep31 n H j ≤ 1269 / 250 * (H : ℝ) := by
  unfold gSep31
  have := mSep31_nonneg n H j
  have := mSep31_le n H j
  have : ((j : ℝ) + 1) ≤ r := by exact_mod_cast (show j + 1 ≤ r by omega)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor <;> linarith

/-- **Regime 1** for the main theorem (`r ≤ √n / 64`). -/
theorem regime1_exists31 {Λ : YoungDiagram} {H : ℕ}
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ))
    (hHpos : 0 < H) {s : ℝ} (hs : 10 ^ 5 ≤ s) (hn' : (Λ.card : ℝ) = s ^ 2) (hHs : (H : ℝ) ≤ s)
    {r : ℕ} (hr1 : 1 ≤ r) (hrC : (r : ℝ) ≤ 1019 / 250 * H) (hreg : (r : ℝ) ≤ s / 64)
    (hD1 : 1 ≤ capRows Λ.card H r) {Dd : ℝ} (hD : (9989 / 10000 * (Λ.card : ℝ)) ^ r ≤ Dd) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (r.factorial : ℝ) * (Dd⁻¹ * ((∏ j ∈ range r, gSep31 Λ.card H j) *
      (c⁻¹ ^ r * ∏ i ∈ range (capRows Λ.card H r), (1 - c * ySep31 Λ H i)⁻¹))) ≤ 3 ^ r := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  obtain ⟨hyA, hyA0, hypos, hy1⟩ := ySep31_facts hsq hwid hHpos
  have hDH := capRows_le Λ.card H r
  have hG0 : 0 ≤ ∏ j ∈ range r, gSep31 Λ.card H j :=
    prod_nonneg fun j hj => (gSep31_nonneg_le hrC (mem_range.1 hj)).1
  have hG : ∏ j ∈ range r, gSep31 Λ.card H j ≤ (1269 / 250 * (H : ℝ)) ^ r := by
    calc ∏ j ∈ range r, gSep31 Λ.card H j ≤ ∏ _j ∈ range r, (1269 / 250 * (H : ℝ)) :=
          prod_le_prod₀ (fun j hj => (gSep31_nonneg_le hrC (mem_range.1 hj)).1)
            fun j hj => (gSep31_nonneg_le hrC (mem_range.1 hj)).2
      _ = _ := by rw [prod_const, card_range]
  have hy0 : ∀ i < capRows Λ.card H r, 0 ≤ ySep31 Λ H i := fun i hi =>
    (hypos i (lt_of_lt_of_le hi hDH)).le
  have hp0 : 0 < ∑ i ∈ range (capRows Λ.card H r), ySep31 Λ H i :=
    lt_of_lt_of_le (hypos 0 hHpos)
      (single_le_sum (fun i hi => hy0 i (mem_range.1 hi)) (mem_range.2 hD1))
  have hp : 1269 / 250 * (H : ℝ) * ∑ i ∈ range (capRows Λ.card H r), ySep31 Λ H i ≤
      Λ.card + H := by
    rw [mul_sum]
    calc ∑ i ∈ range (capRows Λ.card H r), 1269 / 250 * (H : ℝ) * ySep31 Λ H i
        = ∑ i ∈ range (capRows Λ.card H r), ((Λ.rowLen i : ℝ) + H - 2 * i) :=
          sum_congr rfl fun i hi => (hyA i (lt_of_lt_of_le (mem_range.1 hi) hDH)).symm
      _ ≤ ∑ i ∈ range H, ((Λ.rowLen i : ℝ) + H - 2 * i) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hDH) fun i hi _ =>
            (hyA0 i (mem_range.1 hi)).le
      _ ≤ Λ.card + H := by
          rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
            sum_range_two_mul_cast]
          have h1 : ((∑ i ∈ range H, Λ.rowLen i : ℕ) : ℝ) ≤ Λ.card := by
            exact_mod_cast sum_rowLen_le_card Λ H
          push_cast at h1
          have e : (H : ℝ) * H - H * ((H : ℝ) - 1) = H := by ring
          linarith
  exact regime1_bound31 hs hn' hr1 hreg hH0 hHs (ySep31 Λ H) hy0 (fun i _ => hy1 i) hp0 hp _
    hG0 hG Dd hD

/-- **Regime 2** for the main theorem (`r > √n / 64`), from the kernel-checked certificate. -/
theorem regime2_exists31 {Λ : YoungDiagram} {H : ℕ} (hH : Λ.colLen 0 = H)
    (hHH : H * H ≤ Λ.card) (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ 1019 / 250 * (H : ℝ)) (hHpos : 0 < H) {s : ℝ}
    (hs : 10 ^ 5 ≤ s) (hn' : (Λ.card : ℝ) = s ^ 2) (hHs : (H : ℝ) ≤ s) {r : ℕ}
    (hrΛ : r ≤ Λ.rowLen 0) (hrC : (r : ℝ) ≤ 1019 / 250 * H) (hreg : s / 64 < r) {Dd : ℝ}
    (hD : (9989 / 10000 * (Λ.card : ℝ)) ^ r ≤ Dd) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (r.factorial : ℝ) * (Dd⁻¹ * ((∏ j ∈ range r, gSep31 Λ.card H j) *
      (c⁻¹ ^ r * ∏ i ∈ range (capRows Λ.card H r), (1 - c * ySep31 Λ H i)⁻¹))) ≤ 3 ^ r := by
  set n := Λ.card with hndef
  have hs0 : 0 < s := by linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hn0 : (0 : ℝ) < n := by rw [hn']; positivity
  obtain ⟨-, -, hypos, hy1⟩ := ySep31_facts hsq hwid hHpos
  have hDH := capRows_le n H r
  set η := (H : ℝ) / s with hη
  have hcardH : (n : ℝ) ≤ H * Λ.rowLen 0 := by
    have := card_le_colLen_mul_rowLen Λ
    rw [hH] at this
    exact_mod_cast this
  have hη1 : 507 / 1024 < η := by
    have h1 : (n : ℝ) ≤ 1019 / 250 * ((H : ℝ) * H) := by
      have := mul_le_mul_of_nonneg_left hwid hH0.le
      linarith
    rw [hη, lt_div_iff₀ hs0]
    by_contra hcon
    push Not at hcon
    have h2 := mul_self_le_mul_self (by positivity) hcon
    have h3 : (0 : ℝ) < s * s := by positivity
    rw [hn'] at h1
    nlinarith
  have hη2 : η ≤ 1 := by rw [hη, div_le_one hs0]; exact hHs
  have hx1 : 1 / 64 < (r : ℝ) / s := by rw [lt_div_iff₀ hs0]; linarith
  have hx2 : (r : ℝ) / s ≤ 1019 / 250 * η := by
    rw [hη, div_le_iff₀ hs0]
    have : 1019 / 250 * ((H : ℝ) / s) * s = 1019 / 250 * H := by field_simp
    rw [this]; exact hrC
  obtain ⟨A, B, K0, K1, cN, LN, hAη, hηB, hAB, hB1024, hK0x, hxK1, hchk⟩ :=
    exists_range_check hη1 hη2 hx1 hx2
  obtain ⟨hc0, hc1, hL, hApos⟩ := rangeCheck_params hchk
  have hA1024 : A ≤ 1024 := by omega
  have hB0 : 0 < B := by omega
  set c : ℝ := (cN : ℝ) / 65536 with hc
  set L : ℝ := (LN : ℝ) / 65536 with hLdef
  have hc0' : 0 < c := div_pos (by exact_mod_cast hc0) (by norm_num)
  have hc1' : c < 1 := by rw [hc, div_lt_one (by norm_num)]; exact_mod_cast hc1
  have hL1 : 1 ≤ L := by
    rw [hLdef, le_div_iff₀ (by norm_num), one_mul]; exact_mod_cast hL
  refine ⟨c, hc0', hc1', ?_⟩
  have hHB : (H : ℝ) ≤ (B : ℝ) / 1024 * s := by
    have := mul_le_mul_of_nonneg_right hηB hs0.le
    rwa [hη, div_mul_cancel₀ _ hs0.ne'] at this
  have hAη' : (A : ℝ) / 1024 ≤ (H : ℝ) / s := hAη.le
  have hΔpos : ∀ t, H < t → t ≤ r → 1 ≤ n - H * H := fun t htH htr => by
    have hmemt : (0, Λ.rowLen 0 - 1) ∈ Λ := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h1 := sq_add_rect_le_card hsq hmemt
    have : 1 ≤ (0 + 1) * (Λ.rowLen 0 - 1 + 1 - H) := by
      rw [zero_add, one_mul]; omega
    omega
  set ψ : ℕ → ℝ := fun t => (t : ℝ) * gSep31 n H (t - 1) / n with hψdef
  have hψ : ∀ t : ℕ, 1 ≤ t → t ≤ r → 0 < ψ t ∧ ψ t ≤ (t : ℝ) / s * hR A B ((t : ℝ) / s) := by
    intro t ht1 ht2
    obtain ⟨hg0, hg1⟩ := gSep31_div_le_hR hs0 hn' hHH hHpos hA1024 hAη' hHB ht1
        ((Nat.cast_le.2 ht2).trans hrC) (fun h => hΔpos t h ht2)
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
    refine ⟨div_pos (mul_pos ht0 hg0) hn0, ?_⟩
    have e : ψ t = (t : ℝ) / s * (gSep31 n H (t - 1) / s) := by
      change (t : ℝ) * gSep31 n H (t - 1) / n = _
      rw [hn']; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hg1 (div_nonneg ht0.le hs0.le)
  have hΔ : (n : ℝ) - H * H ≤ (wOf A : ℝ) / 1048576 * s ^ 2 := by
    have ha0 : (0 : ℝ) ≤ (A : ℝ) / 1024 := by positivity
    have hW : (wOf A : ℝ) / 1048576 = 1 - ((A : ℝ) / 1024) ^ 2 := by
      rw [wOf_cast hA1024]; ring
    have h1 : (H : ℝ) * H = ((H : ℝ) / s) ^ 2 * s ^ 2 := by field_simp
    rw [hW, hn', h1]
    have h2 : ((A : ℝ) / 1024) ^ 2 ≤ ((H : ℝ) / s) ^ 2 := pow_le_pow_left₀ ha0 hAη' 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
    linarith
  have hDcap := capRows_real (r := r) hHH hHB hΔ
  have hr1' : (K0 : ℝ) / 64 * s ≤ r := by
    have := (lt_div_iff₀ hs0).1 hK0x; linarith
  have hr2' : (r : ℝ) ≤ (K1 : ℝ) / 64 * s := (div_le_iff₀ hs0).1 hxK1
  have hsound := rangeCheck_sound hA1024 hB0 hB1024 hchk hs hr1' hr2' ψ hψ hDcap
  have hrows := rows_bound31 hHpos hsq hwid hHH hDH hA1024 hApos hs0 hn' hAη' hHB hc0' hc1' hL1
  have hTc : (0 : ℝ) < 29967 / 10000 * c := mul_pos (by norm_num) hc0'
  have hψpos : ∀ t ∈ Ioc 0 r, 0 < (t : ℝ) * gSep31 n H (t - 1) / n := fun t ht => by
    rw [mem_Ioc] at ht
    exact (hψ t ht.1 ht.2).1
  have hG := factorial_mul_prod_gSep31 (H := H) hn0 hTc hψpos
  have hzi : ∀ i ∈ range (capRows n H r), 0 < 1 - c * ySep31 Λ H i := fun i hi => by
    have h1 := hy1 i
    have := mul_le_mul_of_nonneg_left h1 hc0'.le
    linarith
  have hP : ∏ i ∈ range (capRows n H r), (1 - c * ySep31 Λ H i)⁻¹ =
      Real.exp (∑ i ∈ range (capRows n H r), -Real.log (1 - c * ySep31 Λ H i)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i hi => ?_
    rw [Real.exp_neg, Real.exp_log (hzi i hi)]
  refine final_bound31 hn0 hc0' hD hG
    (prod_nonneg fun i hi => (inv_pos.2 (hzi i hi)).le) (le_of_eq hP) ?_
  have e : ∑ t ∈ Ioc 0 r, Real.log ((t : ℝ) * gSep31 n H (t - 1) / n / (29967 / 10000 * c)) =
      ∑ t ∈ Ioc 0 r, Real.log (ψ t / (29967 / 10000 * c)) := rfl
  rw [e]
  linarith

end MainBound31

end Sharp0431

open Sharp0431

/-! ### The main theorems -/

/-- **Height-parametrized single-row Naruse bound (`C_spike = 3`)**: for
`n ≥ 10^10`, a diagram `Λ` with `|Λ| = n` and height `H` that contains the `H × H` square and has
width at most `C_* H` (`C_* = 4.076`), every `ν ⊆ Λ` with `|ν| ≥ 0.999 n` and every
`1 ≤ r ≤ ν₁`, `f^{ν/(r)} / f^ν ≤ 3^r / r!`. -/
theorem skewSYTCount_row_div_le_0431 {n : ℕ} (hn : 10 ^ 10 ≤ n) (Λ : YoungDiagram)
    (hΛ : Λ.card = n) {H : ℕ} (hH : Λ.colLen 0 = H) (hHH : H * H ≤ n)
    (hsq : ∀ i < H, H ≤ Λ.rowLen i) (hwid : (Λ.rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * (H : ℝ))
    (ν : YoungDiagram) (hν : ν ≤ Λ) {N : ℕ} (hνN : ν.card = N)
    (hN : (999 : ℝ) / 1000 * n ≤ N) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ ν.rowLen 0) :
    (skewSYTCount ν (YoungDiagram.ofPartition (Nat.Partition.indiscrete r)) : ℝ) /
        (sytCount ν : ℝ) ≤ ((3 : ℝ) ^ r) / (r.factorial : ℝ) := by
  subst hΛ
  obtain ⟨s, hs, hn'⟩ : ∃ s : ℝ, 10 ^ 5 ≤ s ∧ (Λ.card : ℝ) = s ^ 2 := by
    refine ⟨Real.sqrt Λ.card, ?_, (Real.sq_sqrt (Nat.cast_nonneg _)).symm⟩
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    have : ((10 ^ 10 : ℕ) : ℝ) ≤ Λ.card := by exact_mod_cast hn
    push_cast at this
    linarith
  have hs0 : 0 < s := by linarith
  have hmem0 : (0, r - 1) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  have hmemΛ : (0, r - 1) ∈ Λ := hν hmem0
  have hHpos : 0 < H := by have := lt_of_mem_colLen hH hmemΛ; omega
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hHH' : (H : ℝ) * H ≤ Λ.card := by exact_mod_cast hHH
  have hHs : (H : ℝ) ≤ s := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self hs0.le h
    rw [hn'] at hHH'
    nlinarith
  have hrΛ : r ≤ Λ.rowLen 0 := hr2.trans (rowLen_le_of_le31 hν 0)
  have hrC : (r : ℝ) ≤ 1019 / 250 * H := (Nat.cast_le.2 hrΛ).trans hwid
  have hr3 : (r : ℝ) ≤ 1019 / 250 * s := hrC.trans (by linarith)
  have hD := descFactorial_ge (N := ν.card) hs hn' (by rw [hνN]; exact hN) hr3
  have hD1 : 1 ≤ capRows Λ.card H r := by
    have h1 := sq_add_rect_le_card hsq hmemΛ
    have : capPred Λ.card H r 0 := by
      unfold capPred
      have e : r - 1 + 1 - H = r + 0 - H := by omega
      rw [e] at h1
      omega
    exact (lt_capRows_iff hHpos).2 this
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [le_div_iff₀ hfac]
  obtain ⟨c, hc0, hc1, hb⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (r.factorial : ℝ) *
      (((ν.card.descFactorial r : ℕ) : ℝ)⁻¹ * ((∏ j ∈ range r, gSep31 Λ.card H j) *
        (c⁻¹ ^ r * ∏ i ∈ range (capRows Λ.card H r), (1 - c * ySep31 Λ H i)⁻¹))) ≤ 3 ^ r := by
    by_cases hreg : (r : ℝ) ≤ s / 64
    · exact regime1_exists31 hsq hwid hHpos hs hn' hHs hr1 hrC hreg hD1 hD
    · exact regime2_exists31 hH hHH hsq hwid hHpos hs hn' hHs hrΛ hrC (not_le.1 hreg) hD
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (skew_div_le_sep31 hν hH hsq hHpos hwid hr1 hr2 hc0 hc1)
    hfac.le).trans hb

/-! ### The spike bound with `C_spike = 3` -/

section Spike31

/-- **One-step bound** with `C_spike = 3`: for `ν ⊆ Λ` with `|ν| ≥ 0.999 n`, the total strip
coefficient for strips of length `N - m` is at most `3^{N-m} / (N-m)!`. -/
theorem re_sum_stripCoeff_le_0431 {n : ℕ} (hn : 10 ^ 10 ≤ n) (Λ : YoungDiagram) (hΛ : Λ.card = n)
    {H : ℕ} (hH : Λ.colLen 0 = H) (hHH : H * H ≤ n) (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * (H : ℝ)) {N : ℕ} (ν : Nat.Partition N)
    (hν : YoungDiagram.ofPartition ν ≤ Λ) (hN1 : (999 : ℝ) / 1000 * n ≤ N) {m : ℕ}
    (hm : m ≤ N) :
    (∑ α : Nat.Partition m, stripCoeff ν α).re ≤ (3 : ℝ) ^ (N - m) / ((N - m).factorial : ℝ) := by
  by_cases hr : N - m ≤ (YoungDiagram.ofPartition ν).rowLen 0
  · rw [sum_stripCoeff_eq_skewSYTCount hm ν]
    have hre : ((skewSYTCount (YoungDiagram.ofPartition ν)
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete (N - m))) : ℂ) /
          (sytCount (YoungDiagram.ofPartition ν) : ℂ)).re =
        (skewSYTCount (YoungDiagram.ofPartition ν)
          (YoungDiagram.ofPartition (Nat.Partition.indiscrete (N - m))) : ℝ) /
            (sytCount (YoungDiagram.ofPartition ν) : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hre]
    rcases Nat.eq_zero_or_pos (N - m) with h0 | hpos
    · rw [h0, ofPartition_indiscrete_zero, skewSYTCount_bot, div_self (Nat.cast_ne_zero.2
        (sytCount_pos _).ne')]
      simp
    · exact skewSYTCount_row_div_le_0431 hn Λ hΛ hH hHH hsq hwid _ hν
        (YoungDiagram.card_ofPartition ν) hN1 hpos hr
  · have h0 : ∑ α : Nat.Partition m, stripCoeff ν α = 0 :=
      sum_eq_zero fun α _ => by
        by_contra h0
        exact hr (stripCoeff_ne_zero ν α h0).2.2.2
    rw [h0, Complex.zero_re]
    positivity

/-- **Backward induction over the colours** with the one-step bound in `paper/paper.tex`;
every intermediate
diagram stays inside `Λ`. -/
theorem spikeSum_re_le_0431 {n : ℕ} (hn : 10 ^ 10 ≤ n) (Λ : YoungDiagram) (hΛ : Λ.card = n)
    {H : ℕ} (hH : Λ.colLen 0 = H) (hHH : H * H ≤ n) (hsq : ∀ i < H, H ≤ Λ.rowLen i)
    (hwid : (Λ.rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * (H : ℝ)) :
    ∀ (k N : ℕ) (ν : Nat.Partition N) (ρ : Fin k → ℝ), (∀ i, 0 ≤ ρ i) →
      YoungDiagram.ofPartition ν ≤ Λ →
      (999 : ℝ) / 1000 * n + k * Λ.rowLen 0 ≤ N →
      (spikeSum ν (Matrix.diagonal fun i => (ρ i : ℂ))).re ≤ Real.exp (3 * ∑ i, ρ i) := by
  intro k
  induction k with
  | zero =>
    intro N ν ρ _ _ _
    rw [spikeSum_fin_zero]
    simp
  | succ k ih =>
    intro N ν ρ hρ hνΛ hN
    set C : ℝ := 3 with hC
    set t := ρ (Fin.last k) with ht
    set E := Real.exp (C * ∑ i : Fin k, ρ (Fin.castSucc i)) with hE
    have hC0 : 0 ≤ C := by norm_num [hC]
    have ht0 : 0 ≤ t := hρ _
    have hR0 : (0 : ℝ) ≤ Λ.rowLen 0 := Nat.cast_nonneg _
    have hN1 : (999 : ℝ) / 1000 * n ≤ N := by
      push_cast at hN
      have : (0 : ℝ) ≤ ((k : ℝ) + 1) * Λ.rowLen 0 := by positivity
      linarith
    have hterm : ∀ m ∈ Finset.range (N + 1),
        ((ρ (Fin.last k) : ℂ) ^ (N - m) * ∑ α : Nat.Partition m, stripCoeff ν α *
          spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
          (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [re_stripCoeff_mul]
      have hgood : ∀ α : Nat.Partition m,
          (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re ≤
            (stripCoeff ν α).re * E := by
        intro α
        by_cases h0 : stripCoeff ν α = 0
        · rw [h0, Complex.zero_re, zero_mul, zero_mul]
        · obtain ⟨-, -, -, h3⟩ := stripCoeff_ne_zero ν α h0
          have hαν := ofPartition_le_of_stripCoeff_ne_zero ν α h0
          refine mul_le_mul_of_nonneg_left ?_ (stripCoeff_re_nonneg ν α)
          refine ih m α (fun i => ρ (Fin.castSucc i)) (fun i => hρ _) (hαν.trans hνΛ) ?_
          have h4 : N ≤ m + Λ.rowLen 0 :=
            (Nat.sub_le_iff_le_add.1 (h3.trans (rowLen_le_of_le31 hνΛ 0))).trans
              (by rw [Nat.add_comm])
          have h5 : (N : ℝ) ≤ m + Λ.rowLen 0 := by exact_mod_cast h4
          push_cast at hN
          linarith
      calc t ^ (N - m) * ∑ α : Nat.Partition m, (stripCoeff ν α).re *
            (spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
          ≤ t ^ (N - m) * ((∑ α : Nat.Partition m, stripCoeff ν α).re * E) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
            rw [Complex.re_sum, Finset.sum_mul]
            exact Finset.sum_le_sum fun α _ => hgood α
        _ ≤ t ^ (N - m) * (C ^ (N - m) / ((N - m).factorial : ℝ) * E) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
              (pow_nonneg ht0 _)
            exact re_sum_stripCoeff_le_0431 hn Λ hΛ hH hHH hsq hwid ν hνΛ hN1 hmN
        _ = (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E := by
            rw [mul_pow]
            ring
    rw [spikeSum_diagonal_succ (fun i => (ρ i : ℂ)) ν, Complex.re_sum]
    calc ∑ m ∈ Finset.range (N + 1), ((ρ (Fin.last k) : ℂ) ^ (N - m) *
          ∑ α : Nat.Partition m, stripCoeff ν α *
            spikeSum α (Matrix.diagonal ((fun i => (ρ i : ℂ)) ∘ Fin.castSucc))).re
        ≤ ∑ m ∈ Finset.range (N + 1), (C * t) ^ (N - m) / ((N - m).factorial : ℝ) * E :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (N + 1), (C * t) ^ r / (r.factorial : ℝ)) * E := by
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_range_reflect (fun r => (C * t) ^ r / (r.factorial : ℝ)) (N + 1)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show N + 1 - 1 - m = N - m by omega]
      _ ≤ Real.exp (C * t) * E :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _)
            (Real.exp_pos _).le
      _ = Real.exp (C * ∑ i, ρ i) := by
          rw [hE, ← Real.exp_add, Fin.sum_univ_castSucc, ← ht]
          congr 1
          ring

open scoped ComplexOrder Matrix in
/-- **Height-parametrized rank-`k` spike bound (`C_spike = 3`)**: for `n ≥ 10^10`, every `p ⊢
n` of height `H` that contains
the `H × H` square and has width `p₁ ≤ C_* H` (`C_* = 4.076`), and every PSD `Q` with
`rank(Q) p₁ ≤ n / 1000`, `Re I_p(1 + Q) ≤ exp(3 tr Q)`. -/
theorem normImmanant_one_add_spike_le_0431 {n : ℕ} (hn : 10 ^ 10 ≤ n) (p : Nat.Partition n)
    {H : ℕ} (hH : (YoungDiagram.ofPartition p).colLen 0 = H) (hHH : H * H ≤ n)
    (hsq : ∀ i < H, H ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hwid : ((YoungDiagram.ofPartition p).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * (H : ℝ))
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.PosSemidef)
    (hk : Q.rank * (YoungDiagram.ofPartition p).rowLen 0 ≤ n / 1000) :
    (normImmanant p (1 + Q)).re ≤ Real.exp ((3 : ℝ) * Q.trace.re) := by
  obtain ⟨W, hW⟩ := exists_rank_factor hQ
  obtain ⟨V, ρ, hρ, hVW, hV⟩ := exists_diagonal_factor W
  rw [hW, ← hVW]
  have h1 := (Complex.le_def.1 (normImmanant_one_add_le_prefixSum p V)).1
  rw [← spikeSum_eq_prefixSum, hV] at h1
  have htr : (Vᴴ * V).trace.re = ∑ i, ρ i := by
    rw [Matrix.trace_mul_comm, hV, Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [htr]
  refine h1.trans (spikeSum_re_le_0431 hn (YoungDiagram.ofPartition p)
    (YoungDiagram.card_ofPartition p) hH hHH hsq hwid Q.rank n p ρ hρ le_rfl ?_)
  have h2 : ((Q.rank * (YoungDiagram.ofPartition p).rowLen 0 : ℕ) : ℝ) ≤ ((n / 1000 : ℕ) : ℝ) :=
    Nat.cast_le.2 hk
  have h3 : ((n / 1000 : ℕ) : ℝ) ≤ (n : ℝ) / 1000 := Nat.cast_div_le
  push_cast at h2
  linarith

end Spike31

end Lieb
