/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.LinAlg

/-!
# Long deviations in degree three: the case `j₀ + j_H < s/20`

When almost every site of the support `S` lies in `J`, the singleton rows force a large
syndrome. For a deviation `z` with support exactly `Sp ⊇ J ∪ H` (`Sp ⊆ S`), the syndrome
`v = A z` is nonzero on all `m` singleton rows. Either `|supp v| ≥ U`, or the rows touched by
`Sp` with zero syndrome carry at least `3|Sp| + 2m - 3(U-1)` incidences into `Sp`; these rows
then have rank at least a ninth of that, cutting the number of such `z` down.

* `card_ker_rows_le`: vectors supported in `Sp` killed by the rows `R` number at most
  `p ^ (|Sp| - k)` when `9k ≤ ∑_{i∈R} rowCnt A Sp i`;
* `case2_bound`: the resulting estimate of `∑_z ‖F(a • A z)‖` for an `F` with the occupancy
  decay `‖F v‖ ≤ K ρ^{|supp v|}` of (13).
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Module

variable {n : ℕ}

/-! ### The rank of a set of rows -/

/-- The `R × Sp` submatrix modulo `p`. -/
def subRS (A : Matrix (Fin n) (Fin n) ℤ) (R Sp : Finset (Fin n)) (p : ℕ) :
    Matrix R Sp (ZMod p) :=
  Matrix.of fun i j => ((A i.val j.val : ℤ) : ZMod p)

theorem mulVec_eq_subRS {A : Matrix (Fin n) (Fin n) ℤ} {R Sp : Finset (Fin n)} {p : ℕ}
    (x : Fin n → ZMod p) (hx : ∀ j, j ∉ Sp → x j = 0) (i : R) :
    (A.map (Int.cast : ℤ → ZMod p) *ᵥ x) i.val = (subRS A R Sp p *ᵥ fun j => x j.val) i := by
  simp only [mulVec, dotProduct, map_apply, subRS, of_apply]
  rw [sum_coe_sort Sp (fun j => ((A i.val j : ℤ) : ZMod p) * x j)]
  exact (sum_subset (subset_univ Sp) fun j _ hj => by rw [hx j hj, mul_zero]).symm

/-- The vectors supported in `Sp` killed by the rows `R`, as a kernel. -/
theorem card_kerRows_eq (A : Matrix (Fin n) (Fin n) ℤ) (R Sp : Finset (Fin n)) (p : ℕ)
    [NeZero p] :
    (univ.filter fun x : Fin n → ZMod p => (∀ j, j ∉ Sp → x j = 0) ∧
        ∀ i ∈ R, (A.map (Int.cast : ℤ → ZMod p) *ᵥ x) i = 0).card =
      Nat.card (LinearMap.ker (subRS A R Sp p).mulVecLin) := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun x => ⟨fun j => x.val j.val, ?_⟩
      invFun := fun y => ⟨fun i => if h : i ∈ Sp then y.val ⟨i, h⟩ else 0, ?_⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i
    rw [← mulVec_eq_subRS _ x.property.1 i]
    exact x.property.2 i.val i.property
  · have hs : ∀ i, i ∉ Sp → (fun i => if h : i ∈ Sp then y.val ⟨i, h⟩ else 0) i = 0 :=
      fun i hi => by simp [hi]
    refine ⟨hs, fun i hi => ?_⟩
    rw [mulVec_eq_subRS (R := R) _ hs ⟨i, hi⟩]
    have := y.property
    rw [LinearMap.mem_ker, mulVecLin_apply] at this
    have h2 := congrFun this ⟨i, hi⟩
    simpa using h2
  · ext i
    by_cases h : i ∈ Sp
    · simp [h]
    · simp [h, x.property.1 i h]
  · ext j
    simp

theorem card_kerRows_eq_pow (A : Matrix (Fin n) (Fin n) ℤ) (R Sp : Finset (Fin n)) {p : ℕ}
    [Fact p.Prime] :
    (univ.filter fun x : Fin n → ZMod p => (∀ j, j ∉ Sp → x j = 0) ∧
        ∀ i ∈ R, (A.map (Int.cast : ℤ → ZMod p) *ᵥ x) i = 0).card =
      p ^ (Sp.card - (subRS A R Sp p).rank) := by
  rw [card_kerRows_eq, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  congr 1
  have h := LinearMap.finrank_range_add_finrank_ker (subRS A R Sp p).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at h
  omega

/-- The columns of `Sp` met by the rows `R` number at most `3 rank`. -/
theorem card_covered_le_rank {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A)
    (R Sp : Finset (Fin n)) {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0).card ≤ 3 * (subRS A R Sp p).rank := by
  classical
  obtain ⟨b, hb, hsp⟩ := exists_row_basis (subRS A R Sp p)
  rw [← hb]
  have hcov : (Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0) ⊆
      b.biUnion fun i => univ.filter fun j => A i.val j ≠ 0 := by
    intro j hj
    obtain ⟨hjS, i0, hi0R, hi0⟩ := mem_filter.mp hj
    by_contra hno
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_not] at hno
    have hle : Submodule.span (ZMod p) ((subRS A R Sp p).row '' (b : Set R)) ≤
        LinearMap.ker (LinearMap.proj (R := ZMod p) (φ := fun _ : Sp => ZMod p) ⟨j, hjS⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp [subRS, Matrix.row, hno i hi]
    have := hle (hsp ⟨⟨i0, hi0R⟩, rfl⟩)
    change (A i0 j : ZMod p) = 0 at this
    exact hA.cast_ne_zero hp3 hi0 this
  calc (Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0).card
      ≤ (b.biUnion fun i => univ.filter fun j => A i.val j ≠ 0).card := card_le_card hcov
    _ ≤ ∑ i ∈ b, (univ.filter fun j => A i.val j ≠ 0).card := card_biUnion_le
    _ ≤ ∑ _i ∈ b, 3 := sum_le_sum fun i _ => hA.card_row_support i.val
    _ = 3 * b.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Incidences of the rows `R` into `Sp` are at most three per covered column. -/
theorem sum_rowCnt_le_covered {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A)
    (R Sp : Finset (Fin n)) :
    ∑ i ∈ R, rowCnt A Sp i ≤ 3 * ((Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0).card : ℤ) := by
  classical
  rw [show (∑ i ∈ R, rowCnt A Sp i) = ∑ j ∈ Sp, ∑ i ∈ R, A i j from
    Finset.sum_comm (f := fun i j => A i j)]
  calc ∑ j ∈ Sp, ∑ i ∈ R, A i j
      ≤ ∑ j ∈ Sp, if (∃ i ∈ R, A i j ≠ 0) then (3 : ℤ) else 0 := by
        refine sum_le_sum fun j _ => ?_
        split_ifs with h
        · calc ∑ i ∈ R, A i j ≤ ∑ i, A i j :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hA.1 i j
            _ = 3 := hA.col_sum j
        · push Not at h
          exact (sum_eq_zero fun i hi => h i hi).le
    _ = 3 * ((Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0).card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- **Rows with many incidences have large rank.** -/
theorem card_ker_rows_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ}
    [Fact p.Prime] (hp3 : 3 < p) (R Sp : Finset (Fin n)) (k : ℕ)
    (hk : 9 * (k : ℤ) ≤ ∑ i ∈ R, rowCnt A Sp i) :
    (univ.filter fun x : Fin n → ZMod p => (∀ j, j ∉ Sp → x j = 0) ∧
        ∀ i ∈ R, (A.map (Int.cast : ℤ → ZMod p) *ᵥ x) i = 0).card ≤ p ^ (Sp.card - k) := by
  rw [card_kerRows_eq_pow]
  have h1 := sum_rowCnt_le_covered hA R Sp
  have h2 := card_covered_le_rank hA R Sp hp3
  have h2' : ((Sp.filter fun j => ∃ i ∈ R, A i j ≠ 0).card : ℤ) ≤
      3 * ((subRS A R Sp p).rank : ℤ) := by exact_mod_cast h2
  have hkr : k ≤ (subRS A R Sp p).rank := by
    have : (k : ℤ) ≤ (subRS A R Sp p).rank := by linarith
    exact_mod_cast this
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

/-! ### Row counts -/

theorem rowCnt_nonneg {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (X : Finset (Fin n))
    (i : Fin n) : 0 ≤ rowCnt A X i :=
  sum_nonneg fun j _ => hA.1 i j

theorem rowCnt_mono {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {X Y : Finset (Fin n)}
    (h : X ⊆ Y) (i : Fin n) : rowCnt A X i ≤ rowCnt A Y i :=
  sum_le_sum_of_subset_of_nonneg h fun j _ _ => hA.1 i j

theorem rowCnt_le_three {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (X : Finset (Fin n))
    (i : Fin n) : rowCnt A X i ≤ 3 := by
  rw [← hA.2.2 i]
  exact rowCnt_mono hA (subset_univ X) i |>.trans (le_of_eq (by simp [rowCnt]))

theorem sum_rowCnt {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (X : Finset (Fin n)) :
    ∑ i, rowCnt A X i = 3 * X.card := by
  rw [show (∑ i, rowCnt A X i) = ∑ j ∈ X, ∑ i, A i j from
    Finset.sum_comm (f := fun i j => A i j)]
  rw [sum_congr rfl fun j _ => hA.col_sum j, sum_const, nsmul_eq_mul]
  ring

/-- At most `3|S|` rows touch `S`. -/
theorem card_touched_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (S : Finset (Fin n)) :
    (univ.filter fun i => rowCnt A S i ≠ 0).card ≤ 3 * S.card := by
  have h : ((univ.filter fun i => rowCnt A S i ≠ 0).card : ℤ) ≤ 3 * S.card := by
    rw [← sum_rowCnt hA S, card_eq_sum_ones, Nat.cast_sum]
    calc ∑ i ∈ univ.filter (fun i => rowCnt A S i ≠ 0), ((1 : ℕ) : ℤ)
        ≤ ∑ i ∈ univ.filter (fun i => rowCnt A S i ≠ 0), rowCnt A S i := by
          refine sum_le_sum fun i hi => ?_
          have := (mem_filter.mp hi).2
          have := rowCnt_nonneg hA S i
          push_cast; omega
      _ ≤ ∑ i, rowCnt A S i :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => rowCnt_nonneg hA S i
  exact_mod_cast h

/-! ### Singleton rows have nonzero syndrome -/

theorem mulVec_ne_zero_of_single {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ}
    [Fact p.Prime] (S Sp : Finset (Fin n)) (hSp : Sp ⊆ S) (hJH : jSet A S ∪ hSet A S ⊆ Sp)
    (z : Fin n → ZMod p) (hz : ∀ i, z i ≠ 0 ↔ i ∈ Sp) (i : Fin n) (hi : rowCnt A S i = 1) :
    (A.map (Int.cast : ℤ → ZMod p) *ᵥ z) i ≠ 0 := by
  classical
  unfold rowCnt at hi
  obtain ⟨j, hjS, hj0⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hi]; norm_num :
    ∑ j ∈ S, A i j ≠ 0)
  have hle : A i j ≤ 1 := hi ▸ single_le_sum (fun j _ => hA.1 i j) hjS
  have hj1 : A i j = 1 := by have := hA.1 i j; omega
  have hoth : ∀ j' ∈ S, j' ≠ j → A i j' = 0 := by
    intro j' hj' hne
    have hsub : ({j, j'} : Finset (Fin n)) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
        assumption
    have := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hA.1 i x
    rw [sum_pair (Ne.symm hne), hi, hj1] at this
    have := hA.1 i j'
    omega
  -- `j` carries a singleton row, so it lies in `J ∪ H ⊆ Sp`
  have hjSp : j ∈ Sp := by
    have hsing : SingAt A S i j := ⟨hjS, hi, hj1⟩
    have hh : 1 ≤ hCnt A S j := by
      unfold hCnt
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hsing⟩⟩
    apply hJH
    rcases Nat.lt_or_ge (hCnt A S j) 2 with h2 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hjS, by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hjS, h2⟩)
  simp only [mulVec, dotProduct, map_apply]
  rw [sum_eq_single j]
  · rw [hj1, Int.cast_one, one_mul]
    exact (hz j).mpr hjSp
  · intro j' _ hne
    by_cases hj' : j' ∈ S
    · rw [hoth j' hj' hne, Int.cast_zero, zero_mul]
    · have : z j' = 0 := by
        by_contra h
        exact hj' (hSp ((hz j').mp h))
      rw [this, mul_zero]
  · intro h; exact absurd (mem_univ j) h

/-! ### The case-two estimate -/

theorem filter_smul_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (v : Fin n → ZMod p) :
    (univ.filter fun i => (a • v) i ≠ 0) = univ.filter fun i => v i ≠ 0 := by
  ext i
  simp [ha]

/-- Few syndrome rows force many zero-syndrome incidences. -/
theorem incid_of_small_supp {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ}
    [Fact p.Prime] (S Sp : Finset (Fin n)) (hSp : Sp ⊆ S) (hJH : jSet A S ∪ hSet A S ⊆ Sp)
    (z : Fin n → ZMod p) (hz : ∀ i, z i ≠ 0 ↔ i ∈ Sp) (U k : ℕ)
    (hk : 9 * k + 3 * U ≤ 3 * Sp.card + 2 * mCnt A S)
    (hu : (univ.filter fun i => (A.map (Int.cast : ℤ → ZMod p) *ᵥ z) i ≠ 0).card < U) :
    9 * (k : ℤ) ≤ ∑ i ∈ (univ.filter fun i => rowCnt A S i ≠ 0).filter
      (fun i => (A.map (Int.cast : ℤ → ZMod p) *ᵥ z) i = 0), rowCnt A Sp i := by
  classical
  set v := A.map (Int.cast : ℤ → ZMod p) *ᵥ z
  set V := univ.filter fun i => v i ≠ 0
  set M1 := univ.filter fun i => rowCnt A S i = 1
  have hM1V : M1 ⊆ V := fun i hi => mem_filter.mpr ⟨mem_univ _,
    mulVec_ne_zero_of_single hA S Sp hSp hJH z hz i (mem_filter.mp hi).2⟩
  -- the sum over `R` is the sum over all zero-syndrome rows
  have hR : ∑ i ∈ (univ.filter fun i => rowCnt A S i ≠ 0).filter (fun i => v i = 0),
      rowCnt A Sp i = ∑ i ∈ univ.filter (fun i => v i = 0), rowCnt A Sp i := by
    refine sum_subset (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) ?_
    intro i hi hni
    have hv := (mem_filter.mp hi).2
    have h0 : rowCnt A S i = 0 := by
      by_contra h
      exact hni (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv⟩)
    have := rowCnt_mono hA hSp i
    have := rowCnt_nonneg hA Sp i
    omega
  have htot := sum_filter_add_sum_filter_not univ (fun i => v i = 0) (rowCnt A Sp)
  rw [sum_rowCnt hA Sp] at htot
  -- the syndrome rows carry at most `3u - 2m` incidences
  have hV : ∑ i ∈ univ.filter (fun i => ¬ v i = 0), rowCnt A Sp i ≤
      3 * (V.card : ℤ) - 2 * (M1.card : ℤ) := by
    have hsd := sum_sdiff hM1V (f := rowCnt A Sp)
    have hc := card_sdiff_add_card_eq_card hM1V
    have h1 : ∑ i ∈ M1, rowCnt A Sp i ≤ M1.card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun i hi => ?_
      have := (mem_filter.mp hi).2
      have := rowCnt_mono hA hSp i
      push_cast; omega
    have h2 : ∑ i ∈ V \ M1, rowCnt A Sp i ≤ 3 * ((V \ M1).card : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := rowCnt_le_three hA Sp i
      push_cast; omega
    have hc' : ((V \ M1).card : ℤ) + M1.card = V.card := by exact_mod_cast hc
    change ∑ i ∈ V, rowCnt A Sp i ≤ _
    linarith
  have hk' : 9 * (k : ℤ) + 3 * U ≤ 3 * Sp.card + 2 * M1.card := by
    have : (9 * k + 3 * U : ℕ) ≤ 3 * Sp.card + 2 * mCnt A S := hk
    unfold mCnt at this
    exact_mod_cast this
  have hu' : (V.card : ℤ) + 1 ≤ U := by exact_mod_cast hu
  rw [hR]
  linarith

theorem case2_bound {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (S Sp : Finset (Fin n)) (hSp : Sp ⊆ S) (hJH : jSet A S ∪ hSet A S ⊆ Sp)
    (hm : 1 ≤ mCnt A S) (F : (Fin n → ZMod p) → ℂ) {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1)
    (hF : ∀ v, v ≠ 0 → ‖F v‖ ≤ K * ρ ^ (univ.filter fun i => v i ≠ 0).card) (a : ZMod p)
    (ha : a ≠ 0) (U k : ℕ) (hk : 9 * k + 3 * U ≤ 3 * Sp.card + 2 * mCnt A S) :
    ∑ z ∈ univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ Sp),
        ‖F (a • (A.map (Int.cast : ℤ → ZMod p) *ᵥ z))‖ ≤
      K * ((p : ℝ) ^ Sp.card * ρ ^ U +
        2 ^ (3 * S.card) * (p : ℝ) ^ (Sp.card - k) * ρ ^ mCnt A S) := by
  classical
  set Am := A.map (Int.cast : ℤ → ZMod p)
  set Zs := univ.filter (fun z : Fin n → ZMod p => ∀ i, z i ≠ 0 ↔ i ∈ Sp)
  set u : (Fin n → ZMod p) → ℕ := fun z => (univ.filter fun i => (Am *ᵥ z) i ≠ 0).card
  -- syndrome support and the termwise bound
  have hum : ∀ z ∈ Zs, mCnt A S ≤ u z := by
    intro z hz
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact mulVec_ne_zero_of_single hA S Sp hSp hJH z (mem_filter.mp hz).2 i (mem_filter.mp hi).2
  have hterm : ∀ z ∈ Zs, ‖F (a • (Am *ᵥ z))‖ ≤ K * ρ ^ u z := by
    intro z hz
    have hne : a • (Am *ᵥ z) ≠ 0 := by
      intro h0
      have h1 := hum z hz
      have : u z = 0 := by
        change (univ.filter fun i => (Am *ᵥ z) i ≠ 0).card = 0
        rw [← filter_smul_ne_zero ha, h0]
        simp
      omega
    have := hF _ hne
    rwa [filter_smul_ne_zero ha] at this
  -- the support count
  have hZs : Zs.card ≤ p ^ Sp.card := by
    have h := card_ker_rows_le hA hp3 ∅ Sp 0 (by simp)
    rw [Nat.sub_zero] at h
    refine le_trans (card_le_card fun z hz => ?_) h
    have hz' := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_, fun i hi => absurd hi (notMem_empty i)⟩
    by_contra h0
    exact hj ((hz' j).mp h0)
  -- the small-syndrome count
  set T := univ.filter fun i => rowCnt A S i ≠ 0
  have hsmall : (Zs.filter fun z => ¬ U ≤ u z).card ≤ 2 ^ (3 * S.card) * p ^ (Sp.card - k) := by
    have hsub : (Zs.filter fun z => ¬ U ≤ u z) ⊆
        (T.powerset.filter fun R => 9 * (k : ℤ) ≤ ∑ i ∈ R, rowCnt A Sp i).biUnion fun R =>
          univ.filter fun x : Fin n → ZMod p => (∀ j, j ∉ Sp → x j = 0) ∧
            ∀ i ∈ R, (Am *ᵥ x) i = 0 := by
      intro z hz
      obtain ⟨hzZ, hzu⟩ := mem_filter.mp hz
      have hz' := (mem_filter.mp hzZ).2
      refine mem_biUnion.mpr ⟨T.filter fun i => (Am *ᵥ z) i = 0, mem_filter.mpr
        ⟨mem_powerset.mpr (filter_subset _ _), incid_of_small_supp hA S Sp hSp hJH z hz' U k hk
          (lt_of_not_ge hzu)⟩, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_, fun i hi =>
          (mem_filter.mp hi).2⟩⟩
      by_contra h0
      exact hj ((hz' j).mp h0)
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ R ∈ T.powerset.filter (fun R => 9 * (k : ℤ) ≤ ∑ i ∈ R, rowCnt A Sp i),
          (univ.filter fun x : Fin n → ZMod p => (∀ j, j ∉ Sp → x j = 0) ∧
            ∀ i ∈ R, (Am *ᵥ x) i = 0).card
        ≤ ∑ _R ∈ T.powerset.filter (fun R => 9 * (k : ℤ) ≤ ∑ i ∈ R, rowCnt A Sp i),
            p ^ (Sp.card - k) :=
          sum_le_sum fun R hR => card_ker_rows_le hA hp3 R Sp k (mem_filter.mp hR).2
      _ ≤ 2 ^ (3 * S.card) * p ^ (Sp.card - k) := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
          rw [card_powerset]
          exact Nat.pow_le_pow_right (by norm_num) (card_touched_le hA S)
  -- assemble
  rw [← sum_filter_add_sum_filter_not Zs (fun z => U ≤ u z)]
  have hρU : ∀ z ∈ Zs.filter (fun z => U ≤ u z), ‖F (a • (Am *ᵥ z))‖ ≤ K * ρ ^ U := by
    intro z hz
    obtain ⟨hzZ, hzu⟩ := mem_filter.mp hz
    exact (hterm z hzZ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 hzu) hK)
  have hρm : ∀ z ∈ Zs.filter (fun z => ¬ U ≤ u z), ‖F (a • (Am *ᵥ z))‖ ≤ K * ρ ^ mCnt A S := by
    intro z hz
    obtain ⟨hzZ, -⟩ := mem_filter.mp hz
    exact (hterm z hzZ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (hum z hzZ)) hK)
  have hpos : 0 ≤ K * ρ ^ U := mul_nonneg hK (pow_nonneg hρ0 _)
  have hpos' : 0 ≤ K * ρ ^ mCnt A S := mul_nonneg hK (pow_nonneg hρ0 _)
  calc ∑ z ∈ Zs.filter (fun z => U ≤ u z), ‖F (a • (Am *ᵥ z))‖ +
        ∑ z ∈ Zs.filter (fun z => ¬ U ≤ u z), ‖F (a • (Am *ᵥ z))‖
      ≤ ∑ _z ∈ Zs.filter (fun z => U ≤ u z), K * ρ ^ U +
          ∑ _z ∈ Zs.filter (fun z => ¬ U ≤ u z), K * ρ ^ mCnt A S :=
        add_le_add (sum_le_sum hρU) (sum_le_sum hρm)
    _ = ((Zs.filter fun z => U ≤ u z).card : ℝ) * (K * ρ ^ U) +
          ((Zs.filter fun z => ¬ U ≤ u z).card : ℝ) * (K * ρ ^ mCnt A S) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((p ^ Sp.card : ℕ) : ℝ) * (K * ρ ^ U) +
          ((2 ^ (3 * S.card) * p ^ (Sp.card - k) : ℕ) : ℝ) * (K * ρ ^ mCnt A S) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hpos)
          (mul_le_mul_of_nonneg_right ?_ hpos')
        · exact_mod_cast (card_filter_le _ _).trans hZs
        · exact_mod_cast hsmall
    _ = K * ((p : ℝ) ^ Sp.card * ρ ^ U +
          2 ^ (3 * S.card) * (p : ℝ) ^ (Sp.card - k) * ρ ^ mCnt A S) := by
        push_cast; ring

end SharpSingularity
