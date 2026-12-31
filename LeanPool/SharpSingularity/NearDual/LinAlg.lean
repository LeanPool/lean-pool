/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Defs
public import LeanPool.SharpSingularity.Section2.KernelBound

/-!
# Comparing local kernels at different moduli for estimate (10)

For a degree-three adjacency `A` and a column set `Z`, let `B_Z` be the `n × Z` submatrix.
Over a prime field `𝔽_ℓ` (`ℓ > 3`):

* `|ker_ℓ B_Z| = ℓ ^ (|Z| - rank_ℓ B_Z)` (rank–nullity);
* `3 rank_ℓ B_Z ≥ |Z|`: every column has a nonzero entry and every row at most three, so the
  supports of a row basis cover `Z`;
* `B_Z` has a `t × t` integer minor `M`, `t = rank_ℓ B_Z`, with `det M ≢ 0 (mod ℓ)`;
* for a prime `p`, `p ^ (t - rank_p M) ∣ det M` (via the rank normal form over `𝔽_p`), and
  `|det M| ≤ ∏ (column ℓ¹ norms) ≤ 3 ^ t`.

Together: `|ker_p B_Z| · |ker_r B_Z| ≤ 3^{|Z|} (p r)^v` with `ℓ^v = |ker_ℓ B_Z|`, `3 v ≤ 2 |Z|`.
No Smith normal form is needed.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix Module

variable {n : ℕ}

/-! ### Degree-three bookkeeping -/

theorem IsDeg3.col_sum {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (j : Fin n) :
    ∑ i, A i j = 3 := by
  rw [← hA.2.2 j]
  exact sum_congr rfl fun i _ => hA.2.1 i j

theorem IsDeg3.le_three {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (i j : Fin n) :
    A i j ≤ 3 := by
  rw [← hA.2.2 i]
  exact single_le_sum (fun j _ => hA.1 i j) (mem_univ j)

/-- A row has at most three nonzero entries. -/
theorem IsDeg3.card_row_support {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (i : Fin n) :
    (univ.filter fun j => A i j ≠ 0).card ≤ 3 := by
  have h : ((univ.filter fun j => A i j ≠ 0).card : ℤ) ≤ 3 := by
    rw [← hA.2.2 i, card_eq_sum_ones, Nat.cast_sum]
    calc ∑ j ∈ univ.filter (fun j => A i j ≠ 0), ((1 : ℕ) : ℤ)
        ≤ ∑ j ∈ univ.filter (fun j => A i j ≠ 0), A i j := by
          refine sum_le_sum fun j hj => ?_
          have := (mem_filter.mp hj).2
          have := hA.1 i j
          push_cast; omega
      _ ≤ ∑ j, A i j :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hA.1 i j
  exact_mod_cast h

/-- Nonzero entries stay nonzero modulo a prime `ℓ > 3`. -/
theorem IsDeg3.cast_ne_zero {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {ℓ : ℕ} (hℓ3 : 3 < ℓ)
    {i j : Fin n} (h : A i j ≠ 0) : ((A i j : ℤ) : ZMod ℓ) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have h0 := hA.1 i j
  have h3 := hA.le_three i j
  have := Int.le_of_dvd (by omega) hd
  omega

/-- Every column has an entry that is nonzero modulo a prime `ℓ > 3`. -/
theorem IsDeg3.exists_col_ne_zero {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {ℓ : ℕ}
    (hℓ3 : 3 < ℓ) (j : Fin n) : ∃ i, ((A i j : ℤ) : ZMod ℓ) ≠ 0 := by
  by_contra hne
  push Not at hne
  have : ∀ i, A i j = 0 := fun i => by
    by_contra h
    exact hA.cast_ne_zero hℓ3 h (hne i)
  have := hA.col_sum j
  simp only [‹∀ i, A i j = 0›, sum_const_zero] at this
  omega

/-! ### The submatrix `B_Z` and the kernel count -/

/-- The integer `n × Z` submatrix `B_Z`. -/
def subZ (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) : Matrix (Fin n) Z ℤ :=
  Matrix.of fun i j => A i j.val

/-- `B_Z` modulo `ℓ`. -/
abbrev subZm (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) (ℓ : ℕ) :
    Matrix (Fin n) Z (ZMod ℓ) :=
  (subZ A Z).map (Int.cast : ℤ → ZMod ℓ)

theorem mulVec_eq_subZm {A : Matrix (Fin n) (Fin n) ℤ} {Z : Finset (Fin n)} {ℓ : ℕ}
    (x : Fin n → ZMod ℓ) (hx : ∀ i, i ∉ Z → x i = 0) :
    A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ x = subZm A Z ℓ *ᵥ fun j => x j.val := by
  ext i
  simp only [mulVec, dotProduct, map_apply, subZ, of_apply]
  rw [sum_coe_sort Z (fun j => ((A i j : ℤ) : ZMod ℓ) * x j)]
  exact (sum_subset (subset_univ Z) fun j _ hj => by rw [hx j hj, mul_zero]).symm

/-- `kerOn` as the kernel of `B_Z`. -/
theorem kerOn_eq_card_ker (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) (ℓ : ℕ)
    [NeZero ℓ] :
    kerOn A Z ℓ = Nat.card (LinearMap.ker (subZm A Z ℓ).mulVecLin) := by
  classical
  unfold kerOn
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun x => ⟨fun j => x.val j.val, ?_⟩
      invFun := fun y => ⟨fun i => if h : i ∈ Z then y.val ⟨i, h⟩ else 0, ?_⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_eq_subZm _ x.property.1]
    exact x.property.2
  · have hs : ∀ i, i ∉ Z → (fun i => if h : i ∈ Z then y.val ⟨i, h⟩ else 0) i = 0 :=
      fun i hi => by simp [hi]
    refine ⟨hs, ?_⟩
    rw [mulVec_eq_subZm _ hs]
    have := y.property
    rw [LinearMap.mem_ker, mulVecLin_apply] at this
    simpa using this
  · ext i
    by_cases h : i ∈ Z
    · simp [h]
    · simp [h, x.property.1 i h]
  · ext j
    simp

/-- **Rank–nullity for `kerOn`.** -/
theorem kerOn_eq_pow (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) [NeZero ℓ] :
    kerOn A Z ℓ = ℓ ^ (Z.card - (subZm A Z ℓ).rank) := by
  have := Fact.mk hℓ
  rw [kerOn_eq_card_ker, Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]
  congr 1
  have h := LinearMap.finrank_range_add_finrank_ker (subZm A Z ℓ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at h
  omega

theorem rank_subZm_le (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) : (subZm A Z ℓ).rank ≤ Z.card := by
  have := Fact.mk hℓ
  have := (subZm A Z ℓ).rank_le_card_width
  rwa [Fintype.card_coe] at this

/-! ### `3 rank ≥ |Z|` -/

/-- Over a field, there is a set of row indices of size `rank` whose rows span the row space. -/
theorem exists_row_basis {F m k : Type*} [Field F] [Finite m] [Finite k]
    (M : Matrix m k F) :
    ∃ b : Finset m, b.card = M.rank ∧
      Set.range M.row ⊆ Submodule.span F (M.row '' (b : Set m)) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨b, -, -, hsp, hli⟩ := exists_linearIndepOn_extension (K := F) (v := M.row)
    (s := (∅ : Set m)) (t := Set.univ) (linearIndepOn_empty F M.row) (Set.empty_subset _)
  refine ⟨b.toFinset, ?_, by simpa using hsp⟩
  rw [← finrank_span_range_row]
  have heq : Submodule.span F (Set.range M.row) = Submodule.span F (M.row '' b) :=
    le_antisymm (Submodule.span_le.mpr (by simpa using hsp))
      (Submodule.span_mono (Set.image_subset_range _ _))
  have hcard := finrank_span_eq_card (R := F) (b := fun x : b => M.row x) hli
  rw [heq, Set.image_eq_range, hcard, Set.toFinset_card]

/-- **`3 rank_ℓ B_Z ≥ |Z|`.** -/
theorem card_le_three_mul_rank {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A)
    (Z : Finset (Fin n)) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) :
    Z.card ≤ 3 * (subZm A Z ℓ).rank := by
  classical
  have := Fact.mk hℓ
  obtain ⟨b, hb, hsp⟩ := exists_row_basis (subZm A Z ℓ)
  rw [← hb]
  -- every column of `Z` meets the support of some basis row
  have hcov : Z ⊆ b.biUnion fun i => univ.filter fun j => A i j ≠ 0 := by
    intro j hj
    by_contra hno
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and,
      not_not] at hno
    obtain ⟨i0, hi0⟩ := hA.exists_col_ne_zero hℓ3 j
    have hle : Submodule.span (ZMod ℓ) ((subZm A Z ℓ).row '' (b : Set (Fin n))) ≤
        LinearMap.ker (LinearMap.proj (R := ZMod ℓ) (φ := fun _ : Z => ZMod ℓ) ⟨j, hj⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp [subZ, Matrix.row, hno i hi]
    have := hle (hsp ⟨i0, rfl⟩)
    change (A i0 j : ZMod ℓ) = 0 at this
    exact hi0 this
  calc Z.card ≤ (b.biUnion fun i => univ.filter fun j => A i j ≠ 0).card := card_le_card hcov
    _ ≤ ∑ i ∈ b, (univ.filter fun j => A i j ≠ 0).card := card_biUnion_le
    _ ≤ ∑ _i ∈ b, 3 := sum_le_sum fun i _ => hA.card_row_support i
    _ = 3 * b.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### A nonsingular minor of size `rank` -/

/-- The rows indexed by a spanning set `b` of size `rank` form a full-rank submatrix. -/
theorem exists_row_basis' {F m k : Type*} [Field F] [Finite m] [Finite k]
    (M : Matrix m k F) :
    ∃ b : Finset m, b.card = M.rank ∧ (M.submatrix ((↑) : b → m) id).rank = b.card := by
  classical
  obtain ⟨b, hb, hsp⟩ := exists_row_basis M
  refine ⟨b, hb, ?_⟩
  rw [← finrank_span_range_row, hb, ← finrank_span_range_row]
  have hr : Set.range (M.submatrix ((↑) : b → m) id).row = M.row '' (b : Set m) := by
    ext w
    simp only [Set.mem_range, Set.mem_image, mem_coe, Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hr]
  congr 2
  all_goals
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr hsp)

/-- **A `rank × rank` nonsingular minor** (over a field). -/
theorem exists_minor {F m k : Type*} [Field F] [Finite m] [Finite k] (M : Matrix m k F) :
    ∃ (rr : Fin M.rank → m) (cc : Fin M.rank → k), Function.Injective rr ∧
      (M.submatrix rr cc).det ≠ 0 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨c, hc, hcr⟩ := exists_row_basis' Mᵀ
  rw [rank_transpose] at hc
  set N : Matrix m c F := M.submatrix id ((↑) : c → k) with hN
  have hNr : N.rank = c.card := by
    rw [← rank_transpose]
    exact hcr
  obtain ⟨b, hb, hbr⟩ := exists_row_basis' N
  rw [hNr] at hb
  set Q : Matrix b c F := N.submatrix ((↑) : b → m) id with hQ
  have eb : Fin M.rank ≃ b := (b.equivFin.trans (finCongr (hb.trans hc))).symm
  have ec : Fin M.rank ≃ c := (c.equivFin.trans (finCongr hc)).symm
  refine ⟨fun i => (eb i).val, fun j => (ec j).val,
    Subtype.val_injective.comp eb.injective, ?_⟩
  have hQ' : M.submatrix (fun i => (eb i).val) (fun j => (ec j).val) = Q.submatrix eb ec := rfl
  have hrank : (Q.submatrix eb ec).rank = Fintype.card (Fin M.rank) := by
    rw [rank_submatrix, Fintype.card_fin, hbr, hb, hc]
  have hu : IsUnit (Q.submatrix eb ec) :=
    mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hrank)
  rw [hQ']
  exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero

/-! ### `p`-divisibility of a determinant -/

/-- If `d` divides every entry of the columns in `K`, then `d ^ |K|` divides the determinant. -/
theorem pow_card_dvd_det {t : ℕ} (X : Matrix (Fin t) (Fin t) ℤ) (K : Finset (Fin t)) (d : ℤ)
    (h : ∀ j ∈ K, ∀ i, d ∣ X i j) : d ^ K.card ∣ X.det := by
  rw [det_apply]
  refine dvd_sum fun σ _ => ?_
  rw [Units.smul_def, smul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  calc d ^ K.card = ∏ _j ∈ K, d := (prod_const d).symm
    _ ∣ ∏ j ∈ K, X (σ j) j := prod_dvd_prod_of_dvd _ _ fun j hj => h j hj (σ j)
    _ ∣ ∏ j, X (σ j) j := prod_dvd_prod_of_subset _ _ _ (subset_univ K)

theorem intCast_det {t : ℕ} (R : Type*) [CommRing R] (X : Matrix (Fin t) (Fin t) ℤ) :
    ((X.det : ℤ) : R) = (X.map (Int.cast : ℤ → R)).det :=
  (Int.castRingHom R).map_det X

/-- **`p ^ (t - rank_p M) ∣ det M`** for an integer `t × t` matrix. -/
theorem pow_dvd_det_of_rank {t : ℕ} (M : Matrix (Fin t) (Fin t) ℤ) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ (t - (M.map (Int.cast : ℤ → ZMod p)).rank) ∣ M.det := by
  classical
  have := Fact.mk hp
  set Mb := M.map (Int.cast : ℤ → ZMod p) with hMb
  obtain ⟨V, U, e, hV, hU, hVMU⟩ := exists_rank_normal_form Mb
  set Uz : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun i j => ((U i j).val : ℤ) with hUzdef
  have hUz : Uz.map (Int.cast : ℤ → ZMod p) = U := by
    ext i j
    simp [hUzdef]
  have hUdet : ¬ (p : ℤ) ∣ Uz.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_det, hUz]
    exact ((isUnit_iff_isUnit_det U).mp hU).ne_zero
  have hMU : (M * Uz).map (Int.cast : ℤ → ZMod p) = Mb * U := by
    have := Matrix.map_mul (L := M) (M := Uz) (f := Int.castRingHom (ZMod p))
    simpa [hUz] using this
  have hVinv : V⁻¹ * V = 1 := nonsing_inv_mul V ((isUnit_iff_isUnit_det V).mp hV)
  have hMbU : Mb * U = V⁻¹ * (V * Mb * U) := by
    rw [← mul_assoc, ← mul_assoc, hVinv, one_mul]
  set K : Finset (Fin t) :=
    univ.map (Function.Embedding.inr.trans e.symm.toEmbedding) with hK
  have hKc : K.card = t - Mb.rank := by
    rw [hK, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]
  have hcol : ∀ j ∈ K, ∀ i, (p : ℤ) ∣ (M * Uz) i j := by
    intro j hj i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (((M * Uz) i j : ℤ) : ZMod p) = ((M * Uz).map (Int.cast : ℤ → ZMod p)) i j := rfl
    rw [this, hMU, hMbU, hVMU]
    simp only [hK, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Function.Embedding.inr_apply, Equiv.coe_toEmbedding] at hj
    obtain ⟨k, rfl⟩ := hj
    change (∑ l : Fin t, (V⁻¹) i l *
      (fromBlocks (1 : Matrix (Fin Mb.rank) (Fin Mb.rank) (ZMod p)) 0 0 0)
        (e l) (e (e.symm (Sum.inr k)))) = 0
    rw [e.apply_symm_apply]
    refine sum_eq_zero fun l _ => ?_
    rcases e l with a | a <;> simp
  have h1 := pow_card_dvd_det _ K _ hcol
  rw [det_mul, hKc] at h1
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ hUdet h1

/-! ### The column-norm bound for the determinant -/

theorem abs_det_le_prod_col {t : ℕ} (X : Matrix (Fin t) (Fin t) ℤ) :
    |X.det| ≤ ∏ j, ∑ i, |X i j| := by
  rw [det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ σ : Equiv.Perm (Fin t), |Equiv.Perm.sign σ • ∏ i, X (σ i) i| = ∏ i, |X (σ i) i| := by
    intro σ
    rw [Units.smul_def, abs_zsmul, Finset.abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp_rw [h1]
  rw [Fintype.prod_sum (fun j i => |X i j|)]
  calc ∑ σ : Equiv.Perm (Fin t), ∏ i, |X (σ i) i|
      = ∑ f ∈ univ.map (⟨fun σ => ⇑σ, DFunLike.coe_injective⟩ :
          Equiv.Perm (Fin t) ↪ (Fin t → Fin t)), ∏ i, |X (f i) i| := by rw [sum_map]; rfl
    _ ≤ ∑ f : Fin t → Fin t, ∏ i, |X (f i) i| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ =>
          prod_nonneg fun i _ => abs_nonneg _

/-- Minors of `B_Z` with distinct rows have determinant at most `3 ^ t` in absolute value. -/
theorem natAbs_det_minor_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (Z : Finset (Fin n))
    {t : ℕ} (rr : Fin t → Fin n) (cc : Fin t → Z) (hrr : Function.Injective rr) :
    ((subZ A Z).submatrix rr cc).det.natAbs ≤ 3 ^ t := by
  have hcol : ∀ j, ∑ i, |(subZ A Z).submatrix rr cc i j| ≤ 3 := by
    intro j
    simp only [submatrix_apply, subZ, of_apply]
    calc ∑ i, |A (rr i) (cc j).val| = ∑ i, A (rr i) (cc j).val :=
          sum_congr rfl fun i _ => abs_of_nonneg (hA.1 _ _)
      _ = ∑ i' ∈ univ.map ⟨rr, hrr⟩, A i' (cc j).val := by rw [sum_map]; rfl
      _ ≤ ∑ i', A i' (cc j).val :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hA.1 _ _
      _ = 3 := hA.col_sum _
  have h := (abs_det_le_prod_col ((subZ A Z).submatrix rr cc)).trans
    (Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => abs_nonneg _) fun j _ => hcol j)
  rw [prod_const, card_univ, Fintype.card_fin, Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-! ### Assembly -/

theorem natAbs_le_of_dvd' {d : ℕ} {x : ℤ} (hx : x ≠ 0) (h : (d : ℤ) ∣ x) : d ≤ x.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.ofNat_dvd_left.mp h)

theorem kerOn_le_split (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) {q : ℕ}
    (hq : q.Prime) [NeZero q] {t : ℕ} (ht : t ≤ Z.card) :
    kerOn A Z q ≤ q ^ (Z.card - t) * q ^ (t - (subZm A Z q).rank) := by
  rw [kerOn_eq_pow A Z hq, ← pow_add]
  exact Nat.pow_le_pow_right hq.pos (by omega)

theorem pow_dvd_det_minor (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) {t : ℕ}
    (rr : Fin t → Fin n) (cc : Fin t → Z) {q : ℕ} (hq : q.Prime) :
    (q : ℤ) ^ (t - (subZm A Z q).rank) ∣ ((subZ A Z).submatrix rr cc).det := by
  have := Fact.mk hq
  have h2 : (((subZ A Z).submatrix rr cc).map (Int.cast : ℤ → ZMod q)).rank ≤
      (subZm A Z q).rank := rank_submatrix_le (subZm A Z q) rr cc
  exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_det_of_rank _ hq)

theorem kerOn_one_le (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) : kerOn A Z 1 ≤ 1 := by
  unfold kerOn
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-- **Comparison of local kernels** (for estimate (10)): with `ℓ^v = |ker_ℓ B_Z|`,
`3 v ≤ 2 |Z|` and `|ker_p B_Z| |ker_r B_Z| ≤ 3^{|Z|} (p r)^v`. -/
theorem kerOn_compare {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (Z : Finset (Fin n))
    {p r ℓ : ℕ} (hp : p.Prime) (_hp3 : 3 < p) (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p))
    (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) [NeZero p] [NeZero r] [NeZero ℓ] :
    ∃ v : ℕ, 3 * v ≤ 2 * Z.card ∧ ℓ ^ v ≤ kerOn A Z ℓ ∧
      kerOn A Z p * kerOn A Z r ≤ 3 ^ Z.card * (p * r) ^ v := by
  classical
  have := Fact.mk hp
  have := Fact.mk hℓ
  set t := (subZm A Z ℓ).rank with ht
  have htZ : t ≤ Z.card := rank_subZm_le A Z hℓ
  refine ⟨Z.card - t, ?_, ?_, ?_⟩
  · have := card_le_three_mul_rank hA Z hℓ hℓ3
    omega
  · rw [kerOn_eq_pow A Z hℓ]
  · obtain ⟨rr, cc, hrr, hdet⟩ := exists_minor (subZm A Z ℓ)
    have hM0 : ((subZ A Z).submatrix rr cc).det ≠ 0 := by
      intro h0
      apply hdet
      have := intCast_det (ZMod ℓ) ((subZ A Z).submatrix rr cc)
      rw [h0, Int.cast_zero] at this
      exact this.symm
    have hMb : ((subZ A Z).submatrix rr cc).det.natAbs ≤ 3 ^ Z.card :=
      (natAbs_det_minor_le hA Z rr cc hrr).trans (Nat.pow_le_pow_right (by norm_num) htZ)
    have hpd := pow_dvd_det_minor A Z rr cc hp
    have hkp := kerOn_le_split A Z hp htZ
    rcases hr with rfl | ⟨hr, -, hrp⟩
    · have hpa : p ^ (t - (subZm A Z p).rank) ≤ 3 ^ Z.card :=
        (natAbs_le_of_dvd' hM0 (by exact_mod_cast hpd)).trans hMb
      calc kerOn A Z p * kerOn A Z 1
          ≤ (p ^ (Z.card - t) * p ^ (t - (subZm A Z p).rank)) * 1 :=
            Nat.mul_le_mul hkp (kerOn_one_le A Z)
        _ ≤ 3 ^ Z.card * (p * 1) ^ (Z.card - t) := by
            rw [mul_one, mul_one, mul_comm]
            exact Nat.mul_le_mul_right _ hpa
    · have := Fact.mk hr
      have hrd := pow_dvd_det_minor A Z rr cc hr
      have hkr := kerOn_le_split A Z hr htZ
      have hcop : IsCoprime ((p : ℤ) ^ (t - (subZm A Z p).rank))
          ((r : ℤ) ^ (t - (subZm A Z r).rank)) := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hr).mpr (Ne.symm hrp))
      have hpr := hcop.mul_dvd hpd hrd
      have hle : p ^ (t - (subZm A Z p).rank) * r ^ (t - (subZm A Z r).rank) ≤ 3 ^ Z.card :=
        (natAbs_le_of_dvd' hM0 (by push_cast; exact hpr)).trans hMb
      calc kerOn A Z p * kerOn A Z r
          ≤ (p ^ (Z.card - t) * p ^ (t - (subZm A Z p).rank)) *
              (r ^ (Z.card - t) * r ^ (t - (subZm A Z r).rank)) := Nat.mul_le_mul hkp hkr
        _ = (p * r) ^ (Z.card - t) *
              (p ^ (t - (subZm A Z p).rank) * r ^ (t - (subZm A Z r).rank)) := by
            rw [mul_pow]; ring
        _ ≤ (p * r) ^ (Z.card - t) * 3 ^ Z.card := Nat.mul_le_mul_left _ hle
        _ = 3 ^ Z.card * (p * r) ^ (Z.card - t) := mul_comm _ _

/-- **Real form of the comparison:**
`|ker_p| |ker_r| ≤ 3^{|Z|} max(1, pr/ℓ)^{2|Z|/3} |ker_ℓ|`. -/
theorem kerOn_compare_real {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) (Z : Finset (Fin n))
    {p r ℓ : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r = 1 ∨ (r.Prime ∧ 3 < r ∧ r ≠ p))
    (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) [NeZero p] [NeZero r] [NeZero ℓ] :
    ((kerOn A Z p * kerOn A Z r : ℕ) : ℝ) ≤
      3 ^ Z.card * (max 1 (((p * r : ℕ) : ℝ) / ℓ)) ^ ((2 / 3 : ℝ) * Z.card) * kerOn A Z ℓ := by
  obtain ⟨v, hv, hlv, hk⟩ := kerOn_compare hA Z hp hp3 hr hℓ hℓ3
  set X := max 1 (((p * r : ℕ) : ℝ) / ℓ) with hX
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hX1 : 1 ≤ X := le_max_left _ _
  have h1 : (((p * r : ℕ) : ℝ)) ^ v ≤ X ^ v * (ℓ : ℝ) ^ v := by
    rw [show (((p * r : ℕ) : ℝ)) = (((p * r : ℕ) : ℝ) / ℓ) * ℓ by field_simp, mul_pow]
    gcongr
    exact le_max_right _ _
  have h2 : X ^ v ≤ X ^ ((2 / 3 : ℝ) * Z.card) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    have : ((3 * v : ℕ) : ℝ) ≤ ((2 * Z.card : ℕ) : ℝ) := by exact_mod_cast hv
    push_cast at this
    linarith
  have hlv' : (ℓ : ℝ) ^ v ≤ kerOn A Z ℓ := by exact_mod_cast hlv
  have hk' : ((kerOn A Z p * kerOn A Z r : ℕ) : ℝ) ≤ 3 ^ Z.card * (((p * r : ℕ) : ℝ)) ^ v := by
    exact_mod_cast hk
  calc ((kerOn A Z p * kerOn A Z r : ℕ) : ℝ) ≤ 3 ^ Z.card * (((p * r : ℕ) : ℝ)) ^ v := hk'
    _ ≤ 3 ^ Z.card * (X ^ v * (ℓ : ℝ) ^ v) := by gcongr
    _ ≤ 3 ^ Z.card * (X ^ ((2 / 3 : ℝ) * Z.card) * kerOn A Z ℓ) := by
        gcongr
    _ = 3 ^ Z.card * X ^ ((2 / 3 : ℝ) * Z.card) * kerOn A Z ℓ := by ring

theorem kerOn_le_kerCount (A : Matrix (Fin n) (Fin n) ℤ) (Z : Finset (Fin n)) (ℓ : ℕ)
    [NeZero ℓ] : kerOn A Z ℓ ≤ kerCount A ℓ := by
  classical
  unfold kerOn kerCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.2

end SharpSingularity
