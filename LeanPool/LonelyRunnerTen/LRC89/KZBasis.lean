/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Push
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.FlagBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.NearestPlane
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics
public import LeanPool.LonelyRunnerTen.LonelyRunner.FlagGeometry

/-!
# Unconditional Proof of `HypFlagCovolume` (`4 ≤ n ≤ 16`)

Adapts Allikvere's projected-lattice argument (arXiv:2609.02604v2, Sections 3.1–3.4) to
discharge the geometric hypothesis `HypFlagCovolume n` for `4 ≤ n ≤ 16` via
`FlagGeometry.hypFlagCovolume_of_kz_bound`.

1. **Unimodular Row Completion over `ℤ` (`exists_unimodular_completion`):**
   Every primitive integer vector `c : Fin (d + 1) → ℤ` (`∀ g : ℕ, (∀ i, (g : ℤ) ∣ c i) → g = 1`)
   is row `0` of an integer matrix `U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ` with `|U.det| = 1`,
   proved by dimension induction and a `2 × 2` Bézout block multiplication.

2. **Korkine–Zolotarev Projected-Lattice Basis (`exists_kz_projected_basis`):**
   Inductively selects shortest nonzero projected integer combinations on `v^⊥` via finite
   bounding-box minimization (`LinearEquiv.ofInjective` + `toContinuousLinearMap` +
   `Finset.exists_min_image`) and unimodular tail updates, proving Hermite's `3/4` ratio
   `3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar (i + 1))`.

3. **Rational Level-Set Collision & Prefix Gram–Schmidt Lower Bounds (`flagBRat_lt_prefix_sum`):**
   The reduction in Giri and Kravitz's Lemma 3.3, in the normalization of Allikvere's
   Section 3.2, supplies a positive integer vector with at most `n - r` distinct values in a
   rational subspace of dimension `r + 1` containing a positive vector.
   Applying `HypH n`, `nearest_plane_weighted`, and `ellipsoid_subset_avoidance`
   gives Allikvere's strict prefix inequality
   `flagBRat n r < ∑_{i < r} wNormSq q (bStar i)` for `1 ≤ r < n - 1`.
   See https://doi.org/10.1017/S0305004125101497.
-/

@[expose] public section

namespace LonelyRunner

open scoped BigOperators Matrix RealInnerProductSpace

/-! ## §1  Unimodular Integer Row Completion (`exists_unimodular_completion`) -/

section UnimodularCompletion

/-- Primitivity predicate on integer tuples `c : Fin m → ℤ`: only `g = 1 : ℕ` divides all entries.
-/
def IsPrimInt {m : ℕ} (c : Fin m → ℤ) : Prop :=
  ∀ g : ℕ, (∀ i : Fin m, (g : ℤ) ∣ c i) → g = 1

theorem isPrimInt_of_isPrimitive {n : ℕ} {v : Fin n → ℕ} (hprim : IsPrimitive v) :
    IsPrimInt (fun i => (v i : ℤ)) := by
  intro g hg
  exact hprim g (fun i => Int.natCast_dvd_natCast.mp (hg i))

/-- Equivalence `Fin (m + 2) ≃ Fin m ⊕ Fin 2` sending `0 ↦ inr 0`, `1..m ↦ inl (0..m-1)`,
and `m + 1 ↦ inr 1`, isolating row/col `0` and row/col `m + 1` in a `2 × 2` block. -/
private def splitFirstLast (m : ℕ) : Fin (m + 2) ≃ Fin m ⊕ Fin 2 where
  toFun i :=
    if h0 : i.val = 0 then Sum.inr 0
    else if hlast : i.val = m + 1 then Sum.inr 1
    else Sum.inl ⟨i.val - 1, by omega⟩
  invFun
    | Sum.inl j => ⟨j.val + 1, by omega⟩
    | Sum.inr k => if k.val = 0 then ⟨0, by omega⟩ else ⟨m + 1, by omega⟩
  left_inv i := by
    by_cases h0 : i.val = 0
    · ext; simp [h0]
    · by_cases hlast : i.val = m + 1
      · ext; simp [hlast]
      · ext; simp [h0, hlast]; omega
  right_inv s := by
    rcases s with j | k
    · simp; omega
    · fin_cases k
      · simp
      · simp

/-- Every primitive integer vector `c : Fin (d + 1) → ℤ` extends to an integer matrix
`U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ` with `U 0 = c` and `|U.det| = 1`. -/
theorem exists_unimodular_completion :
    ∀ (d : ℕ) (c : Fin (d + 1) → ℤ), IsPrimInt c →
      ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ, U 0 = c ∧ (U.det = 1 ∨ U.det = -1)
  | 0, c, hprim => by
    have h1 : (c 0).natAbs = 1 := hprim (c 0).natAbs (fun i => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi; exact Int.natAbs_dvd_self)
    let U : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of (fun _ _ => c 0)
    refine ⟨U, ?_, ?_⟩
    · ext j; have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
    · have hdet : U.det = c 0 := by simp [U]
      rw [hdet]
      rcases Int.natAbs_eq (c 0) with h | h <;> omega
  | m + 1, c, hprim => by
    let cHead : Fin (m + 1) → ℤ := fun i => c i.castSucc
    let a : ℤ := c (Fin.last (m + 1))
    let g : ℕ := (Finset.univ : Finset (Fin (m + 1))).gcd (fun i => (cHead i).natAbs)
    have hg_dvd : ∀ i : Fin (m + 1), (g : ℤ) ∣ cHead i := by
      intro i
      have h1 : g ∣ (cHead i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
      exact (Int.natCast_dvd.mpr h1)
    let c' : Fin (m + 1) → ℤ :=
      if g = 0 then Pi.single 0 1 else fun i => cHead i / (g : ℤ)
    have hcHead_eq : ∀ i : Fin (m + 1), cHead i = (g : ℤ) * c' i := by
      intro i
      by_cases hg0 : g = 0
      · have h0 : (cHead i).natAbs = 0 := by
          have hd : g ∣ (cHead i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
          rw [hg0] at hd
          exact Nat.eq_zero_of_zero_dvd hd
        have hci : cHead i = 0 := Int.natAbs_eq_zero.mp h0
        simp [c', hg0, hci]
      · simp only [c', hg0, ↓reduceIte]
        exact (Int.mul_ediv_cancel' (hg_dvd i)).symm
    have hc'_prim : IsPrimInt c' := by
      intro d hd
      by_cases hg0 : g = 0
      · have hd0 := hd 0
        simp only [c', hg0, ↓reduceIte, Pi.single_eq_same] at hd0
        exact Int.eq_one_of_dvd_one (Nat.cast_nonneg d) hd0 |> Nat.cast_injective
      · have hdg_dvd_head : ∀ i : Fin (m + 1), ((d * g : ℕ) : ℤ) ∣ cHead i := by
          intro i
          rw [hcHead_eq i, Nat.cast_mul, mul_comm (d : ℤ) (g : ℤ)]
          exact mul_dvd_mul_left (g : ℤ) (by simpa [c', hg0] using hd i)
        have hdg_nat : ∀ i : Fin (m + 1), d * g ∣ (cHead i).natAbs :=
          fun i => Int.natCast_dvd.mp (hdg_dvd_head i)
        have hdg_g : d * g ∣ g := Finset.dvd_gcd (fun i _ => hdg_nat i)
        have hpos : 0 < g := Nat.pos_of_ne_zero hg0
        have hle : d * g ≤ 1 * g := by simpa using Nat.le_of_dvd hpos hdg_g
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          rw [h0, zero_mul] at hdg_g
          exact hg0 (Nat.eq_zero_of_zero_dvd hdg_g)
        have hd_le1 : d ≤ 1 := Nat.le_of_mul_le_mul_right hle hpos
        omega
    obtain ⟨M', hM'0, hM'det⟩ := exists_unimodular_completion m c' hc'_prim
    have hcop : Nat.Coprime g a.natAbs := by
      apply Nat.coprime_of_dvd'
      intro p _ hp_g hp_a
      have hp1 : p = 1 := by
        apply hprim p
        intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · exact (Int.natCast_dvd_natCast.mpr hp_g).trans (hg_dvd i)
        · exact Int.natCast_dvd.mpr hp_a
      rw [hp1]
    have hbez : (1 : ℤ) = (g : ℤ) * Int.gcdA (g : ℤ) a + a * Int.gcdB (g : ℤ) a := by
      have h1 := Int.gcd_eq_gcd_ab (g : ℤ) a
      have hgcd_eq : Int.gcd (g : ℤ) a = 1 := by
        simpa [Int.gcd, Int.natAbs_natCast] using hcop
      rw [hgcd_eq] at h1
      simpa using h1
    set u : ℤ := Int.gcdA (g : ℤ) a
    set v : ℤ := -Int.gcdB (g : ℤ) a
    have hdet2 : (g : ℤ) * u - a * v = 1 := by dsimp only [u, v]; linarith
    -- Build `Mtilde : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ` = `diag(M', 1)` via `finSumFinEquiv`:
    let Mblk : Matrix (Fin (m + 1) ⊕ Fin 1) (Fin (m + 1) ⊕ Fin 1) ℤ :=
      Matrix.fromBlocks M' 0 0 (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let eSum : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) := finSumFinEquiv
    let Mtilde : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := Mblk.submatrix eSum.symm eSum.symm
    have hMtilde_det : Mtilde.det = M'.det := by
      dsimp only [Mtilde]
      rw [Matrix.det_submatrix_equiv_self]
      dsimp only [Mblk]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    -- Build `B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ` via `splitFirstLast m`:
    let B2 : Matrix (Fin 2) (Fin 2) ℤ := !![(g : ℤ), a; v, u]
    let Bblk : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℤ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 B2
    let eFL : Fin (m + 2) ≃ Fin m ⊕ Fin 2 := splitFirstLast m
    let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := Bblk.submatrix eFL eFL
    have hB_det : B.det = 1 := by
      dsimp only [B]
      rw [Matrix.det_submatrix_equiv_self]
      dsimp only [Bblk]
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_fin_two]
      exact hdet2
    let U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := B * Mtilde
    refine ⟨U, ?_, ?_⟩
    · ext j
      simp only [U, Matrix.mul_apply]
      -- Row 0 of `B` is `g` at col `0`, `a` at col `m + 1`, and `0` elsewhere:
      have hB0 : ∀ k : Fin (m + 2),
          B 0 k = if k = 0 then (g : ℤ) else if k = Fin.last (m + 1) then a else 0 := by
        intro k
        dsimp only [B, Bblk, eFL, splitFirstLast]
        by_cases hk0 : k.val = 0
        · have hk : k = 0 := Fin.ext hk0
          subst hk; simp [B2]
        · by_cases hkl : k.val = m + 1
          · have hk : k = Fin.last (m + 1) := Fin.ext hkl
            subst hk
            have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
            simp [hne, B2]
          · have hne0 : k ≠ 0 := fun h => hk0 (by simp [h])
            have hnel : k ≠ Fin.last (m + 1) := fun h => hkl (by simp [h])
            simp [hkl, hne0, hnel]
      simp_rw [hB0]
      have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) :=
        Fin.ext_iff.not.mpr (by simp)
      rw [Finset.sum_eq_add (0 : Fin (m + 2)) (Fin.last (m + 1)) h0_ne_last
        (fun k _ ⟨hk0, hkl⟩ => by simp [hk0, hkl])
        (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, h0_ne_last.symm]
      -- Evaluate `Mtilde 0 j` and `Mtilde (Fin.last (m + 1)) j`:
      have heSum0 : eSum.symm 0 = Sum.inl 0 := by
        apply eSum.injective
        rw [Equiv.apply_symm_apply]
        dsimp only [eSum]; ext; simp [finSumFinEquiv]
      have heSumL : eSum.symm (Fin.last (m + 1)) = Sum.inr 0 := by
        apply eSum.injective
        rw [Equiv.apply_symm_apply]
        dsimp only [eSum]; ext; simp [finSumFinEquiv]
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · have heSum_i : eSum.symm i.castSucc = Sum.inl i := by
          apply eSum.injective
          rw [Equiv.apply_symm_apply]
          dsimp only [eSum]; ext; simp [finSumFinEquiv]
        have hm0 : Mtilde 0 i.castSucc = c' i := by
          dsimp only [Mtilde]
          simp only [Matrix.submatrix_apply, heSum0, heSum_i, Mblk, Matrix.fromBlocks_apply₁₁]
          exact congrFun hM'0 i
        have hmL : Mtilde (Fin.last (m + 1)) i.castSucc = 0 := by
          dsimp only [Mtilde]
          simp [Matrix.submatrix_apply, heSumL, heSum_i, Mblk]
        rw [hm0, hmL, mul_zero, add_zero]
        exact (hcHead_eq i).symm
      · have hm0 : Mtilde 0 (Fin.last (m + 1)) = 0 := by
          dsimp only [Mtilde]
          simp [Matrix.submatrix_apply, heSum0, heSumL, Mblk]
        have hmL : Mtilde (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
          dsimp only [Mtilde]
          simp [Matrix.submatrix_apply, heSumL, Mblk]
        rw [hm0, hmL, mul_zero, zero_add, mul_one]
    · rw [Matrix.det_mul, hB_det, one_mul, hMtilde_det]
      exact hM'det

end UnimodularCompletion

/-! ## §2  Korkine–Zolotarev Projected-Lattice Basis (`exists_kz_projected_basis`) -/

section KZProjectedBasis

/-- Explicit Gram–Schmidt residual of `y` orthogonal (under `wInner q`) to `bStar 0 .. bStar (r -
1)`. -/
noncomputable def gsResidual {n m : ℕ} (q : Fin n → ℝ) (bStar : Fin m → (Fin n → ℝ))
    (r : ℕ) (y : Fin n → ℝ) : Fin n → ℝ :=
  y - ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
    (wInner q y (bStar i) / wNormSq q (bStar i)) • bStar i

private theorem gsResidual_add {n m : ℕ} (q : Fin n → ℝ) (bStar : Fin m → (Fin n → ℝ))
    (r : ℕ) (x y : Fin n → ℝ) :
    gsResidual q bStar r (x + y) = gsResidual q bStar r x + gsResidual q bStar r y := by
  unfold gsResidual
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
          (wInner q (x + y) (bStar i) / wNormSq q (bStar i)) • bStar i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
          (wInner q x (bStar i) / wNormSq q (bStar i)) • bStar i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
          (wInner q y (bStar i) / wNormSq q (bStar i)) • bStar i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wInner_add_left, add_div, add_smul]
  rw [hsum]
  abel

private theorem gsResidual_smul {n m : ℕ} (q : Fin n → ℝ) (bStar : Fin m → (Fin n → ℝ))
    (r : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    gsResidual q bStar r (c • x) = c • gsResidual q bStar r x := by
  unfold gsResidual
  rw [smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wInner_smul_left, mul_div_assoc, mul_smul]

private noncomputable def gsResidualLinear {n m : ℕ} (q : Fin n → ℝ)
    (bStar : Fin m → (Fin n → ℝ)) (r : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := gsResidual q bStar r
  map_add' := gsResidual_add q bStar r
  map_smul' := gsResidual_smul q bStar r

private theorem gsResidual_orth {n m : ℕ} {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {bStar : Fin m → (Fin n → ℝ)} {r : ℕ}
    (horth : ∀ ⦃i k : Fin m⦄, i < k → k.val < r → wInner q (bStar i) (bStar k) = 0)
    (hne0 : ∀ i : Fin m, i.val < r → bStar i ≠ 0)
    (y : Fin n → ℝ) {j : Fin m} (hj : j.val < r) :
    wInner q (bStar j) (gsResidual q bStar r y) = 0 := by
  unfold gsResidual
  rw [wInner_comm, wInner_sub_left]
  have hsum :
      wInner q (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
          (wInner q y (bStar i) / wNormSq q (bStar i)) • bStar i) (bStar j) =
        wInner q y (bStar j) := by
    have h1 : ∀ s : Finset (Fin m),
        wInner q (∑ i ∈ s, (wInner q y (bStar i) / wNormSq q (bStar i)) • bStar i) (bStar j) =
          ∑ i ∈ s, (wInner q y (bStar i) / wNormSq q (bStar i)) * wInner q (bStar i) (bStar j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => unfold wInner; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, wInner_add_left, wInner_smul_left, ih, Finset.sum_insert ha]
    rw [h1]
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin m => i.val < r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [Finset.sum_eq_single j]
    · have hnorm_ne : wNormSq q (bStar j) ≠ 0 :=
        fun h0 => hne0 j hj ((wNormSq_eq_zero_iff hq).mp h0)
      change (wInner q y (bStar j) / wNormSq q (bStar j)) * wNormSq q (bStar j) = _
      exact div_mul_cancel₀ _ hnorm_ne
    · intro i hi hij
      have hi_lt : i.val < r := (Finset.mem_filter.mp hi).2
      have h0 : wInner q (bStar i) (bStar j) = 0 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact horth hlt hj
        · rw [wInner_comm]; exact horth hgt hi_lt
      rw [h0, mul_zero]
    · intro hnot; exact absurd hj_mem hnot
  rw [hsum, wInner_comm q y (bStar j), wInner_comm q (bStar j) y, sub_self]

private theorem gsResidual_bStar_eq_zero {n m : ℕ} {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {bStar : Fin m → (Fin n → ℝ)} {r : ℕ}
    (horth : ∀ ⦃i k : Fin m⦄, i < k → k.val < r → wInner q (bStar i) (bStar k) = 0)
    (hne0 : ∀ i : Fin m, i.val < r → bStar i ≠ 0)
    {j : Fin m} (hj : j.val < r) :
    gsResidual q bStar r (bStar j) = 0 := by
  have hnorm0 : wNormSq q (gsResidual q bStar r (bStar j)) = 0 := by
    unfold wNormSq
    unfold gsResidual at *
    rw [wInner_sub_left]
    have h1 := gsResidual_orth hq horth hne0 (bStar j) hj
    unfold gsResidual at h1
    rw [h1]
    have h2 : ∀ s : Finset (Fin m), (∀ i ∈ s, i.val < r) →
        wInner q (∑ i ∈ s, (wInner q (bStar j) (bStar i) / wNormSq q (bStar i)) • bStar i)
          (bStar j - ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
            (wInner q (bStar j) (bStar i) / wNormSq q (bStar i)) • bStar i) = 0 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => unfold wInner; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, wInner_add_left, wInner_smul_left]
        have ha_lt : a.val < r := hs a (Finset.mem_insert_self a s)
        have horth_a := gsResidual_orth hq horth hne0 (bStar j) ha_lt
        unfold gsResidual at horth_a
        rw [horth_a, mul_zero, zero_add]
        exact ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [h2 _ (fun i hi => (Finset.mem_filter.mp hi).2), sub_zero]
  exact (wNormSq_eq_zero_iff hq).mp hnorm0

private theorem gsResidual_succ {n m : ℕ} (q : Fin n → ℝ) (bStar : Fin m → (Fin n → ℝ))
    {r : ℕ} (hr : r < m) (y : Fin n → ℝ) :
    gsResidual q bStar (r + 1) y =
      gsResidual q bStar r y -
        (wInner q y (bStar ⟨r, hr⟩) / wNormSq q (bStar ⟨r, hr⟩)) • bStar ⟨r, hr⟩ := by
  unfold gsResidual
  have hfilt :
      Finset.univ.filter (fun i : Fin m => i.val < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin m => i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < r) := by
    simp
  rw [hfilt, Finset.sum_insert hnot]
  abel

/-- An injective linear map of a nonempty coordinate lattice has a shortest nonzero vector. -/
private theorem exists_shortest_integer_vector {d n : ℕ}
    (Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hΨ_inj : Function.Injective Ψ) :
    ∃ aMin : Fin (d + 1) → ℤ, aMin ≠ 0 ∧
      ∀ a : Fin (d + 1) → ℤ, a ≠ 0 →
        ‖Ψ (fun s => (aMin s : ℝ))‖ ^ 2 ≤ ‖Ψ (fun s => (a s : ℝ))‖ ^ 2 := by
  let eΨ := LinearEquiv.ofInjective Ψ hΨ_inj
  let invCLM : LinearMap.range Ψ →L[ℝ] (Fin (d + 1) → ℝ) :=
    eΨ.symm.toLinearMap.toContinuousLinearMap
  set Cnorm : ℝ := ‖invCLM‖
  have hC0 : 0 ≤ Cnorm := norm_nonneg invCLM
  have h_op : ∀ a : Fin (d + 1) → ℝ, ‖a‖ ≤ Cnorm * ‖Ψ a‖ := by
    intro a
    have h1 := invCLM.le_opNorm ⟨Ψ a, LinearMap.mem_range_self Ψ a⟩
    have h2 : invCLM ⟨Ψ a, LinearMap.mem_range_self Ψ a⟩ = a :=
      eΨ.symm_apply_apply a
    rw [h2] at h1
    exact h1
  let e0Z : Fin (d + 1) → ℤ := Pi.single 0 1
  set R0 : ℝ := ‖Ψ (fun s => (e0Z s : ℝ))‖
  set Mbox : ℕ := Nat.ceil (Cnorm * R0)
  classical
  let box : Finset (Fin (d + 1) → ℤ) :=
    (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc (-(Mbox : ℤ)) (Mbox : ℤ))).erase 0
  have he0_in_box : e0Z ∈ box := by
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp [e0Z] at this
    · rw [Fintype.mem_piFinset]
      intro s
      rw [Finset.mem_Icc]
      have h1 : ‖(fun t : Fin (d + 1) => (e0Z t : ℝ))‖ ≤ Cnorm * R0 := h_op _
      have hs := (norm_le_pi_norm (fun t : Fin (d + 1) => (e0Z t : ℝ)) s).trans h1
      rw [Real.norm_eq_abs] at hs
      have hceil : Cnorm * R0 ≤ (Mbox : ℝ) := Nat.le_ceil _
      have habs : |(e0Z s : ℝ)| ≤ (Mbox : ℝ) := hs.trans hceil
      have habsZ : |(e0Z s : ℤ)| ≤ (Mbox : ℤ) := by exact_mod_cast habs
      exact abs_le.mp habsZ
  let obj : (Fin (d + 1) → ℤ) → ℝ := fun a => ‖Ψ (fun s => (a s : ℝ))‖ ^ 2
  obtain ⟨aMin, haMin_mem, haMin_le⟩ :=
    Finset.exists_min_image box obj ⟨e0Z, he0_in_box⟩
  have haMin_ne0 : aMin ≠ 0 := (Finset.mem_erase.mp haMin_mem).1
  have haMin_global : ∀ a : Fin (d + 1) → ℤ, a ≠ 0 → obj aMin ≤ obj a := by
    intro a ha0
    by_cases hle0 : ‖Ψ (fun s => (a s : ℝ))‖ ≤ R0
    · apply haMin_le
      rw [Finset.mem_erase]
      refine ⟨ha0, ?_⟩
      rw [Fintype.mem_piFinset]
      intro s
      rw [Finset.mem_Icc]
      have h1 : ‖(fun t : Fin (d + 1) => (a t : ℝ))‖ ≤ Cnorm * R0 :=
        (h_op _).trans (mul_le_mul_of_nonneg_left hle0 hC0)
      have hs := (norm_le_pi_norm (fun t : Fin (d + 1) => (a t : ℝ)) s).trans h1
      rw [Real.norm_eq_abs] at hs
      have habs : |(a s : ℝ)| ≤ (Mbox : ℝ) := hs.trans (Nat.le_ceil _)
      have habsZ : |a s| ≤ (Mbox : ℤ) := by exact_mod_cast habs
      exact abs_le.mp habsZ
    · push Not at hle0
      have he0_le : obj aMin ≤ obj e0Z := haMin_le e0Z he0_in_box
      have hlt_sq : R0 ^ 2 < obj a :=
        pow_lt_pow_left₀ hle0 (norm_nonneg _) (by decide)
      dsimp only [obj] at he0_le
      exact he0_le.trans hlt_sq.le
  exact ⟨aMin, haMin_ne0, haMin_global⟩

/-- A tail combination with zero Gram–Schmidt residual has zero coefficients. -/
private theorem eq_zero_of_tail_residual_eq_zero {m r d : ℕ} (hd_eq : d + 1 = m - r)
    (vR : Fin (m + 1) → ℝ) (z : Fin m → Fin (m + 1) → ℤ)
    (q : Fin (m + 1) → ℝ) (bStar : Fin m → Fin (m + 1) → ℝ)
    (hdet : |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1)
    (a : Fin (d + 1) → ℝ) :
    let tailIdx : Fin (d + 1) → Fin m := fun s => ⟨r + s.val, by omega⟩
    let wVec := fun j : Fin m => wProjOff q vR (fun k => (z j k : ℝ))
    (∀ i : Fin m, i.val < r → bStar i ∈ Submodule.span ℝ (wVec '' {j : Fin m | j.val < r})) →
    gsResidual q bStar r (∑ s : Fin (d + 1), a s • wVec (tailIdx s)) = 0 →
    a = 0 := by
  intro tailIdx wVec hbStar_span hres0
  -- Thus `∑ s, a s • wVec (tailIdx s) ∈ span {bStar i | i < r} ≤ span {wVec i | i < r}`:
  have hmem_b : ∑ s : Fin (d + 1), a s • wVec (tailIdx s) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < r),
        (wInner q (∑ s : Fin (d + 1), a s • wVec (tailIdx s)) (bStar i) /
          wNormSq q (bStar i)) • bStar i :=
    sub_eq_zero.mp hres0
  -- Express as a linear dependence of rows of `R₀ = borderedBasis vR zR`:
  let R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    borderedBasis vR (fun i k => (z i k : ℝ))
  have hR₀_det_ne : R₀.det ≠ 0 := by
    intro h0; rw [h0] at hdet; norm_num at hdet
  -- Every `wVec j` is `(z j : ℝ) - α_j • vR`, and every `bStar i` (`i < r`) lies in
  -- `span {vR, z 0, ..., z (r - 1)}`:
  let S_pref : Submodule ℝ (Fin (m + 1) → ℝ) :=
    Submodule.span ℝ (R₀ '' {l : Fin (m + 1) | l.val ≤ r})
  have hv_pref : vR ∈ S_pref := by
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    ext k; simp [R₀, borderedBasis]
  have hz_pref : ∀ i : Fin m, i.val < r → (fun k => (z i k : ℝ)) ∈ S_pref := by
    intro i hi
    refine Submodule.subset_span ⟨i.succ, by simp; omega, ?_⟩
    ext k; simp [R₀, borderedBasis]
  have hw_pref : ∀ i : Fin m, i.val < r → wVec i ∈ S_pref := by
    intro i hi
    dsimp only [wVec, wProjOff]
    exact Submodule.sub_mem _ (hz_pref i hi) (Submodule.smul_mem _ _ hv_pref)
  have hb_pref : ∀ i : Fin m, i.val < r → bStar i ∈ S_pref := by
    intro i hi
    have hsub : Submodule.span ℝ (wVec '' {j : Fin m | j.val < r}) ≤ S_pref := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hw_pref j hj
    exact hsub (hbStar_span i hi)
  have htail_mem : ∑ s : Fin (d + 1), a s • (fun k => (z (tailIdx s) k : ℝ)) ∈ S_pref := by
    have h1 : ∑ s : Fin (d + 1), a s • wVec (tailIdx s) ∈ S_pref := by
      rw [hmem_b]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (hb_pref i (Finset.mem_filter.mp hi).2)
    have h2 : ∑ s : Fin (d + 1), a s • ((fun k => (z (tailIdx s) k : ℝ)) - wVec (tailIdx s)) ∈
        S_pref := by
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      dsimp only [wVec, wProjOff]
      rw [sub_sub_cancel]
      exact Submodule.smul_mem _ _ hv_pref
    have heq : ∑ s : Fin (d + 1), a s • (fun k => (z (tailIdx s) k : ℝ)) =
        (∑ s : Fin (d + 1), a s • wVec (tailIdx s)) +
        (∑ s : Fin (d + 1), a s • ((fun k => (z (tailIdx s) k : ℝ)) - wVec (tailIdx s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← smul_add, add_sub_cancel]
    rw [heq]
    exact Submodule.add_mem _ h1 h2
  -- Any element of `S_pref` has coefficients supported on `l.val ≤ r` in row basis `R₀`:
  -- Use `R₀ᵀ⁻¹` or linear independence of rows of `R₀`:
  have hR₀_linInd : LinearIndependent ℝ (fun l : Fin (m + 1) => R₀ l) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hR₀_det_ne
  -- Build coefficient vector ` coeff : Fin (m + 1) → ℝ ` of the tail sum:
  let tailSet : Set (Fin (m + 1)) := {l : Fin (m + 1) | r < l.val}
  have htail_span : ∑ s : Fin (d + 1), a s • (fun k => (z (tailIdx s) k : ℝ)) ∈
      Submodule.span ℝ (R₀ '' tailSet) := by
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨(tailIdx s).succ, ?_, ?_⟩
    · change r < (tailIdx s).val + 1; dsimp [tailIdx]; omega
    · ext k; simp [R₀, borderedBasis]
  have hdisj : Disjoint ({l : Fin (m + 1) | l.val ≤ r}) tailSet := by
    rw [Set.disjoint_left]
    intro l h1 h2
    change l.val ≤ r at h1
    change r < l.val at h2
    omega
  have hinf_bot : S_pref ⊓ Submodule.span ℝ (R₀ '' tailSet) = ⊥ :=
    hR₀_linInd.disjoint_span_image hdisj |> disjoint_iff.mp
  have hzero_sum : ∑ s : Fin (d + 1), a s • (fun k => (z (tailIdx s) k : ℝ)) = 0 := by
    have hmem_inf : ∑ s : Fin (d + 1), a s • (fun k => (z (tailIdx s) k : ℝ)) ∈
        S_pref ⊓ Submodule.span ℝ (R₀ '' tailSet) := ⟨htail_mem, htail_span⟩
    rwa [hinf_bot, Submodule.mem_bot] at hmem_inf
  -- Since `s ↦ (tailIdx s).succ` is injective, `hR₀_linInd.comp` gives `a = 0`:
  have hinj_idx : Function.Injective (fun s : Fin (d + 1) => (tailIdx s).succ) := by
    intro s₁ s₂ h
    have hv := congrArg Fin.val h
    dsimp [tailIdx] at hv
    ext; omega
  have htail_linInd : LinearIndependent ℝ
      (fun s : Fin (d + 1) => (fun k => (z (tailIdx s) k : ℝ))) := by
    have h1 := hR₀_linInd.comp (fun s : Fin (d + 1) => (tailIdx s).succ) hinj_idx
    convert h1 using 1
    ext s k; simp [R₀, borderedBasis]
  exact Fintype.linearIndependent_iff.mp htail_linInd a hzero_sum |> funext

/-- A shortest nonzero integral vector for an injective linear map is primitive. -/
private theorem isPrimInt_of_shortest {d n : ℕ}
    (Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hΨ_inj : Function.Injective Ψ)
    (aMin : Fin (d + 1) → ℤ) (haMin_ne0 : aMin ≠ 0)
    (haMin_global : ∀ a : Fin (d + 1) → ℤ, a ≠ 0 →
      ‖Ψ (fun s => (aMin s : ℝ))‖ ^ 2 ≤ ‖Ψ (fun s => (a s : ℝ))‖ ^ 2) :
    IsPrimInt aMin := by
  intro g hg
  by_cases hg0 : g = 0
  · exfalso; apply haMin_ne0; ext s
    have hds := hg s; rw [hg0, Nat.cast_zero, zero_dvd_iff] at hds; exact hds
  · let aDiv : Fin (d + 1) → ℤ := fun s => aMin s / (g : ℤ)
    have hmul : ∀ s, aMin s = (g : ℤ) * aDiv s :=
      fun s => (Int.mul_ediv_cancel' (hg s)).symm
    have haDiv_ne0 : aDiv ≠ 0 := by
      intro h0; apply haMin_ne0; ext s; rw [hmul s, h0, Pi.zero_apply, mul_zero]
    have hle := haMin_global aDiv haDiv_ne0
    have hΨ_mul : Ψ (fun s => (aMin s : ℝ)) = (g : ℝ) • Ψ (fun s => (aDiv s : ℝ)) := by
      have hfun : (fun s : Fin (d + 1) => (aMin s : ℝ)) =
          (g : ℝ) • (fun s : Fin (d + 1) => (aDiv s : ℝ)) := by
        ext s; simp [hmul s]
      rw [hfun, map_smul]
    have hpos_div : 0 < ‖Ψ (fun s => (aDiv s : ℝ))‖ := by
      refine norm_pos_iff.mpr fun h0 => haDiv_ne0 ?_
      have hR0 : (fun s : Fin (d + 1) => (aDiv s : ℝ)) = 0 :=
        hΨ_inj (by rw [h0, map_zero])
      ext s
      have hs : (aDiv s : ℝ) = 0 := congrFun hR0 s
      exact_mod_cast hs
    rw [hΨ_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg g), mul_pow] at hle
    have hsq_pos : 0 < ‖Ψ (fun s => (aDiv s : ℝ))‖ ^ 2 := sq_pos_of_pos hpos_div
    have hg2_le1 : (g : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hg2_nat : g ^ 2 ≤ 1 := by exact_mod_cast hg2_le1
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
    nlinarith

/-- A unimodular change of tail rows preserves the absolute determinant of a bordered basis. -/
private theorem abs_det_borderedBasis_tail_change {m r d : ℕ} (hd_eq : d + 1 = m - r)
    (hr : r < m) (vR : Fin (m + 1) → ℝ) (z : Fin m → Fin (m + 1) → ℤ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (hUdet : U.det = 1 ∨ U.det = -1)
    (hdet : |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1) :
    let tailIdx : Fin (d + 1) → Fin m := fun s => ⟨r + s.val, by omega⟩
    let z' : Fin m → (Fin (m + 1) → ℤ) := fun i =>
      if hi : i.val < r then z i
      else ∑ t : Fin (d + 1), U ⟨i.val - r, by omega⟩ t • z (tailIdx t)
    |(borderedBasis vR (fun i k => (z' i k : ℝ))).det| = 1 := by
  intro tailIdx z'
  have hz'_lt : ∀ i : Fin m, i.val < r → z' i = z i := fun i hi => by simp [z', hi]
  let eTail : Fin (m + 1) ≃ Fin (r + 1) ⊕ Fin (d + 1) :=
    (finSumFinEquiv.trans (Fin.castOrderIso (by omega : (r + 1) + (d + 1) = m + 1)).toEquiv).symm
  let Tblk : Matrix (Fin (r + 1) ⊕ Fin (d + 1)) (Fin (r + 1) ⊕ Fin (d + 1)) ℝ :=
    Matrix.fromBlocks 1 0 0 ((Int.castRingHom ℝ).mapMatrix U)
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Tblk.submatrix eTail eTail
  have hT_det : |T.det| = 1 := by
    dsimp only [T]
    rw [Matrix.det_submatrix_equiv_self]
    dsimp only [Tblk]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
      ← RingHom.map_det (Int.castRingHom ℝ)]
    rcases hUdet with h1 | h1 <;> simp [h1]
  have hmul_mat :
      borderedBasis vR (fun i k => (z' i k : ℝ)) =
        T * borderedBasis vR (fun i k => (z i k : ℝ)) := by
    ext i k
    simp only [Matrix.mul_apply]
    have heTail : ∀ l : Fin (m + 1),
        eTail l = if hl : l.val < r + 1 then Sum.inl ⟨l.val, hl⟩
                  else Sum.inr ⟨l.val - (r + 1), by omega⟩ := by
      intro l
      apply eTail.symm.injective
      rw [Equiv.symm_apply_apply]
      by_cases hl : l.val < r + 1
      · simp only [hl, ↓reduceDIte]
        ext; simp [eTail, finSumFinEquiv]
      · simp only [hl, ↓reduceDIte]
        ext; simp [eTail, finSumFinEquiv]; omega
    by_cases hi : i.val < r + 1
    · -- First `r + 1` rows are unchanged:
      have hTi : ∀ l : Fin (m + 1), T i l = if l = i then 1 else 0 := by
        intro l
        dsimp only [T]
        simp only [Matrix.submatrix_apply, heTail i, hi, ↓reduceDIte]
        by_cases hl : l.val < r + 1
        · simp only [heTail l, hl, ↓reduceDIte, Tblk, Matrix.fromBlocks_apply₁₁,
            Matrix.one_apply, Fin.ext_iff]
          by_cases hli : i.val = l.val <;> simp [hli, eq_comm]
        · have hne : l ≠ i := fun h => hl (h ▸ hi)
          simp [heTail l, hl, Tblk, hne]
      simp_rw [hTi]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simp [borderedBasis]
      · have hi0_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hilt : i.val - 1 < r := by omega
        simp only [borderedBasis, Matrix.of_apply, hi0_val, ↓reduceDIte]
        rw [hz'_lt ⟨i.val - 1, by omega⟩ hilt]
    · -- Tail rows `i.val ≥ r + 1`:
      have hi0_val : i.val ≠ 0 := by omega
      have hnot_lt : ¬ (i.val - 1 < r) := by omega
      let s : Fin (d + 1) := ⟨i.val - (r + 1), by omega⟩
      have hTi : ∀ l : Fin (m + 1),
          T i l = if hl : l.val < r + 1 then 0
                  else (U s ⟨l.val - (r + 1), by omega⟩ : ℝ) := by
        intro l
        dsimp only [T]
        simp only [Matrix.submatrix_apply, heTail i, hi, ↓reduceDIte]
        by_cases hl : l.val < r + 1
        · simp [heTail l, hl, Tblk]
        · simp [heTail l, hl, Tblk, s]
      simp_rw [hTi]
      -- Sum over `t : Fin (d + 1)` via `l = (tailIdx t).succ`:
      have hbij : ∑ l : Fin (m + 1),
          (if hl : l.val < r + 1 then 0 else (U s ⟨l.val - (r + 1), by omega⟩ : ℝ)) *
            borderedBasis vR (fun j k' => (z j k' : ℝ)) l k =
          ∑ t : Fin (d + 1), (U s t : ℝ) * (z (tailIdx t) k : ℝ) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun t : Fin (d + 1) => (tailIdx t).succ))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun t _ => ?_
            have hnl : ¬ ((tailIdx t).succ.val < r + 1) := by dsimp [tailIdx]; omega
            have hl_ne0 : (tailIdx t).succ.val ≠ 0 := by simp
            have hfin1 : (⟨(tailIdx t).succ.val - (r + 1), by omega⟩ : Fin (d + 1)) = t := by
              ext; dsimp [tailIdx]; simp
            have hfin2 : (⟨(tailIdx t).succ.val - 1, by omega⟩ : Fin m) = tailIdx t := by
              ext; simp
            simp only [hnl, ↓reduceDIte, hfin1, borderedBasis, Matrix.of_apply, hl_ne0, hfin2]
          · intro t₁ _ t₂ _ h
            have hv := congrArg Fin.val h; dsimp [tailIdx] at hv; ext; omega
        · intro l _ hl_not
          by_cases hlt : l.val < r + 1
          · simp [hlt]
          · exfalso; apply hl_not
            rw [Finset.mem_image]
            refine ⟨⟨l.val - (r + 1), by omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp [tailIdx]; omega
      rw [hbij]
      have hfin_s : (⟨i.val - 1 - r, by omega⟩ : Fin (d + 1)) = s := by ext; dsimp [s]; omega
      simp only [borderedBasis, Matrix.of_apply, hi0_val, ↓reduceDIte, z', hnot_lt, hfin_s,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  rw [hmul_mat, Matrix.det_mul, abs_mul, hT_det, one_mul, hdet]

/-- The remaining rows of a unimodular completion form a bordered basis with determinant ±1. -/
private theorem exists_borderedBasis_of_primitive {m : ℕ}
    {v : Fin (m + 1) → ℕ} (hprim : IsPrimitive v) :
    let vR : Fin (m + 1) → ℝ := fun k => (v k : ℝ)
    ∃ z : Fin m → Fin (m + 1) → ℤ, |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 := by
  intro vR
  obtain ⟨U₀, hU₀_0, hU₀_det⟩ :=
    exists_unimodular_completion m (fun k => (v k : ℤ)) (isPrimInt_of_isPrimitive hprim)
  let zInit : Fin m → (Fin (m + 1) → ℤ) := fun i => U₀ i.succ
  have hdetInit : |(borderedBasis vR (fun i k => (zInit i k : ℝ))).det| = 1 := by
    have hmat : borderedBasis vR (fun i k => (zInit i k : ℝ)) =
        (Int.castRingHom ℝ).mapMatrix U₀ := by
      ext i k
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp only [borderedBasis, Matrix.of_apply, Fin.val_zero, ↓reduceDIte,
          RingHom.mapMatrix_apply, Matrix.map_apply]
        have hk := congrFun hU₀_0 k
        rw [hk]; simp [vR]
      · simp only [borderedBasis, Matrix.of_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
          RingHom.mapMatrix_apply, Matrix.map_apply, zInit]
        congr 2
    rw [hmat, ← RingHom.map_det (Int.castRingHom ℝ)]
    rcases hU₀_det with h1 | h1 <;> simp [h1]
  exact ⟨zInit, hdetInit⟩

/-- A triangular residual belongs to the span of the corresponding original prefix. -/
private theorem residual_mem_span_prefix {m : ℕ} (r : ℕ) {qtype : Type*}
    [AddCommGroup qtype] [Module ℝ qtype] (wVec bStar : Fin m → qtype)
    (hgs : ∀ k : Fin m, k.val < r →
      wVec k - bStar k ∈ Submodule.span ℝ (wVec '' {i : Fin m | i < k})) :
    ∀ i : Fin m, i.val < r → bStar i ∈ Submodule.span ℝ (wVec '' {j : Fin m | j.val < r}) := by
  intro i hi
  have hwi : wVec i ∈ Submodule.span ℝ (wVec '' {j : Fin m | j.val < r}) :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hsub : Submodule.span ℝ (wVec '' {j : Fin m | j < i}) ≤
      Submodule.span ℝ (wVec '' {j : Fin m | j.val < r}) :=
    Submodule.span_mono (Set.image_mono fun j (hj : j < i) =>
      show j.val < r from lt_trans (show j.val < i.val from hj) hi)
  have hdiff := hsub (hgs i hi)
  have heq : bStar i = wVec i - (wVec i - bStar i) := (sub_sub_cancel _ _).symm
  rw [heq]
  exact Submodule.sub_mem _ hwi hdiff

/-- The unimodular tail change preserves the shortest-vector conditions of the enlarged prefix. -/
private theorem residual_minimal_after_tail_change {m r d : ℕ}
    (hd_eq : d + 1 = m - r) (hr : r < m)
    (q : Fin (m + 1) → ℝ)
    (bStar bStar' wVec wVec' : Fin m → Fin (m + 1) → ℝ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (hUdet : U.det = 1 ∨ U.det = -1)
    (aMin : Fin (d + 1) → ℤ)
    (Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (haMin_global : ∀ a : Fin (d + 1) → ℤ, a ≠ 0 →
      ‖Ψ (fun s => (aMin s : ℝ))‖ ^ 2 ≤ ‖Ψ (fun s => (a s : ℝ))‖ ^ 2)
    (hbStar'_lt : ∀ i : Fin m, i.val < r → bStar' i = bStar i)
    (hbStar'_r : bStar' ⟨r, hr⟩ = gsResidual q bStar r (wVec' ⟨r, hr⟩))
    (hgsRes_eq : ∀ l ≤ r, ∀ y, gsResidual q bStar' l y = gsResidual q bStar l y)
    (hwVec'_lt : ∀ i : Fin m, i.val < r → wVec' i = wVec i)
    (hmin : ∀ (i : Fin m), i.val < r →
      ∀ c : Fin m → ℤ, (∀ j : Fin m, j < i → c j = 0) → (∃ j : Fin m, i ≤ j ∧ c j ≠ 0) →
        wNormSq q (bStar i) ≤ wNormSq q (gsResidual q bStar i.val
          (∑ j : Fin m, (c j : ℝ) • wVec j))) :
    let tailIdx : Fin (d + 1) → Fin m := fun s => ⟨r + s.val, by omega⟩
    (∀ s : Fin (d + 1), wVec' (tailIdx s) =
      ∑ t : Fin (d + 1), (U s t : ℝ) • wVec (tailIdx t)) →
    (∀ a : Fin (d + 1) → ℝ, ‖Ψ a‖ ^ 2 =
      wNormSq q (gsResidual q bStar r (∑ s : Fin (d + 1), a s • wVec (tailIdx s)))) →
    (wVec' ⟨r, hr⟩ = ∑ t : Fin (d + 1), (aMin t : ℝ) • wVec (tailIdx t)) →
    ∀ (i : Fin m), i.val < r + 1 →
      ∀ c : Fin m → ℤ, (∀ j : Fin m, j < i → c j = 0) → (∃ j : Fin m, i ≤ j ∧ c j ≠ 0) →
        wNormSq q (bStar' i) ≤ wNormSq q (gsResidual q bStar' i.val
          (∑ j : Fin m, (c j : ℝ) • wVec' j)) := by
  intro tailIdx hwVec'_ge hΨ_norm_sq hwVec'_r
  let bNew := gsResidual q bStar r (wVec' ⟨r, hr⟩)
  intro i hi c hc_zero hc_nz
  let cTail : Fin (d + 1) → ℤ := fun s => c (tailIdx s)
  let cOldTail : Fin (d + 1) → ℤ := fun t => ∑ s : Fin (d + 1), cTail s * U s t
  let cOld : Fin m → ℤ := fun j =>
    if hj : j.val < r then c j else cOldTail ⟨j.val - r, by omega⟩
  have hsum_eq :
      ∑ j : Fin m, (c j : ℝ) • wVec' j = ∑ j : Fin m, (cOld j : ℝ) • wVec j := by
    have hsplit : ∀ f : Fin m → (Fin (m + 1) → ℝ),
        ∑ j : Fin m, f j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r), f j) +
          (∑ s : Fin (d + 1), f (tailIdx s)) := by
      intro f
      have hcompl :=
        (Finset.sum_compl_add_sum (Finset.univ.filter (fun j : Fin m => j.val < r)) f).symm
      rw [hcompl, add_comm (∑ x ∈ (Finset.univ.filter (fun j : Fin m => j.val < r))ᶜ, f x)]
      congr 1
      refine (Finset.sum_bij (fun s _ => tailIdx s) ?_ ?_ ?_ ?_).symm
      · intro s _; simp [tailIdx]
      · intro s₁ _ s₂ _ h; have hv := congrArg Fin.val h; dsimp [tailIdx] at hv; ext; omega
      · intro j hj
        have hge : ¬ j.val < r := by simpa using hj
        exact ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _, by ext; dsimp [tailIdx]; omega⟩
      · intros; rfl
    rw [hsplit, hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j.val < r := (Finset.mem_filter.mp hj).2
      simp [cOld, hlt, hwVec'_lt j hlt]
    · simp_rw [hwVec'_ge]
      have h1 : ∑ s : Fin (d + 1), (c (tailIdx s) : ℝ) •
          ∑ t : Fin (d + 1), (U s t : ℝ) • wVec (tailIdx t) =
        ∑ t : Fin (d + 1), (∑ s : Fin (d + 1), (c (tailIdx s) : ℝ) * (U s t : ℝ)) •
          wVec (tailIdx t) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_smul]
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnot : ¬ (tailIdx t).val < r := by dsimp [tailIdx]; omega
      have hfin : (⟨(tailIdx t).val - r, by omega⟩ : Fin (d + 1)) = t := by
        ext; dsimp [tailIdx]; omega
      dsimp only [cOld, cOldTail, cTail]
      simp only [hnot, ↓reduceDIte, hfin]
      push_cast; rfl
  have hcOldTail_ne0 : cTail ≠ 0 → cOldTail ≠ 0 := by
    intro hct h0
    have hmul0 : ∀ s : Fin (d + 1), U.det * cTail s = 0 := by
      intro s
      have hval : ∑ t : Fin (d + 1), cOldTail t * U.adjugate t s = U.det * cTail s := by
        dsimp only [cOldTail]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h2 : ∑ s' : Fin (d + 1), ∑ t : Fin (d + 1), cTail s' * U s' t * U.adjugate t s =
            ∑ s' : Fin (d + 1), cTail s' * (U * U.adjugate) s' s := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        rw [h2, Matrix.mul_adjugate]
        simp [Matrix.one_apply, mul_comm]
      rw [← hval]
      simp [h0]
    apply hct; ext s
    simp only [Pi.zero_apply]
    have hs := hmul0 s
    rcases hUdet with h1 | h1
    · rw [h1, one_mul] at hs; exact hs
    · rw [h1, neg_one_mul, neg_eq_zero] at hs; exact hs
  by_cases hir : i.val < r
  · rw [hbStar'_lt i hir, hgsRes_eq i.val (le_of_lt hir)]
    change wNormSq q (bStar i) ≤ wNormSq q (gsResidual q bStar i.val (∑ j : Fin m,
      (c j : ℝ) • wVec' j))
    rw [hsum_eq]
    refine hmin i hir cOld (fun j hj => ?_) ?_
    · have hjl : j.val < r := lt_trans (show j.val < i.val from hj) hir
      simp [cOld, hjl, hc_zero j hj]
    · obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hc_nz
      by_cases hj₀_lt : j₀.val < r
      · exact ⟨j₀, hj₀_ge, by simp [cOld, hj₀_lt, hj₀_ne]⟩
      · have hct_ne : cTail ≠ 0 := by
          intro h0
          have hs := congrFun h0 ⟨j₀.val - r, by omega⟩
          dsimp [cTail, tailIdx] at hs
          have hfin : (⟨r + (j₀.val - r), by omega⟩ : Fin m) = j₀ := Fin.ext (by simp; omega)
          rw [hfin] at hs
          exact hj₀_ne hs
        have hcot_ne := hcOldTail_ne0 hct_ne
        have hex : ∃ t : Fin (d + 1), cOldTail t ≠ 0 := by
          by_contra hall; push Not at hall; exact hcot_ne (funext hall)
        obtain ⟨t, ht⟩ := hex
        refine ⟨tailIdx t, by change i.val ≤ r + t.val; omega, ?_⟩
        have hnl : ¬ (tailIdx t).val < r := by dsimp [tailIdx]; omega
        have hfin : (⟨(tailIdx t).val - r, by omega⟩ : Fin (d + 1)) = t := by
          ext; dsimp [tailIdx]; omega
        simp [cOld, hnl, hfin, ht]
  · -- `i = ⟨r, hr⟩`: compare directly with `haMin_global cOldTail`!
    have hieq : i = ⟨r, hr⟩ := Fin.ext (by simp; omega)
    subst hieq
    rw [hbStar'_r, hgsRes_eq r le_rfl]
    change wNormSq q bNew ≤ wNormSq q (gsResidual q bStar r (∑ j : Fin m, (c j : ℝ) • wVec' j))
    rw [hsum_eq]
    have hpref0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r),
        (cOld j : ℝ) • wVec j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : j.val < r := (Finset.mem_filter.mp hj).2
      have hcj : c j = 0 := hc_zero j hlt
      simp [cOld, hlt, hcj]
    have htot_eq : ∑ j : Fin m, (cOld j : ℝ) • wVec j =
        ∑ t : Fin (d + 1), (cOldTail t : ℝ) • wVec (tailIdx t) := by
      have hcompl :=
        (Finset.sum_compl_add_sum (Finset.univ.filter (fun j : Fin m => j.val < r))
          (fun j => (cOld j : ℝ) • wVec j)).symm
      rw [hcompl, hpref0, add_zero]
      refine (Finset.sum_bij (fun t _ => tailIdx t) ?_ ?_ ?_ ?_).symm
      · intro t _; simp [tailIdx]
      · intro t₁ _ t₂ _ h; have hv := congrArg Fin.val h; dsimp [tailIdx] at hv; ext; omega
      · intro j hj
        have hge : ¬ j.val < r := by simpa using hj
        exact ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _, by ext; dsimp [tailIdx]; omega⟩
      · intro t _
        have hnl : ¬ (tailIdx t).val < r := by dsimp [tailIdx]; omega
        have hfin : (⟨(tailIdx t).val - r, by omega⟩ : Fin (d + 1)) = t := by
          ext; dsimp [tailIdx]; omega
        simp [cOld, hnl, hfin]
    rw [htot_eq]
    have hct_ne : cTail ≠ 0 := by
      obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hc_nz
      intro h0
      have hs := congrFun h0 ⟨j₀.val - r, by change r ≤ j₀.val at hj₀_ge; omega⟩
      dsimp [cTail, tailIdx] at hs
      have hfin : (⟨r + (j₀.val - r), by omega⟩ : Fin m) = j₀ :=
        Fin.ext (by change r ≤ j₀.val at hj₀_ge; simp; omega)
      rw [hfin] at hs
      exact hj₀_ne hs
    have hle := haMin_global cOldTail (hcOldTail_ne0 hct_ne)
    rw [hΨ_norm_sq, hΨ_norm_sq, ← hwVec'_r] at hle
    exact hle

/-- The shortest-vector condition bounds the ratio of successive Gram–Schmidt lengths. -/
private theorem hermite_ratio_of_residual_minimal {m : ℕ}
    (q : Fin (m + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (bStar wVec : Fin m → Fin (m + 1) → ℝ)
    (hb_def : ∀ i : Fin m, i.val < m → bStar i = gsResidual q bStar i.val (wVec i))
    (horth : ∀ ⦃i k : Fin m⦄, i < k → k.val < m → wInner q (bStar i) (bStar k) = 0)
    (hmin : ∀ (i : Fin m), i.val < m →
      ∀ c : Fin m → ℤ, (∀ j : Fin m, j < i → c j = 0) → (∃ j : Fin m, i ≤ j ∧ c j ≠ 0) →
        wNormSq q (bStar i) ≤ wNormSq q (gsResidual q bStar i.val
          (∑ j : Fin m, (c j : ℝ) • wVec j))) :
    ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar ⟨i.val + 1, h⟩) := by
  intro (i : Fin m) hi1
  let i1 : Fin m := ⟨i.val + 1, hi1⟩
  have hb_i : bStar i = gsResidual q bStar i.val (wVec i) := hb_def i i.isLt
  have hb_i1 : bStar i1 = gsResidual q bStar (i.val + 1) (wVec i1) := hb_def i1 hi1
  rw [gsResidual_succ q bStar i.isLt (wVec i1)] at hb_i1
  have hi_cast : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.ext rfl
  rw [hi_cast] at hb_i1
  set μ : ℝ := wInner q (wVec i1) (bStar i) / wNormSq q (bStar i)
  have hpi_i1 : gsResidual q bStar i.val (wVec i1) = bStar i1 + μ • bStar i := by
    rw [hb_i1]; abel
  set t : ℤ := round μ
  have ht_half : |μ - (t : ℝ)| ≤ 1 / 2 := by
    have h1 : |μ - (round μ : ℝ)| ≤ |μ - (⌊μ⌋ : ℝ)| := round_le μ ⌊μ⌋
    have h2 : |μ - (round μ : ℝ)| ≤ |μ - ((⌊μ⌋ + 1 : ℤ) : ℝ)| := round_le μ (⌊μ⌋ + 1)
    have hfl : (⌊μ⌋ : ℝ) ≤ μ := Int.floor_le μ
    have hlt : μ < (⌊μ⌋ : ℝ) + 1 := Int.lt_floor_add_one μ
    have hrhs1 : |μ - (⌊μ⌋ : ℝ)| = μ - (⌊μ⌋ : ℝ) := abs_of_nonneg (sub_nonneg.mpr hfl)
    have hrhs2 : |μ - ((⌊μ⌋ + 1 : ℤ) : ℝ)| = (⌊μ⌋ : ℝ) + 1 - μ := by
      rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith)]
      ring
    rw [hrhs1] at h1
    rw [hrhs2] at h2
    dsimp [t]; linarith
  have ht_sq : (μ - (t : ℝ)) ^ 2 ≤ 1 / 4 := by
    have h1 : |μ - (t : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht_half 2
    rw [sq_abs] at h1; linarith
  let c : Fin m → ℤ := fun j => if j = i then -t else if j = i1 then 1 else 0
  have hij_ne : i1 ≠ i := Fin.ext_iff.not.mpr (by dsimp [i1]; omega)
  have hc_min := hmin i i.isLt c
    (fun j hj => by
      have h1 : j ≠ i := ne_of_lt hj
      have h2 : j ≠ i1 := Fin.ext_iff.not.mpr (by have : j.val < i.val := hj; dsimp [i1]; omega)
      simp [c, h1, h2])
    ⟨i1, by change i.val ≤ i.val + 1; omega, by simp [c, hij_ne]⟩
  have hsum_c : ∑ j : Fin m, (c j : ℝ) • wVec j = (- (t : ℝ)) • wVec i + wVec i1 := by
    have hc_split : ∀ j : Fin m, (c j : ℝ) • wVec j =
        (if j = i then (-(t : ℝ)) • wVec i else 0) +
        (if j = i1 then wVec i1 else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [c, hij_ne.symm]
      · by_cases hj1 : j = i1
        · subst hj1; simp [c, hij_ne]
        · simp [c, hji, hj1]
    simp_rw [hc_split]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hsum_c, gsResidual_add, gsResidual_smul, ← hb_i, hpi_i1] at hc_min
  have hcomb : (-(t : ℝ)) • bStar i + (bStar i1 + μ • bStar i) =
      bStar i1 + (μ - (t : ℝ)) • bStar i := by module
  rw [hcomb] at hc_min
  have horth_pair : wInner q (bStar i1) ((μ - (t : ℝ)) • bStar i) = 0 := by
    rw [wInner_smul_right, wInner_comm, horth (show i < i1 by change i.val < i.val + 1; omega) hi1,
      mul_zero]
  have hpyth : wNormSq q (bStar i1 + (μ - (t : ℝ)) • bStar i) =
      wNormSq q (bStar i1) + (μ - (t : ℝ)) ^ 2 * wNormSq q (bStar i) := by
    unfold wNormSq
    rw [wInner_add_right, wInner_add_left, wInner_add_left, horth_pair,
      wInner_comm q ((μ - (t : ℝ)) • bStar i) (bStar i1), horth_pair,
      wInner_smul_left, wInner_smul_right]
    ring
  rw [hpyth] at hc_min
  have hbi_nonneg : 0 ≤ wNormSq q (bStar i) := wNormSq_nonneg hq (bStar i)
  have hmul_le : (μ - (t : ℝ)) ^ 2 * wNormSq q (bStar i) ≤ (1 / 4 : ℝ) * wNormSq q (bStar i) :=
    mul_le_mul_of_nonneg_right ht_sq hbi_nonneg
  linarith

/-- Existence of a Korkine–Zolotarev basis on `v^⊥` satisfying the determinant, Gram–Schmidt, and
`3/4` ratio requirements of `FlagGeometry.hypFlagCovolume_of_kz_bound`. -/
theorem exists_kz_projected_basis {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ k, 0 < v k) (hprim : IsPrimitive v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) :
    let vR : Fin n → ℝ := fun k => (v k : ℝ)
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q vR (fun r => (z k r : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i => wProjOff q vR (fun r => (z i r : ℝ))) ''
            {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
        3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar ⟨i.val + 1, h⟩)) := by
  intro vR
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  obtain ⟨zInit, hdetInit⟩ := exists_borderedBasis_of_primitive hprim
  -- Inductive KZ construction over `r = 0 .. m`:
  have hloop : ∀ r : ℕ, r ≤ m →
      ∃ (z : Fin m → (Fin (m + 1) → ℤ)) (bStar : Fin m → (Fin (m + 1) → ℝ)),
        |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 ∧
        (∀ i : Fin m, i.val < r → bStar i = gsResidual q bStar i.val (wProjOff q vR (fun k =>
          (z i k : ℝ)))) ∧
        (∀ i : Fin m, i.val < r → bStar i ≠ 0) ∧
        (∀ ⦃i k : Fin m⦄, i < k → k.val < r → wInner q (bStar i) (bStar k) = 0) ∧
        (∀ k : Fin m, k.val < r →
          wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
            Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) ''
              {i : Fin m | i < k})) ∧
        (∀ (i : Fin m), i.val < r →
          ∀ c : Fin m → ℤ, (∀ j : Fin m, j < i → c j = 0) → (∃ j : Fin m, i ≤ j ∧ c j ≠ 0) →
            wNormSq q (bStar i) ≤
              wNormSq q (gsResidual q bStar i.val
                (∑ j : Fin m, (c j : ℝ) • wProjOff q vR (fun s => (z j s : ℝ))))) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨zInit, fun _ => 0, hdetInit,
        fun _ h => by omega, fun _ h => by omega, fun _ _ _ h => by omega,
        fun _ h => by omega, fun _ h => by omega⟩
    | succ r ih =>
      intro hr1
      have hr : r < m := by omega
      obtain ⟨z, bStar, hdet, hb_def, hb_ne0, horth, hgs, hmin⟩ := ih (by omega)
      -- Tail dimension `d + 1 = m - r` (`d = m - 1 - r`):
      set d : ℕ := m - 1 - r
      have hd_eq : d + 1 = m - r := by omega
      let tailIdx : Fin (d + 1) → Fin m := fun s => ⟨r + s.val, by omega⟩
      let wVec : Fin m → (Fin (m + 1) → ℝ) := fun j => wProjOff q vR (fun k => (z j k : ℝ))
      have hbStar_span := residual_mem_span_prefix r wVec bStar hgs
      -- Linear map `Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))`:
      let Φ := weightEquiv q hq
      let tailComb : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun a => ∑ s : Fin (d + 1), a s • wVec (tailIdx s)
          map_add' := fun a₁ a₂ => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            ext k
            simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
      let Ψ : (Fin (d + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        Φ.toLinearMap.comp ((gsResidualLinear q bStar r).comp tailComb)
      have hΨ_norm_sq : ∀ a : Fin (d + 1) → ℝ,
          ‖Ψ a‖ ^ 2 = wNormSq q (gsResidual q bStar r (∑ s : Fin (d + 1), a s • wVec (tailIdx s)))
            := by
        intro a
        exact (wNormSq_eq_norm_sq q hq _).symm
      -- Injectivity of `Ψ` from `|(borderedBasis vR zR).det| = 1`:
      have hΨ_inj : Function.Injective Ψ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha
        rw [LinearMap.mem_ker] at ha
        have hres0 : gsResidual q bStar r (∑ s : Fin (d + 1), a s • wVec (tailIdx s)) = 0 :=
          Φ.map_eq_zero_iff.mp ha
        exact eq_zero_of_tail_residual_eq_zero hd_eq vR z q bStar hdet a hbStar_span hres0
      obtain ⟨aMin, haMin_ne0, haMin_global⟩ := exists_shortest_integer_vector Ψ hΨ_inj
      -- `aMin` is primitive (`IsPrimInt aMin`):
      have haMin_prim := isPrimInt_of_shortest Ψ hΨ_inj aMin haMin_ne0 haMin_global
      -- Unimodular completion `U` of `aMin` and updated `z'`, `bStar'`:
      obtain ⟨U, hU0, hUdet⟩ := exists_unimodular_completion d aMin haMin_prim
      let z' : Fin m → (Fin (m + 1) → ℤ) := fun i =>
        if hi : i.val < r then z i
        else ∑ t : Fin (d + 1), U ⟨i.val - r, by omega⟩ t • z (tailIdx t)
      have hz'_lt : ∀ i : Fin m, i.val < r → z' i = z i := by
        intro i hi; dsimp only [z']; simp only [hi, ↓reduceDIte]
      let wVec' : Fin m → (Fin (m + 1) → ℝ) := fun j => wProjOff q vR (fun k => (z' j k : ℝ))
      have hwVec'_lt : ∀ i : Fin m, i.val < r → wVec' i = wVec i := by
        intro i hi; dsimp only [wVec', wVec]; rw [hz'_lt i hi]
      have hwVec'_ge : ∀ s : Fin (d + 1),
          wVec' (tailIdx s) = ∑ t : Fin (d + 1), (U s t : ℝ) • wVec (tailIdx t) := by
        intro s
        dsimp only [wVec', wVec]
        rw [← wProjOffLinear_apply]
        have hz_eq : (fun k : Fin (m + 1) => (z' (tailIdx s) k : ℝ)) =
            ∑ t : Fin (d + 1), (U s t : ℝ) • (fun k : Fin (m + 1) => (z (tailIdx t) k : ℝ)) := by
          ext k
          have hnot : ¬ (tailIdx s).val < r := by dsimp [tailIdx]; omega
          have hsub : (tailIdx s).val - r = s.val := by dsimp [tailIdx]; omega
          dsimp only [z']
          simp only [hnot, ↓reduceDIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast
          refine Finset.sum_congr rfl fun t _ => ?_
          have hfin : (⟨(tailIdx s).val - r, by omega⟩ : Fin (d + 1)) = s := Fin.ext hsub
          rw [hfin]
        rw [hz_eq, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]; rfl
      let bNew : Fin (m + 1) → ℝ := gsResidual q bStar r (wVec' ⟨r, hr⟩)
      let bStar' : Fin m → (Fin (m + 1) → ℝ) := fun i =>
        if i.val = r then bNew else bStar i
      have hbStar'_lt : ∀ i : Fin m, i.val < r → bStar' i = bStar i := by
        intro i hi; dsimp only [bStar']
        exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
      have hbStar'_r : bStar' ⟨r, hr⟩ = bNew := by
        dsimp only [bStar']
        exact ite_eq_left_iff.mpr fun h => absurd rfl h
      have hgsRes_eq : ∀ l ≤ r, ∀ y, gsResidual q bStar' l y = gsResidual q bStar l y := by
        intro l hl y
        unfold gsResidual
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i.val < r := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hl
        rw [hbStar'_lt i hi_lt]
      -- Verify `bNew ≠ 0`:
      have hwVec'_r : wVec' ⟨r, hr⟩ = ∑ t : Fin (d + 1), (aMin t : ℝ) • wVec (tailIdx t) := by
        have hidx0 : tailIdx 0 = ⟨r, hr⟩ := by ext; simp [tailIdx]
        rw [← hidx0, hwVec'_ge 0]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [congrFun hU0 t]
      have hbNew_ne0 : bNew ≠ 0 := fun h0 => by
        have hΨ0 : Ψ (fun t => (aMin t : ℝ)) = 0 := by
          change Φ (gsResidual q bStar r (∑ t : Fin (d + 1), (aMin t : ℝ) • wVec (tailIdx t))) = 0
          rw [← hwVec'_r]
          change Φ bNew = 0
          rw [h0, map_zero]
        have ha0 := hΨ_inj (hΨ0.trans (map_zero Ψ).symm)
        apply haMin_ne0; ext t
        have ht : (aMin t : ℝ) = 0 := congrFun ha0 t
        exact_mod_cast ht
      -- Verify `|det (borderedBasis vR z'R)| = 1`:
      have hdet' : |(borderedBasis vR (fun i k => (z' i k : ℝ))).det| = 1 :=
        abs_det_borderedBasis_tail_change hd_eq hr vR z U hUdet hdet
      -- Verify all 6 loop invariants at `r + 1`:
      refine ⟨z', bStar', hdet', ?_, ?_, ?_, ?_, ?_⟩
      · -- (1) `bStar' i = gsResidual q bStar' i.val (wVec' i)` for `i.val < r + 1`:
        intro i hi
        by_cases hir : i.val < r
        · rw [hbStar'_lt i hir, hgsRes_eq i.val (le_of_lt hir), hz'_lt i hir]
          exact hb_def i hir
        · have hieq : i = ⟨r, hr⟩ := Fin.ext (by simp; omega)
          subst hieq
          rw [hbStar'_r, hgsRes_eq r le_rfl]
      · -- (2) `bStar' i ≠ 0` for `i.val < r + 1`:
        intro i hi
        by_cases hir : i.val < r
        · rw [hbStar'_lt i hir]; exact hb_ne0 i hir
        · have hieq : i = ⟨r, hr⟩ := Fin.ext (by simp; omega)
          subst hieq; rw [hbStar'_r]; exact hbNew_ne0
      · -- (3) Pairwise orthogonality for `i < k`, `k.val < r + 1`:
        intro i k hik hk
        have hi_lt : i.val < r := by have : i.val < k.val := hik; omega
        rw [hbStar'_lt i hi_lt]
        by_cases hkr : k.val < r
        · rw [hbStar'_lt k hkr]; exact horth hik hkr
        · have hkeq : k = ⟨r, hr⟩ := Fin.ext (by simp; omega)
          subst hkeq
          rw [hbStar'_r]
          exact gsResidual_orth hq horth hb_ne0 (wVec' ⟨r, hr⟩) hi_lt
      · -- (4) Gram–Schmidt triangularity for `k.val < r + 1`:
        intro k hk
        by_cases hkr : k.val < r
        · rw [hz'_lt k hkr, hbStar'_lt k hkr]
          have himg : (fun i : Fin m => wProjOff q vR (fun s => (z' i s : ℝ))) '' {i : Fin m | i <
            k} =
              wVec '' {i : Fin m | i < k} := by
            ext y; constructor
            · rintro ⟨i, hi, rfl⟩
              have hil : i.val < r := lt_trans (show i.val < k.val from hi) hkr
              exact ⟨i, hi, (hwVec'_lt i hil).symm⟩
            · rintro ⟨i, hi, rfl⟩
              have hil : i.val < r := lt_trans (show i.val < k.val from hi) hkr
              exact ⟨i, hi, hwVec'_lt i hil⟩
          rw [himg]
          exact hgs k hkr
        · have hkeq : k = ⟨r, hr⟩ := Fin.ext (by simp; omega)
          subst hkeq
          rw [hbStar'_r]
          dsimp only [bNew, gsResidual]
          rw [sub_sub_cancel]
          have himg : (fun i : Fin m => wProjOff q vR (fun s => (z' i s : ℝ))) ''
              {i : Fin m | i < (⟨r, hr⟩ : Fin m)} =
              wVec '' {i : Fin m | i.val < r} := by
            ext y; constructor
            · rintro ⟨i, hi, rfl⟩
              have hil : i.val < r := hi
              exact ⟨i, hil, (hwVec'_lt i hil).symm⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨i, hi, hwVec'_lt i hi⟩
          rw [himg]
          exact Submodule.sum_mem _ fun i hi =>
            Submodule.smul_mem _ _ (hbStar_span i (Finset.mem_filter.mp hi).2)
      · exact residual_minimal_after_tail_change hd_eq hr q bStar bStar' wVec wVec' U hUdet aMin Ψ
          haMin_global hbStar'_lt hbStar'_r hgsRes_eq hwVec'_lt hmin
          hwVec'_ge hΨ_norm_sq hwVec'_r
  -- Instantiate `hloop m le_rfl` and prove Hermite's `3/4` ratio:
  obtain ⟨z, bStar, hdet, hb_def, hb_ne0, horth, hgs, hmin⟩ := hloop m le_rfl
  refine ⟨z, bStar, hdet, fun i k hik => horth hik k.isLt, fun k => hgs k k.isLt, ?_⟩
  exact hermite_ratio_of_residual_minimal q hq bStar
    (fun j => wProjOff q vR (fun k => (z j k : ℝ))) hb_def horth hmin

end KZProjectedBasis

/-! ## §3  Rational Level-Set Collision & Prefix Gram–Schmidt Lower Bounds -/

section RationalCollisionPrefix

/-- If `w' : Fin n → ℚ` is constant on level sets of `w : Fin n → ℚ` and merges at least one pair
`w a ≠ w b` (`w' a = w' b`), then `w'` takes strictly fewer distinct values than `w`. -/
private theorem card_image_lt_of_merge {n : ℕ} (w w' : Fin n → ℚ)
    (hconst : ∀ i j : Fin n, w i = w j → w' i = w' j)
    {a b : Fin n} (hab : w a ≠ w b) (hmerge : w' a = w' b) :
    (Finset.univ.image w').card < (Finset.univ.image w).card := by
  classical
  set S : Finset ℚ := Finset.univ.image w
  let rep : ℚ → Fin n := fun c =>
    if h : ∃ k : Fin n, w k = c then Classical.choose h else a
  have hrep : ∀ k : Fin n, w (rep (w k)) = w k := by
    intro k
    have hex : ∃ m : Fin n, w m = w k := ⟨k, rfl⟩
    dsimp only [rep]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  set P : Finset (Fin n) := S.image rep
  have hrep_inj : (S : Set ℚ).InjOn rep := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [← hrep k₁, ← hrep k₂, heq]
  have hP_card : P.card = S.card := Finset.card_image_of_injOn hrep_inj
  set ra := rep (w a)
  set rb := rep (w b)
  have hra_P : ra ∈ P := Finset.mem_image_of_mem rep (Finset.mem_image_of_mem w (Finset.mem_univ a))
  have hrb_P : rb ∈ P := Finset.mem_image_of_mem rep (Finset.mem_image_of_mem w (Finset.mem_univ b))
  have hrab_ne : ra ≠ rb := by
    intro h
    dsimp only [ra, rb] at h
    apply hab
    rw [← hrep a, ← hrep b, h]
  have hra_mem_erase : ra ∈ P.erase rb := Finset.mem_erase.mpr ⟨hrab_ne, hra_P⟩
  have himg_sub : (Finset.univ : Finset (Fin n)).image w' ⊆ (P.erase rb).image w' := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    have hwk_eq : w' k = w' (rep (w k)) := hconst k (rep (w k)) (hrep k).symm
    rw [hwk_eq]
    by_cases hkb : rep (w k) = rb
    · rw [hkb, ← hconst b rb (hrep b).symm, ← hmerge, hconst a ra (hrep a).symm]
      exact Finset.mem_image_of_mem w' hra_mem_erase
    · exact Finset.mem_image_of_mem w'
        (Finset.mem_erase.mpr ⟨hkb,
          Finset.mem_image_of_mem rep (Finset.mem_image_of_mem w (Finset.mem_univ k))⟩)
  calc (Finset.univ.image w').card
      ≤ ((P.erase rb).image w').card := Finset.card_le_card himg_sub
    _ ≤ (P.erase rb).card := Finset.card_image_le
    _ = P.card - 1 := Finset.card_erase_of_mem hrb_P
    _ < S.card := by
        have hpos : 0 < P.card := ⟨ra, hra_P⟩ |> Finset.card_pos.mpr
        omega

/-- One-step rational level-set collision: in any `ℚ`-subspace `V` of `Fin n → ℚ` with
`s + 2 ≤ finrank ℚ V` (`1 ≤ n`), a positive vector `w ∈ V` with `|image w| = n - s ≥ 2` can be
perturbed inside `V` to a positive vector `w' ∈ V` with `|image w'| ≤ n - (s + 1)`. -/
private theorem step_pos_rat_collision {n s : ℕ} (hn : 1 ≤ n)
    (V : Submodule ℚ (Fin n → ℚ)) (hdim : s + 2 ≤ Module.finrank ℚ V)
    {w : Fin n → ℚ} (hwV : w ∈ V) (hw_pos : ∀ k, 0 < w k)
    (hcard_eq : (Finset.univ.image w).card = n - s) (hns2 : 2 ≤ n - s) :
    ∃ w' ∈ V, (∀ k : Fin n, 0 < w' k) ∧ (Finset.univ.image w').card ≤ n - (s + 1) := by
  classical
  set S : Finset ℚ := Finset.univ.image w
  have hi0 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i0 : Fin n := ⟨0, hn⟩
  let rep : ℚ → Fin n := fun c =>
    if h : ∃ k : Fin n, w k = c then Classical.choose h else i0
  have hrep : ∀ k : Fin n, w (rep (w k)) = w k := by
    intro k
    have hex : ∃ m : Fin n, w m = w k := ⟨k, rfl⟩
    dsimp only [rep]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  set P : Finset (Fin n) := S.image rep
  have hrep_P : ∀ k : Fin n, rep (w k) ∈ P :=
    fun k => Finset.mem_image_of_mem rep (Finset.mem_image_of_mem w (Finset.mem_univ k))
  have hrep_id_of_P : ∀ p ∈ P, rep (w p) = p := by
    intro p hp
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hcS
    have h1 := hrep k
    have hex : ∃ m : Fin n, w m = w (rep (w k)) := ⟨k, h1.symm⟩
    have hex2 : ∃ m : Fin n, w m = w k := ⟨k, rfl⟩
    dsimp only [rep] at h1 ⊢
    rw [h1]
  have hrep_inj : (S : Set ℚ).InjOn rep := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [← hrep k₁, ← hrep k₂, heq]
  have hP_card : P.card = n - s := (Finset.card_image_of_injOn hrep_inj).trans hcard_eq
  have hPc_card : Pᶜ.card = s := by
    rw [Finset.card_compl, Fintype.card_fin, hP_card]
    omega
  -- Linear map `Ψ0 : V →ₗ[ℚ] (Option ↥(Pᶜ) → ℚ)` cutting out vectors constant on level sets of `w`
  -- AND vanishing at `i0` (so automatically not a nonzero multiple of `w` since `w i0 > 0`!):
  let Ψ0 : V →ₗ[ℚ] (Option ↥(Pᶜ) → ℚ) :=
    { toFun := fun u o =>
        match o with
        | none => u.val i0
        | some k => u.val k.val - u.val (rep (w k.val))
      map_add' := fun u₁ u₂ => by
        ext o; cases o
        · simp
        · simp; ring
      map_smul' := fun c u => by
        ext o; cases o
        · simp
        · simp; ring }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Ψ0) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ0
    have hrange_le : Module.finrank ℚ (LinearMap.range Ψ0) ≤ s + 1 := by
      calc Module.finrank ℚ (LinearMap.range Ψ0)
          ≤ Module.finrank ℚ (Option ↥(Pᶜ) → ℚ) := Submodule.finrank_le _
        _ = s + 1 := by rw [Module.finrank_pi, Fintype.card_option, Fintype.card_coe, hPc_card]
    omega
  have hker_ne_bot : LinearMap.ker Ψ0 ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨uSub, hu_ker, hu_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  set u0 : Fin n → ℚ := uSub.val
  have hu0V : u0 ∈ V := uSub.property
  have hu0_ne0 : u0 ≠ 0 := fun h0 => hu_ne0 (Subtype.ext h0)
  have hu0_i0 : u0 i0 = 0 := congrFun (LinearMap.mem_ker.mp hu_ker) none
  have hu0_not_smul : ∀ μ : ℚ, u0 ≠ μ • w := by
    intro μ hμ
    have hi : u0 i0 = μ * w i0 := congrFun hμ i0
    rw [hu0_i0] at hi
    have hμ0 : μ = 0 := by
      rcases mul_eq_zero.mp hi.symm with h | h
      · exact h
      · exact absurd h (hw_pos i0).ne'
    subst hμ0
    rw [zero_smul] at hμ
    exact hu0_ne0 hμ
  have hu0_const : ∀ i j : Fin n, w i = w j → u0 i = u0 j := by
    have h_to_rep : ∀ k : Fin n, u0 k = u0 (rep (w k)) := by
      intro k
      by_cases hkP : k ∈ P
      · rw [hrep_id_of_P k hkP]
      · have hkPc : k ∈ Pᶜ := Finset.mem_compl.mpr hkP
        have h0 := congrFun (LinearMap.mem_ker.mp hu_ker) (some ⟨k, hkPc⟩)
        exact sub_eq_zero.mp h0
    intro i j hij
    rw [h_to_rep i, h_to_rep j, hij]
  -- Find `kMin` minimizing `w k`, and orient `u1 ∈ {u0, -u0}` so `max (u1 / w) > u1 kMin / w kMin`:
  obtain ⟨kMin, _, hkMin⟩ :=
    (Finset.univ : Finset (Fin n)).exists_min_image w ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨kHi, _, hkHi⟩ :=
    (Finset.univ : Finset (Fin n)).exists_max_image (fun k => u0 k / w k) ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨kLo, _, hkLo⟩ :=
    (Finset.univ : Finset (Fin n)).exists_min_image (fun k => u0 k / w k) ⟨i0, Finset.mem_univ i0⟩
  have hlo_lt_hi : u0 kLo / w kLo < u0 kHi / w kHi := by
    apply lt_of_le_of_ne (hkLo kHi (Finset.mem_univ kHi))
    intro heq
    apply hu0_not_smul (u0 kLo / w kLo)
    ext k
    have h1 := hkLo k (Finset.mem_univ k)
    have h2 := hkHi k (Finset.mem_univ k)
    have hrat : u0 k / w k = u0 kLo / w kLo := le_antisymm (h2.trans heq.symm.le) h1
    have hwk : w k ≠ 0 := (hw_pos k).ne'
    simpa [Pi.smul_apply, smul_eq_mul] using ((div_eq_iff hwk).mp hrat)
  have hex_oriented :
      ∃ u1 ∈ V, (∀ i j, w i = w j → u1 i = u1 j) ∧
        ∃ kTop : Fin n, (∀ k : Fin n, u1 k / w k ≤ u1 kTop / w kTop) ∧
          u1 kMin / w kMin < u1 kTop / w kTop := by
    by_cases hlt : u0 kMin / w kMin < u0 kHi / w kHi
    · exact ⟨u0, hu0V, hu0_const, kHi, fun k => hkHi k (Finset.mem_univ k), hlt⟩
    · have hge : u0 kHi / w kHi ≤ u0 kMin / w kMin := not_lt.mp hlt
      have hgt : u0 kLo / w kLo < u0 kMin / w kMin := lt_of_lt_of_le hlo_lt_hi hge
      refine ⟨-u0, V.neg_mem hu0V, fun i j hij => by simp [hu0_const i j hij], kLo, ?_, ?_⟩
      · intro k
        have h1 := hkLo k (Finset.mem_univ k)
        simp only [Pi.neg_apply, neg_div]
        linarith
      · simp only [Pi.neg_apply, neg_div]
        linarith
  obtain ⟨u1, hu1V, hu1_const, kTop, hkTop_max, hkMin_lt_Top⟩ := hex_oriented
  -- Shift `u2 := u1 + (1 - rLo) • w` so `1 ≤ u2 k / w k ≤ R := u2 kTop / w kTop` for all `k`:
  obtain ⟨kMinR, _, hkMinR⟩ :=
    (Finset.univ : Finset (Fin n)).exists_min_image (fun k => u1 k / w k) ⟨i0, Finset.mem_univ i0⟩
  set cShift : ℚ := 1 - u1 kMinR / w kMinR
  let u2 : Fin n → ℚ := u1 + cShift • w
  have hu2V : u2 ∈ V := V.add_mem hu1V (V.smul_mem cShift hwV)
  have hu2_const : ∀ i j : Fin n, w i = w j → u2 i = u2 j := by
    intro i j hij
    dsimp only [u2]; simp [hu1_const i j hij, hij]
  have hu2_div : ∀ k : Fin n, u2 k / w k = u1 k / w k + cShift := by
    intro k
    have hwk : w k ≠ 0 := (hw_pos k).ne'
    dsimp only [u2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hwk]
  set R : ℚ := u2 kTop / w kTop
  have hu2_bounds : ∀ k : Fin n, 1 ≤ u2 k / w k ∧ u2 k / w k ≤ R := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [hu2_div k]
      have h1 := hkMinR k (Finset.mem_univ k)
      dsimp only [cShift]; linarith
    · dsimp only [R]; rw [hu2_div k, hu2_div kTop]
      linarith [hkTop_max k]
  have hR_gt_min : u2 kMin / w kMin < R := by
    dsimp only [R]; rw [hu2_div kMin, hu2_div kTop]; linarith
  have hw_min_lt_top : w kMin < w kTop := by
    apply lt_of_le_of_ne (hkMin kTop (Finset.mem_univ kTop))
    intro heq
    have hu_eq := hu2_const kMin kTop heq
    have : u2 kMin / w kMin = R := by dsimp [R]; rw [hu_eq, heq]
    linarith
  have hu2_diff_gt : R * (w kTop - w kMin) < u2 kTop - u2 kMin := by
    have h1 : u2 kTop = R * w kTop := (div_eq_iff (hw_pos kTop).ne').mp rfl
    have h2 : u2 kMin < R * w kMin := (div_lt_iff₀ (hw_pos kMin)).mp hR_gt_min
    linarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (hu2_bounds kTop).1
  have hden_pos : 0 < u2 kTop - u2 kMin :=
    lt_trans (mul_pos hR_pos (sub_pos.mpr hw_min_lt_top)) hu2_diff_gt
  set lam : ℚ := (w kTop - w kMin) / (u2 kTop - u2 kMin)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hw_min_lt_top) hden_pos
  have hlam_R : lam * R < 1 := by
    dsimp only [lam]
    rw [div_mul_eq_mul_div, div_lt_one hden_pos, mul_comm]
    exact hu2_diff_gt
  let w' : Fin n → ℚ := w - lam • u2
  have hw'V : w' ∈ V := V.sub_mem hwV (V.smul_mem lam hu2V)
  have hw'_pos : ∀ k : Fin n, 0 < w' k := by
    intro k
    have h1 : u2 k ≤ R * w k := (div_le_iff₀ (hw_pos k)).mp (hu2_bounds k).2
    have h2 : lam * u2 k ≤ (lam * R) * w k := by
      calc lam * u2 k ≤ lam * (R * w k) := mul_le_mul_of_nonneg_left h1 hlam_pos.le
        _ = (lam * R) * w k := by ring
    have h3 : (lam * R) * w k < 1 * w k := mul_lt_mul_of_pos_right hlam_R (hw_pos k)
    dsimp only [w']; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hw'_const : ∀ i j : Fin n, w i = w j → w' i = w' j := by
    intro i j hij; dsimp only [w']; simp [hij, hu2_const i j hij]
  have hw'_merge : w' kMin = w' kTop := by
    dsimp only [w', lam]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hden_pos.ne']
    ring
  have hlt_card := card_image_lt_of_merge w w' hw'_const hw_min_lt_top.ne hw'_merge
  rw [hcard_eq] at hlt_card
  exact ⟨w', hw'V, hw'_pos, by omega⟩

/-- Iterative rational collision: for `1 ≤ r ≤ n - 2`, any `(r + 1)`-dimensional `ℚ`-subspace `V`
containing `vQ : Fin n → ℚ` (`∀ k, 0 < vQ k`) contains `w : Fin n → ℚ` (`∀ k, 0 < w k`) with
`(Finset.univ.image w).card ≤ n - r`. -/
private theorem exists_pos_rat_card_le {n r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n - 2)
    (V : Submodule ℚ (Fin n → ℚ)) (hdim : r + 1 ≤ Module.finrank ℚ V)
    {vQ : Fin n → ℚ} (hvV : vQ ∈ V) (hv_pos : ∀ k, 0 < vQ k) :
    ∀ s : ℕ, s ≤ r →
      ∃ w ∈ V, (∀ k : Fin n, 0 < w k) ∧ (Finset.univ.image w).card ≤ n - s
  | 0, _ =>
    ⟨vQ, hvV, hv_pos, by
      calc (Finset.univ.image vQ).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n - 0 := by simp⟩
  | s + 1, hs1 => by
    obtain ⟨w, hwV, hw_pos, hw_card⟩ := exists_pos_rat_card_le hn hr V hdim hvV hv_pos s (by omega)
    by_cases hlt : (Finset.univ.image w).card < n - s
    · exact ⟨w, hwV, hw_pos, by omega⟩
    · have heq : (Finset.univ.image w).card = n - s := by omega
      exact step_pos_rat_collision (by omega) V (by omega) hwV hw_pos heq (by omega)

/-- A positive rational vector can be scaled to a positive natural vector without adding values. -/
private theorem clear_positive_denominators {n : ℕ} (wQ : Fin n → ℚ)
    (hwQ_pos : ∀ i, 0 < wQ i) :
    ∃ (D : ℕ) (wNat : Fin n → ℕ), 0 < D ∧
      (∀ i, 0 < wNat i ∧ ((wNat i : ℕ) : ℚ) = (D : ℚ) * wQ i) ∧
      (Finset.univ.image wNat).card ≤ (Finset.univ.image wQ).card := by
  set D : ℕ := ∏ m : Fin n, (wQ m).den
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => (wQ m).pos
  let wZ : Fin n → ℤ := fun m => (wQ m).num * (((D / (wQ m).den : ℕ) : ℤ))
  have hwZ_cast : ∀ m : Fin n, ((wZ m : ℤ) : ℚ) = (D : ℚ) * wQ m := by
    intro m
    have hdvd : (wQ m).den ∣ D := Finset.dvd_prod_of_mem (fun l => (wQ l).den) (Finset.mem_univ m)
    have hmul : ((wQ m).den : ℚ) * (((D / (wQ m).den : ℕ) : ℚ)) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    dsimp only [wZ]
    push_cast
    calc ((wQ m).num : ℚ) * (((D / (wQ m).den : ℕ) : ℚ))
        = (((wQ m).num : ℚ) / ((wQ m).den : ℚ)) * (((wQ m).den : ℚ) * (((D / (wQ m).den : ℕ) :
          ℚ))) := by
            have hne : ((wQ m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (wQ m).den_nz
            field_simp [hne]
      _ = wQ m * (D : ℚ) := by rw [Rat.num_div_den, hmul]
      _ = (D : ℚ) * wQ m := mul_comm _ _
  let wNat : Fin n → ℕ := fun m => (wZ m).toNat
  have hwNat_pos : ∀ m : Fin n, 0 < wNat m ∧ ((wNat m : ℕ) : ℚ) = (D : ℚ) * wQ m := by
    intro m
    have hposQ : (0 : ℚ) < (D : ℚ) * wQ m := mul_pos (Nat.cast_pos.mpr hD_pos) (hwQ_pos m)
    rw [← hwZ_cast m] at hposQ
    have hposZ : (0 : ℤ) < wZ m := by exact_mod_cast hposQ
    refine ⟨by dsimp [wNat]; omega, ?_⟩
    have h1 : ((wNat m : ℕ) : ℤ) = wZ m := Int.toNat_of_nonneg hposZ.le
    calc ((wNat m : ℕ) : ℚ) = ((wZ m : ℤ) : ℚ) := by exact_mod_cast h1
      _ = (D : ℚ) * wQ m := hwZ_cast m
  -- `(Finset.univ.image wNat).card ≤ n - r < n`:
  have hwNat_card : (Finset.univ.image wNat).card ≤ (Finset.univ.image wQ).card := by
    have hsub : Finset.univ.image wNat ⊆
        (Finset.univ.image wQ).image (fun y : ℚ => ((D : ℚ) * y).num.toNat) := by
      intro a ha
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨wQ m, Finset.mem_image_of_mem wQ (Finset.mem_univ m), ?_⟩
      rw [← (hwNat_pos m).2]
      simp
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact ⟨D, wNat, hD_pos, hwNat_pos, hwNat_card⟩

/-- **Allikvere Proposition 3.4 (`flagBRat_lt_prefix_sum`):**
Under `HypH n`, for any `v : Fin n → ℕ` (`IsCounterexample v`) and any integer rows
`z : Fin (n - 1) → (Fin n → ℤ)` with `|(borderedBasis vR zR).det| = 1` and `wInner q`-orthogonal
Gram–Schmidt basis `bStar`, every intermediate prefix `k.val + 1 < n - 1` satisfies
`((flagBRat n (k.val + 1) : ℚ) : ℝ) < ∑ i ≤ k, wNormSq q (bStar i)`. -/
theorem flagBRat_lt_prefix_sum {n : ℕ} (hn : 3 ≤ n) (H : HypH n)
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (k : Fin (n - 1)) (hk : k.val + 1 < n - 1) :
    ((flagBRat n (k.val + 1) : ℚ) : ℝ) <
      ∑ i ∈ Finset.Iic k,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) := by
  classical
  set r : ℕ := k.val + 1
  have hr_le : r ≤ n - 2 := by omega
  set vR : Fin n → ℝ := fun m => (v m : ℝ)
  set q : Fin n → ℝ := fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hq : ∀ m, 0 < q m := fun m =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 m)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax m)))
  let _ : NeZero n := ⟨by omega⟩
  -- Build the `r + 1` integer rows `rowQ : Fin (r + 1) → (Fin n → ℚ)`:
  let rowZ : Fin (r + 1) → (Fin n → ℤ) :=
    Fin.cases (fun m => (v m : ℤ)) (fun i => z ⟨i.val, by omega⟩)
  let rowQ : Fin (r + 1) → (Fin n → ℚ) := fun j m => (rowZ j m : ℚ)
  -- `rowQ` is `ℚ`-linearly independent because its real casts are rows `0 .. r` of `borderedBasis`:
  let R₀ : Matrix (Fin n) (Fin n) ℝ := borderedBasis vR (fun i m => (z i m : ℝ))
  have hR₀_det_ne : R₀.det ≠ 0 := fun h0 => by rw [h0] at hdet; norm_num at hdet
  have hR₀_linInd : LinearIndependent ℝ (fun l : Fin n => R₀ l) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hR₀_det_ne
  have hrowQ_linInd : LinearIndependent ℚ rowQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hR : ∑ j : Fin (r + 1), (c j : ℝ) • R₀ ⟨j.val, by omega⟩ = 0 := by
      ext m
      have hm := congrFun hc m
      have hmR : ((∑ j : Fin (r + 1), c j * rowQ j m : ℚ) : ℝ) = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
        exact_mod_cast hm
      push_cast at hmR
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hmR]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp [R₀, borderedBasis, rowQ, rowZ, vR]
      · simp [R₀, borderedBasis, rowQ, rowZ]
    have hinj : Function.Injective (fun j : Fin (r + 1) => (⟨j.val, by omega⟩ : Fin n)) := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    have hsub := Fintype.linearIndependent_iff.mp (hR₀_linInd.comp _ hinj) (fun j => (c j : ℝ)) hR
    intro j
    exact_mod_cast hsub j
  let VQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range rowQ)
  have hdim_VQ : Module.finrank ℚ VQ = r + 1 := by
    dsimp only [VQ]
    rw [finrank_span_eq_card hrowQ_linInd, Fintype.card_fin]
  have hvQ_mem : rowQ 0 ∈ VQ := Submodule.subset_span ⟨0, rfl⟩
  have hvQ_pos : ∀ m : Fin n, 0 < rowQ 0 m := by
    intro m; simp only [rowQ, rowZ, Fin.cases_zero]; exact_mod_cast hv.1 m
  obtain ⟨wQ, hwQV, hwQ_pos, hwQ_card⟩ :=
    exists_pos_rat_card_le hn hr_le VQ (by omega) hvQ_mem hvQ_pos r le_rfl
  obtain ⟨D, wNat, _, hwNat_pos, hwNat_size⟩ := clear_positive_denominators wQ hwQ_pos
  have hwNat_card := hwNat_size.trans hwQ_card
  -- Apply `H : HypH n` to `S_speeds := Finset.univ.image wNat`:
  set S_speeds : Finset ℕ := Finset.univ.image wNat
  have hS_lt : S_speeds.card < n := by omega
  obtain ⟨t₀, ht₀⟩ := H S_speeds.card hS_lt S_speeds rfl
    (fun a ha => by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha; exact (hwNat_pos m).1)
  -- `wR := fun m => (wNat m : ℝ)` lies in `VR := span ℝ (insert vR (range zPrefixR))`:
  let zPref : Fin r → (Fin n → ℤ) := fun i => z ⟨i.val, by omega⟩
  let VR : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (insert vR (Set.range fun i : Fin r => fun m => (zPref i m : ℝ)))
  have hwR_mem : (fun m => (wNat m : ℝ)) ∈ VR := by
    have hwQ_repr : (D : ℚ) • wQ ∈ VQ := VQ.smul_mem (D : ℚ) hwQV
    -- Expand `(D : ℚ) • wQ ∈ Submodule.span ℚ (Set.range rowQ)` and cast to `ℝ`:
    have hspan_le : ∀ u ∈ VQ, (fun m => ((u m : ℚ) : ℝ)) ∈ VR := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · have heq : (fun m : Fin n => ((rowQ 0 m : ℚ) : ℝ)) = vR := by
            ext m; simp [rowQ, rowZ, vR]
          rw [heq]; exact Submodule.subset_span (Set.mem_insert _ _)
        · have heq : (fun m : Fin n => ((rowQ i.succ m : ℚ) : ℝ)) =
              fun m => (zPref i m : ℝ) := by
            ext m; simp [rowQ, rowZ, zPref]
          rw [heq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      | zero =>
        convert VR.zero_mem using 1
        ext m; simp
      | add x y _ _ ihx ihy =>
        convert VR.add_mem ihx ihy using 1; ext m; simp
      | smul c x _ ihx =>
        convert VR.smul_mem (c : ℝ) ihx using 1; ext m; simp
    have h1 := hspan_le ((D : ℚ) • wQ) hwQ_repr
    convert h1 using 1
    ext m
    have hm := (hwNat_pos m).2
    have hmR : (((wNat m : ℕ) : ℚ) : ℝ) = (((D : ℚ) * wQ m : ℚ) : ℝ) := by rw [hm]
    simpa using hmR
  let θ : Fin n → ℝ := t₀ • (fun m => (wNat m : ℝ))
  have hθ_mem : θ ∈ VR := VR.smul_mem t₀ hwR_mem
  have hθ_dist : ∀ m : Fin n, 1 / ((n - r : ℕ) + 1 : ℝ) ≤ dist1 (θ m) := by
    intro m
    have hm_S : wNat m ∈ S_speeds := Finset.mem_image_of_mem wNat (Finset.mem_univ m)
    have h1 := ht₀ (wNat m) hm_S
    have hle_den : ((S_speeds.card : ℝ) + 1) ≤ ((n - r : ℕ) + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hwNat_card 1
    have hpos_S : (0 : ℝ) < (S_speeds.card : ℝ) + 1 := by positivity
    exact le_trans (one_div_le_one_div_of_le hpos_S hle_den) h1
  -- Apply `nearest_plane_weighted` on `Fin r` prefix `(zPref, bStarPref)`:
  let bStarPref : Fin r → (Fin n → ℝ) := fun i => bStar ⟨i.val, by omega⟩
  have horthPref : ∀ ⦃i j : Fin r⦄, i < j → wInner q (bStarPref i) (bStarPref j) = 0 :=
    fun i j hij => horth (show (⟨i.val, by omega⟩ : Fin (n - 1)) < ⟨j.val, by omega⟩ from hij)
  have hgsPref : ∀ j : Fin r,
      wProjOff q vR (fun m => (zPref j m : ℝ)) - bStarPref j ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun m => (zPref i m : ℝ))) '' {i : Fin r | i <
          j}) := by
    intro j
    have hj_full := hgs ⟨j.val, by omega⟩
    have himg : ((fun i : Fin (n - 1) => wProjOff q vR (fun m => (z i m : ℝ))) ''
        {i : Fin (n - 1) | i < (⟨j.val, by omega⟩ : Fin (n - 1))}) =
      ((fun i : Fin r => wProjOff q vR (fun m => (zPref i m : ℝ))) '' {i : Fin r | i < j}) := by
      ext y; constructor
      · rintro ⟨i, hi, rfl⟩
        have hil : i.val < j.val := hi
        exact ⟨⟨i.val, by omega⟩, hil, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, by omega⟩, hi, rfl⟩
    rwa [← himg]
  have hzPref_VR : ∀ i : Fin r, (fun m => (zPref i m : ℝ)) ∈ VR :=
    fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨zSum, _, hnorm⟩ :=
    nearest_plane_weighted q hq vR zPref VR hzPref_VR le_rfl bStarPref horthPref hgsPref hθ_mem
  -- Relate `∑ i : Fin r, wNormSq q (bStarPref i)` to `∑ i ∈ Finset.Iic k, wNormSq q (bStar i)`:
  have hsum_eq :
      ∑ i : Fin r, wNormSq q (bStarPref i) = ∑ i ∈ Finset.Iic k, wNormSq q (bStar i) := by
    refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Iic]; change i.val ≤ k.val; have := i.isLt; dsimp [r] at this; omega
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    · intro j hj
      have hle : j ≤ k := Finset.mem_Iic.mp hj
      have hle_val : j.val ≤ k.val := hle
      exact ⟨⟨j.val, by dsimp [r]; omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intros; rfl
  rw [hsum_eq] at hnorm
  -- Contradict `IsCounterexample v` via `ellipsoid_subset_avoidance` if `sum ≤ flagBRat n r`:
  by_contra hnot_lt
  push Not at hnot_lt
  set R : ℝ := 1 / ((n - r : ℕ) + 1 : ℝ) - 1 / ((n : ℝ) + 1)
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    have h1 : (0 : ℝ) < ((n - r : ℕ) + 1 : ℝ) := by positivity
    have h2 : ((n - r : ℕ) + 1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : n - r ≤ n := Nat.sub_le n r
      exact_mod_cast Nat.add_le_add_right this 1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have hflagB_eq : ((flagBRat n r : ℚ) : ℝ) = 4 * R ^ 2 := by
    unfold flagBRat
    dsimp only [R]
    have hr_le_n : r ≤ n := by omega
    have hsub1 : n + 1 - r = (n - r) + 1 := by omega
    rw [hsub1]
    push_cast [Nat.cast_sub hr_le_n]
    have hd1 : ((n : ℝ) - (r : ℝ) + 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) - (r : ℝ) := by
        have : 2 ≤ n - r := by omega
        exact_mod_cast this
      linarith
    have hd2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have hy_le : wNormSq q (wProjOff q vR (θ - fun m => (zSum m : ℝ))) ≤ R ^ 2 := by
    have h1 : (1 / 4 : ℝ) * ∑ i ∈ Finset.Iic k, wNormSq q (bStar i) ≤
        (1 / 4 : ℝ) * ((flagBRat n r : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hnot_lt (by norm_num)
    rw [hflagB_eq] at h1
    linarith [hnorm, h1]
  obtain ⟨tShift, htShift⟩ :=
    ellipsoid_subset_avoidance (by omega) v hv.1 k₀ hmax
      (wProjOff q vR (θ - fun m => (zSum m : ℝ))) hR_nonneg hy_le
  set τ₀ : ℝ := wInner q (θ - fun m => (zSum m : ℝ)) vR / wNormSq q vR
  apply hv.2
  refine ⟨τ₀ - tShift, fun m => ?_⟩
  set y : Fin n → ℝ := wProjOff q vR (θ - fun m => (zSum m : ℝ))
  have hy_def : y m = θ m - (zSum m : ℝ) - τ₀ * (v m : ℝ) := rfl
  have hid : (τ₀ - tShift) * (v m : ℝ) = (θ m - (y m + tShift * (v m : ℝ))) - (zSum m : ℝ) := by
    rw [hy_def]; ring
  rw [hid, dist1_sub_int]
  have htri := dist1_sub_le (θ m) (θ m - (y m + tShift * (v m : ℝ)))
  rw [sub_sub_cancel] at htri
  have hbd := htShift m
  have hdist := hθ_dist m
  have hgoal : 1 / ((n : ℝ) + 1) = 1 / ((n - r : ℕ) + 1 : ℝ) - R := by dsimp [R]; ring
  linarith

end RationalCollisionPrefix

/-! ## §4  Unconditional `HypFlagCovolume n` Theorems (`4 ≤ n ≤ 16`) -/

/-- **Unconditional `HypFlagCovolume n` whenever `checkKZRatios n = true` (`n ≥ 3`).** -/
theorem hypFlagCovolume_of_checkKZRatios {n : ℕ} (hn : 3 ≤ n) (hcz : checkKZRatios n = true) :
    HypFlagCovolume n := by
  refine hypFlagCovolume_of_kz_bound hn hcz ?_
  intro H v hv hprim k₀ hmax
  dsimp only
  set q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  obtain ⟨z, bStar, hdet, horth, hgs, hkz⟩ := exists_kz_projected_basis hn hv.1 hprim q hq
  exact ⟨z, bStar, hdet, horth, hgs, hkz,
    fun k hk => flagBRat_lt_prefix_sum hn H hv k₀ hmax z hdet bStar horth hgs k hk⟩

/-- **Unconditional `HypFlagCovolume n` for every `n ∈ {4, …, 16}` (`hypFlagCovolume_4_to_16`).** -/
theorem hypFlagCovolume_4_to_16 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 16) : HypFlagCovolume n := by
  refine hypFlagCovolume_of_checkKZRatios (by omega) ?_
  have hall := kzRatios_4_to_16
  rw [List.all_eq_true] at hall
  apply hall n
  interval_cases n <;> simp

theorem hypFlagCovolume_8 : HypFlagCovolume 8 := hypFlagCovolume_4_to_16 8 (by decide) (by decide)
theorem hypFlagCovolume_9 : HypFlagCovolume 9 := hypFlagCovolume_4_to_16 9 (by decide) (by decide)
theorem hypFlagCovolume_10 : HypFlagCovolume 10 := hypFlagCovolume_4_to_16 10 (by decide) (by
  decide)
theorem hypFlagCovolume_11 : HypFlagCovolume 11 := hypFlagCovolume_4_to_16 11 (by decide) (by
  decide)
theorem hypFlagCovolume_12 : HypFlagCovolume 12 := hypFlagCovolume_4_to_16 12 (by decide) (by
  decide)
theorem hypFlagCovolume_13 : HypFlagCovolume 13 := hypFlagCovolume_4_to_16 13 (by decide) (by
  decide)
theorem hypFlagCovolume_14 : HypFlagCovolume 14 := hypFlagCovolume_4_to_16 14 (by decide) (by
  decide)
theorem hypFlagCovolume_15 : HypFlagCovolume 15 := hypFlagCovolume_4_to_16 15 (by decide) (by
  decide)

end LonelyRunner
