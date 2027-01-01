/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.SmallLRC
public import LeanPool.LonelyRunnerTen.LonelyRunner.ProductBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.FlagBound
public import LeanPool.LonelyRunnerTen.LonelyRunner.NearestPlane
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics

/-!
# Schur-Complement Covolume & Ellipsoidal Inclusion Core of `HypFlagCovolume`

Adapts Allikvere's ellipsoidal inclusion and covolume arguments (arXiv:2609.02604v2,
Lemmas 3.1–3.2) and the full-rank case of Proposition 3.4. These results support
`HypFlagCovolume` in `LonelyRunner.UpTo15.FlagNumerics`.

1. **Ellipsoidal Inclusion (`ellipsoid_subset_avoidance`, `sum_bStar_gt_last_prefix`):**
   * Exact two-coordinate identity `two_coord_speedWeight_ineq`:
     `(uᵢ + uⱼ)² - (uⱼ² qᵢ + uᵢ² qⱼ) = 2 uᵢ uⱼ (1 - uᵢ)(1 - uⱼ) ≥ 0` for
     `qₖ = speedWeight uₖ = 1 + 2 uₖ - uₖ²`.
   * `ellipsoid_subset_avoidance`: any `y ∈ ℝⁿ` in the speed-weighted ellipsoid
     `wNormSq q y = ∑ k, y_k² / q_k ≤ R²` admits a shift `t ∈ ℝ` with `‖y + t v‖_∞ ≤ R`.
   * `sum_bStar_gt_last_prefix`: combining `ellipsoid_subset_avoidance` with
     `nearest_plane_weighted` (`NearestPlane.lean`) discharges the full-rank prefix lower bound
     `flagBRat n (n - 1) < ∑ i, wNormSq q (bStar i)` unconditionally for any primitive
     counterexample.

2. **Schur-Complement Determinant & Gram-Matrix Identities (`matrix_det_lemma`,
   `bordered_det_eq`, `schur_complement_covol_sq`, `projected_covol_sq_eq`):**
   * `matrix_det_lemma`: `det(diag(d) + c · v vᵀ) = (∏ d_k) · (1 + c ∑ v_k² / d_k)` proved via
     two elementary `(n + 1) × (n + 1)` block-triangular factorizations (`Matrix.fromBlocks`).
   * `bordered_det_eq`: `det [[diag(d), v], [-vᵀ, 0]] = (∏ d_k) · (∑ v_k² / d_k)`.
   * `schur_complement_covol_sq`: for any basis `(b₀, …, b_{n-2})` of `v^⊥` completed by `w`
     with `⟨v, w⟩ = 1` and `|det [b | w]| = 1`, the `(n - 1) × (n - 1)` `q`-Gram matrix
     `G_ij = ∑ k, q_k b_{i,k} b_{j,k}` has `det G = (∏ k, q_k) · (∑ k, v_k² / q_k)`.
   * `projected_covol_sq_eq`: dual projected-lattice covolume identity for `wInner q`
     Gram–Schmidt vectors `bStar` of an integer lift `z`:
     `(∏ i, wNormSq q (bStar i)) · (∏ k, q_k) · (wNormSq q v) = 1`.

3. **Reduction of `HypFlagCovolume` (`hypFlagCovolume_of_kz_bound`):**
   Reduces `HypFlagCovolume n` strictly to Korkine–Zolotarev basis existence and the intermediate
   prefix Gram–Schmidt lower bounds (`r < n - 1`), chaining `kz_prod_ge_of_pooled`
   (`NearestPlane.lean`), `checkKZRatios`, `sum_bStar_gt_last_prefix`, and `projected_covol_sq_eq`.
-/

@[expose] public section

namespace LonelyRunner

open scoped BigOperators Matrix

/-! ## §1  Ellipsoidal Inclusion & Avoidance Lower Bound (Allikvere Lemma 3.1) -/

section EllipsoidalInclusion

/-- Exact two-coordinate inequality for `speedWeight u = 1 + 2u - u²`:
`uⱼ² · speedWeight uᵢ + uᵢ² · speedWeight uⱼ ≤ (uᵢ + uⱼ)²` for `uᵢ, uⱼ ∈ [0, 1]`. -/
theorem two_coord_speedWeight_ineq {uᵢ uⱼ : ℝ} (hi0 : 0 ≤ uᵢ) (hi1 : uᵢ ≤ 1)
    (hj0 : 0 ≤ uⱼ) (hj1 : uⱼ ≤ 1) :
    uⱼ ^ 2 * speedWeight uᵢ + uᵢ ^ 2 * speedWeight uⱼ ≤ (uᵢ + uⱼ) ^ 2 := by
  unfold speedWeight
  have hfac : 0 ≤ 2 * uᵢ * uⱼ * ((1 - uᵢ) * (1 - uⱼ)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hj1))
  linarith

/-- Two-coordinate Cauchy–Schwarz difference bound inside the weighted ellipsoid
`wNormSq q y ≤ R²`: `|uⱼ yᵢ - uᵢ yⱼ| ≤ (uᵢ + uⱼ) R`. -/
theorem ellipsoid_pair_diff_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (y : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : wNormSq (fun k => speedWeight (u k)) y ≤ R ^ 2) (i j : Fin n) :
    |u j * y i - u i * y j| ≤ (u i + u j) * R := by
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  have hqi : 0 < q i := speedWeight_pos (hu i).1 (hu i).2
  have hqj : 0 < q j := speedWeight_pos (hu j).1 (hu j).2
  have hprod_pos : 0 < q i * q j := mul_pos hqi hqj
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, abs_zero]
    exact mul_nonneg (by linarith [(hu i).1]) hR
  · have hpair_sum : y i ^ 2 / q i + y j ^ 2 / q j ≤ wNormSq q y := by
      unfold wNormSq wInner
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ y k * y k / q k := fun k _ =>
        div_nonneg (mul_self_nonneg (y k)) (speedWeight_pos (hu k).1 (hu k).2).le
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hterm k
        (Finset.mem_univ k))
      rw [Finset.sum_pair hij] at hle
      simpa [sq] using hle
    have hpair_R : y i ^ 2 / q i + y j ^ 2 / q j ≤ R ^ 2 := hpair_sum.trans hy
    have hcs :
        (u j * y i - u i * y j) ^ 2 ≤
          (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) := by
      have hdiff :
          (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) -
            (u j * y i - u i * y j) ^ 2 =
              (u j * q i * y j + u i * q j * y i) ^ 2 / (q i * q j) := by
        field_simp [hqi.ne', hqj.ne']
        ring
      have hnonneg : 0 ≤ (u j * q i * y j + u i * q j * y i) ^ 2 / (q i * q j) :=
        div_nonneg (sq_nonneg _) hprod_pos.le
      linarith
    have htwo := two_coord_speedWeight_ineq (hu i).1.le (hu i).2 (hu j).1.le (hu j).2
    have hq_nonneg : 0 ≤ u j ^ 2 * q i + u i ^ 2 * q j :=
      add_nonneg (mul_nonneg (sq_nonneg _) hqi.le) (mul_nonneg (sq_nonneg _) hqj.le)
    have hsq_le : (u j * y i - u i * y j) ^ 2 ≤ ((u i + u j) * R) ^ 2 := by
      calc (u j * y i - u i * y j) ^ 2
          ≤ (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) := hcs
        _ ≤ (u j ^ 2 * q i + u i ^ 2 * q j) * R ^ 2 :=
            mul_le_mul_of_nonneg_left hpair_R hq_nonneg
        _ ≤ (u i + u j) ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_right htwo (sq_nonneg R)
        _ = ((u i + u j) * R) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ (u i + u j) * R := mul_nonneg (by linarith [(hu i).1, (hu j).1]) hR
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg)

/-- **Ellipsoidal Inclusion (`ellipsoid_subset_avoidance`, Allikvere Lemma 3.1):**
For positive speeds `v : Fin n → ℕ` (`0 < n`) with maximum `v k₀` and weights
`q k = speedWeight (v k / v k₀)`, every `y : Fin n → ℝ` in the ellipsoid `wNormSq q y ≤ R²`
(`0 ≤ R`) can be shifted along `v` into the `L^∞` box `[-R, R]^n`:
`∃ t : ℝ, ∀ k, |y k + t * (v k : ℝ)| ≤ R`. -/
theorem ellipsoid_subset_avoidance {n : ℕ} (hn : 0 < n) (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀) (y : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) y ≤ R ^ 2) :
    ∃ t : ℝ, ∀ k : Fin n, |y k + t * (v k : ℝ)| ≤ R := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  have hinterval : ∀ i j : Fin n, (-y i - R) / (v i : ℝ) ≤ (-y j + R) / (v j : ℝ) := by
    intro i j
    have hvi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hv i)
    have hvj : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hv j)
    have hpair := ellipsoid_pair_diff_le u hu y hR hy i j
    have hlower := (abs_le.mp hpair).1
    have hscaled : M * (-((u i + u j) * R)) ≤ M * (u j * y i - u i * y j) :=
      mul_le_mul_of_nonneg_left hlower hM_pos.le
    have hlhs_eq : M * (-((u i + u j) * R)) = -(((v i : ℝ) + (v j : ℝ)) * R) := by
      dsimp only [u]
      field_simp [hM_pos.ne']
    have hrhs_eq : M * (u j * y i - u i * y j) = (v j : ℝ) * y i - (v i : ℝ) * y j := by
      dsimp only [u]
      field_simp [hM_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hscaled
    rw [div_le_div_iff₀ hvi hvj]
    have hsub : (-y j + R) * (v i : ℝ) - (-y i - R) * (v j : ℝ) =
        ((v j : ℝ) * y i - (v i : ℝ) * y j) - (-(((v i : ℝ) + (v j : ℝ)) * R)) := by ring
    linarith [hscaled, hsub]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set t : ℝ := Finset.univ.sup' hne (fun i => (-y i - R) / (v i : ℝ))
  refine ⟨t, fun k => ?_⟩
  have hvk : (0 : ℝ) < (v k : ℝ) := Nat.cast_pos.mpr (hv k)
  have hlo : (-y k - R) / (v k : ℝ) ≤ t :=
    Finset.le_sup' (fun i => (-y i - R) / (v i : ℝ)) (Finset.mem_univ k)
  have hhi : t ≤ (-y k + R) / (v k : ℝ) := by
    apply Finset.sup'_le hne
    intro i _
    exact hinterval i k
  have h1 : -y k - R ≤ t * (v k : ℝ) := (div_le_iff₀ hvk).mp hlo
  have h2 : t * (v k : ℝ) ≤ -y k + R := (le_div_iff₀ hvk).mp hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primal-weight corollary: since `1 ≤ speedWeight (u k)`, any `y` satisfying the tighter
quadratic bound `∑ k, speedWeight (u k) * y k ^ 2 ≤ R ^ 2` automatically satisfies
`wNormSq (fun k => speedWeight (u k)) y ≤ R ^ 2` and hence the avoidance shift property. -/
theorem ellipsoid_primal_le_wNormSq {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (y : Fin n → ℝ) :
    wNormSq (fun k => speedWeight (u k)) y ≤ ∑ k : Fin n, speedWeight (u k) * y k ^ 2 := by
  unfold wNormSq wInner
  refine Finset.sum_le_sum fun k _ => ?_
  have hq1 : 1 ≤ speedWeight (u k) := one_le_speedWeight (hu k).1.le (hu k).2
  have hq0 : 0 < speedWeight (u k) := lt_of_lt_of_le zero_lt_one hq1
  rw [div_le_iff₀ hq0]
  have hsq : y k * y k ≤ speedWeight (u k) * y k ^ 2 * speedWeight (u k) := by
    have hqsq : 1 ≤ speedWeight (u k) * speedWeight (u k) := by nlinarith
    have heq : speedWeight (u k) * y k ^ 2 * speedWeight (u k) =
        (speedWeight (u k) * speedWeight (u k)) * (y k * y k) := by ring
    rw [heq]
    exact le_mul_of_one_le_left (mul_self_nonneg (y k)) hqsq
  exact hsq

/-- **Lonely Runner Avoidance Contrapositive:**
If `v : Fin n → ℕ` (`2 ≤ n`) is a counterexample (`IsCounterexample v`) and `z : Fin n → ℤ`,
`τ : ℝ`, then `wNormSq q (1/2 - z - τ v) > ((n - 1) / (2 * (n + 1))) ^ 2`. -/
theorem ellipsoid_avoidance_of_counterexample {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin n → ℤ) (τ : ℝ) :
    (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 <
      wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ)))
        (fun k => (1 / 2 : ℝ) - (z k : ℝ) - τ * (v k : ℝ)) := by
  by_contra hle
  push Not at hle
  set R : ℝ := ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_nonneg : 0 ≤ R := div_nonneg (by linarith) (by positivity)
  set y : Fin n → ℝ := fun k => (1 / 2 : ℝ) - (z k : ℝ) - τ * (v k : ℝ)
  obtain ⟨t, ht⟩ := ellipsoid_subset_avoidance (by omega) v hv.1 k₀ hmax y hR_nonneg hle
  apply hv.2
  refine ⟨τ - t, fun k => ?_⟩
  have hk := abs_le.mp (ht k)
  have heq : (τ - t) * (v k : ℝ) = ((1 / 2 : ℝ) - (y k + t * (v k : ℝ))) + ((-z k : ℤ) : ℝ) := by
    dsimp only [y]
    push_cast
    ring
  rw [heq, dist1_add_int]
  have hg : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) - (y k + t * (v k : ℝ)) := by
    have hR_eq : (1 / 2 : ℝ) - R = 1 / ((n : ℝ) + 1) := by
      dsimp only [R]; field_simp; ring
    linarith [hk.2]
  have h2 : (1 / 2 : ℝ) - (y k + t * (v k : ℝ)) ≤ 1 - 1 / ((n : ℝ) + 1) := by
    have hR_eq : (1 / 2 : ℝ) + R = 1 - 1 / ((n : ℝ) + 1) := by
      dsimp only [R]; field_simp; ring
    linarith [hk.1]
  exact dist1_ge_of_mem_Icc hg h1 h2

/-- **Unconditional Full-Rank Prefix Lower Bound (`sum_bStar_gt_last_prefix`):**
Combining `ellipsoid_avoidance_of_counterexample` with `nearest_plane_weighted`
(`NearestPlane.lean`), any `wInner q`-orthogonal Gram–Schmidt basis `bStar : Fin (n - 1) → ℝ^n`
of an integer lattice lift `z` spanning `v^⊥` (with `span (insert vR (range zR)) = ⊤`)
automatically satisfies `flagBRat n (n - 1) < ∑ i, wNormSq q (bStar i)` when `IsCounterexample v`.
-/
theorem sum_bStar_gt_last_prefix {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    ((flagBRat n (n - 1) : ℚ) : ℝ) <
      ∑ i : Fin (n - 1), wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  set q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / M)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set halfVec : Fin n → ℝ := fun _ => (1 / 2 : ℝ)
  have hzV : ∀ i : Fin (n - 1), (fun k => (z i k : ℝ)) ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) :=
    fun _ => Submodule.mem_top
  have hV_le : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤
      Submodule.span ℝ (insert vR (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) := by
    rw [hspan]
  obtain ⟨z_sum, _, hnorm⟩ := nearest_plane_weighted q hq vR z ⊤ hzV hV_le bStar horth hgs
    (θ := halfVec) Submodule.mem_top
  set τ : ℝ := wInner q (halfVec - fun k => (z_sum k : ℝ)) vR / wNormSq q vR
  have hproj_eq : wProjOff q vR (halfVec - fun k => (z_sum k : ℝ)) =
      fun k => (1 / 2 : ℝ) - (z_sum k : ℝ) - τ * (v k : ℝ) := by
    ext k
    rfl
  rw [hproj_eq] at hnorm
  have hgt := ellipsoid_avoidance_of_counterexample hn hv k₀ hmax z_sum τ
  have hlt : (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 <
      (1 / 4 : ℝ) * ∑ i : Fin (n - 1), wNormSq q (bStar i) :=
    lt_of_lt_of_le hgt hnorm
  have hB_eq : ((flagBRat n (n - 1) : ℚ) : ℝ) = 4 * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 := by
    unfold flagBRat
    have hn1 : 1 ≤ n := by omega
    have hsub : n + 1 - (n - 1) = 2 := by omega
    rw [hsub]
    push_cast [Nat.cast_sub hn1]
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn_ne]
    ring
  rw [hB_eq]
  linarith

end EllipsoidalInclusion

/-! ## §2  Schur-Complement Determinant & Gram-Matrix Identities (Allikvere Lemma 3.2) -/

section SchurComplementDeterminant

private theorem det_fin_one_val {M : Matrix (Fin 1) (Fin 1) ℝ} : M.det = M 0 0 := by
  simp

/-- **Matrix Determinant Lemma (`matrix_det_lemma`):**
For any invertible diagonal matrix `diag(d)` (`∀ k, d k ≠ 0`), `v : Fin n → ℝ`, and `c : ℝ`:
`det (diag(d) + c • v vᵀ) = (∏ k, d k) * (1 + c * ∑ k, v k ^ 2 / d k)`. -/
theorem matrix_det_lemma {n : ℕ} (d v : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) (c : ℝ) :
    (Matrix.diagonal d + c • Matrix.vecMulVec v v).det =
      (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let C_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => c * v i)
  let V_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => -(c * v i / d i))
  let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => -v j)
  let S_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => v j)
  let A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks D C_col R_row 1
  let U₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 V_col 0 1
  let U₂ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 S_row 1
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hU₂_det : U₂.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hAU₁ : A * U₁ =
      Matrix.fromBlocks D 0 R_row
        (Matrix.of (fun _ _ => 1 + c * ∑ k : Fin n, v k ^ 2 / d k)) := by
    dsimp only [A, U₁]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      dsimp only [D, C_col, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
      rw [mul_neg, mul_div_cancel₀ _ (hd i)]
      ring
    · simp
    · ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj
      dsimp only [R_row, V_col]
      simp only [Matrix.add_apply, mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte]
      have hsum : ∑ k : Fin n, (-v k) * -(c * v k / d k) = c * ∑ k : Fin n, v k ^ 2 / d k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsum]
      ring
  have hAU₂ : A * U₂ = Matrix.fromBlocks (D + c • Matrix.vecMulVec v v) C_col 0 1 := by
    dsimp only [A, U₂]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      dsimp only [D, C_col, S_row]
      simp only [Matrix.add_apply, mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      ring
    · simp
    · ext i j
      dsimp only [R_row, S_row]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp
    · simp
  have hdet1 : (A * U₁).det = (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := by
    rw [hAU₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, det_fin_one_val]
    rfl
  have hdet2 : (A * U₂).det = (D + c • Matrix.vecMulVec v v).det := by
    rw [hAU₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  calc (D + c • Matrix.vecMulVec v v).det
      = (A * U₂).det := hdet2.symm
    _ = A.det * U₂.det := Matrix.det_mul A U₂
    _ = A.det := by rw [hU₂_det, mul_one]
    _ = A.det * U₁.det := by rw [hU₁_det, mul_one]
    _ = (A * U₁).det := (Matrix.det_mul A U₁).symm
    _ = (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := hdet1

/-- **Bordered Schur-Complement Determinant (`bordered_det_eq`):**
For any invertible diagonal `diag(d)` and `v : Fin n → ℝ`:
`det [[diag(d), v], [-vᵀ, 0]] = (∏ k, d k) * (∑ k, v k ^ 2 / d k)`. -/
theorem bordered_det_eq {n : ℕ} (d v : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) :
    (Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of (fun i _ => v i))
        (Matrix.of (fun _ j => -v j)) (0 : Matrix (Fin 1) (Fin 1) ℝ)).det =
      (∏ k : Fin n, d k) * (∑ k : Fin n, v k ^ 2 / d k) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let C_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => v i)
  let V_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => -(v i / d i))
  let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => -v j)
  let A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks D C_col R_row 0
  let U₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 V_col 0 1
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hAU₁ : A * U₁ =
      Matrix.fromBlocks D 0 R_row (Matrix.of (fun _ _ => ∑ k : Fin n, v k ^ 2 / d k)) := by
    dsimp only [A, U₁]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      dsimp only [D, C_col, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
      rw [mul_neg, mul_div_cancel₀ _ (hd i)]
      ring
    · simp
    · ext i j
      dsimp only [R_row, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  calc A.det = A.det * U₁.det := by rw [hU₁_det, mul_one]
    _ = (A * U₁).det := (Matrix.det_mul A U₁).symm
    _ = (∏ k : Fin n, d k) * (∑ k : Fin n, v k ^ 2 / d k) := by
          rw [hAU₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, det_fin_one_val]
          rfl

private theorem det_eq_det_topLeft_mul_last_of_col_zero {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hcol : ∀ i : Fin m, M (Fin.castSucc i) (Fin.last m) = 0) :
    M.det = (Matrix.of (fun i j : Fin m => M (Fin.castSucc i) (Fin.castSucc j))).det *
      M (Fin.last m) (Fin.last m) := by
  have hL : ∀ i : Fin m, Fin.castAdd 1 i = Fin.castSucc i := fun i => Fin.ext rfl
  have hR : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
  have heq : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin m => M (Fin.castSucc i) (Fin.castSucc j))
        0
        (Matrix.of fun (_ : Fin 1) (j : Fin m) => M (Fin.last m) (Fin.castSucc j))
        (Matrix.of fun (_ _ : Fin 1) => M (Fin.last m) (Fin.last m)) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp [finSumFinEquiv, hL]
    · have hj : j = 0 := Fin.eq_zero j
      subst hj
      simpa [finSumFinEquiv, hL, hR] using hcol i
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [finSumFinEquiv, hL, hR]
    · have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj
      simp [finSumFinEquiv, hR]
  have hdet := Matrix.det_submatrix_equiv_self finSumFinEquiv M
  rw [← hdet, heq, Matrix.det_fromBlocks_zero₁₂, det_fin_one_val]
  rfl

/-- **Schur-Complement Gram-Matrix Covolume Identity (`schur_complement_covol_sq`,
Allikvere Lemma 3.2):**
For positive weights `q : Fin (m + 1) → ℝ`, vector `v : Fin (m + 1) → ℝ`, basis
`b : Fin m → (Fin (m + 1) → ℝ)` of `v^⊥` (`∀ i, ∑ k, v k * b i k = 0`), and `w` with
`∑ k, v k * w k = 1` completing `b` to a unimodular basis (`|det (Fin.snoc b w)| = 1`),
the `(m × m)` `q`-weighted Gram matrix `G_ij = ∑ k, q k * b i k * b j k` satisfies:
`det G = (∏ k, q k) * (∑ k, v k ^ 2 / q k)`. -/
theorem schur_complement_covol_sq {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin (m + 1) → ℝ) (b : Fin m → (Fin (m + 1) → ℝ))
    (hb : ∀ i : Fin m, ∑ k : Fin (m + 1), v k * b i k = 0)
    (w : Fin (m + 1) → ℝ) (hw : ∑ k : Fin (m + 1), v k * w k = 1)
    (hdet : |(Matrix.of (Fin.snoc b w)).det| = 1) :
    (Matrix.of (fun i j : Fin m => ∑ k : Fin (m + 1), q k * b i k * b j k)).det =
      (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
  let vDual : Fin (m + 1) → ℝ := fun k => v k / q k
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.snoc b w)
  let R' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.snoc b vDual)
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal q
  let G : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j : Fin m => ∑ k : Fin (m + 1), q k * b i k * b j k)
  have hR_sq : R.det ^ 2 = 1 := by
    have h1 : |R.det| ^ 2 = 1 ^ 2 := by rw [hdet]
    simpa [sq_abs] using h1
  have hR_ne : R.det ≠ 0 := fun h => by rw [h] at hR_sq; norm_num at hR_sq
  have hv_sum_pos : 0 < ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    by_contra hle
    have h0 : ∑ k : Fin (m + 1), v k ^ 2 / q k = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq k).le)
    have hv_zero : ∀ k, v k = 0 := fun k => by
      have hmem : v k ^ 2 / q k = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hq j).le) |>.mp h0 k
          (Finset.mem_univ k)
      have hsq0 : v k ^ 2 = 0 := (div_eq_zero_iff.mp hmem).resolve_right (hq k).ne'
      exact sq_eq_zero_iff.mp hsq0
    simp [hv_zero] at hw
  have hG_ne : G.det ≠ 0 := by
    intro hG0
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hG0
    have hquad : ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 = 0 := by
      have hx_dot : x ⬝ᵥ (G *ᵥ x) = 0 := by rw [hx0, dotProduct_zero]
      have heq : x ⬝ᵥ (G *ᵥ x) = ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply]
        calc ∑ i : Fin m, x i * ∑ j : Fin m, (∑ k : Fin (m + 1), q k * b i k * b j k) * x j
            = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (m + 1),
                q k * (x i * b i k) * (x j * b j k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin m, ∑ k : Fin (m + 1), ∑ j : Fin m,
                q k * (x i * b i k) * (x j * b j k) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
                q k * (x i * b i k) * (x j * b j k) := Finset.sum_comm
          _ = ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hlin : ∀ k : Fin (m + 1), ∑ i : Fin m, x i * b i k = 0 := fun k => by
      have hmem : q k * (∑ i : Fin m, x i * b i k) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)) |>.mp
          hquad k (Finset.mem_univ k)
      have hsq0 : (∑ i : Fin m, x i * b i k) ^ 2 = 0 := (mul_eq_zero.mp hmem).resolve_left (hq
        k).ne'
      exact sq_eq_zero_iff.mp hsq0
    let x' : Fin (m + 1) → ℝ := Fin.snoc x 0
    have hx'0 : Rᵀ *ᵥ x' = 0 := by
      ext k
      simp only [Matrix.mulVec, Matrix.transpose_apply, R, Matrix.of_apply, dotProduct, x',
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply]
      rw [Finset.sum_congr rfl fun i _ => mul_comm (b i k) (x i)]
      exact hlin k
    have hRt_unit : IsUnit Rᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hR_ne
    have hx'_eq0 : x' = 0 := by
      calc x' = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x' := (Matrix.one_mulVec x').symm
        _ = (Rᵀ⁻¹ * Rᵀ) *ᵥ x' := by rw [Matrix.nonsing_inv_mul _ hRt_unit]
        _ = Rᵀ⁻¹ *ᵥ (Rᵀ *ᵥ x') := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hx'0, Matrix.mulVec_zero]
    apply hx_ne
    ext i
    have hi := congrFun hx'_eq0 (Fin.castSucc i)
    simpa [x'] using hi
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R * D * R'ᵀ
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R' * D * R'ᵀ
  have hM₁_det : M₁.det = G.det := by
    have h1 := det_eq_det_topLeft_mul_last_of_col_zero M₁ (fun i => by
      simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), b i y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (b i x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * b i x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 0 := hb i)
    have htop : Matrix.of (fun i j : Fin m => M₁ (Fin.castSucc i) (Fin.castSucc j)) = G := by
      ext i j
      simp only [M₁, G, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlast : M₁ (Fin.last m) (Fin.last m) = 1 := by
      simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), w y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (w x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * w x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 1 := hw
    rw [h1, htop, hlast, mul_one]
  have hM₂_det : M₂.det = G.det * ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    have h2 := det_eq_det_topLeft_mul_last_of_col_zero M₂ (fun i => by
      simp only [M₂, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), b i y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (b i x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * b i x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 0 := hb i)
    have htop : Matrix.of (fun i j : Fin m => M₂ (Fin.castSucc i) (Fin.castSucc j)) = G := by
      ext i j
      simp only [M₂, G, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlast : M₂ (Fin.last m) (Fin.last m) = ∑ k : Fin (m + 1), v k ^ 2 / q k := by
      simp only [M₂, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1),
              (∑ y : Fin (m + 1), (v y / q y) * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), ((v x / q x) * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x ^ 2 / q x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
    rw [h2, htop, hlast]
  have h1 : G.det = R.det * (∏ k : Fin (m + 1), q k) * R'.det := by
    rw [← hM₁_det]
    simp only [M₁, Matrix.det_mul, Matrix.det_transpose, D, Matrix.det_diagonal]
  have h2 : G.det * (∑ k : Fin (m + 1), v k ^ 2 / q k) =
      R'.det ^ 2 * (∏ k : Fin (m + 1), q k) := by
    rw [← hM₂_det]
    simp only [M₂, Matrix.det_mul, Matrix.det_transpose, D, Matrix.det_diagonal]
    ring
  have hR'_eq : R'.det = R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    have hmul : G.det * R'.det = G.det * (R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by
      calc G.det * R'.det
          = R.det * (R'.det ^ 2 * (∏ k : Fin (m + 1), q k)) := by rw [h1]; ring
        _ = R.det * (G.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by rw [h2]
        _ = G.det * (R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by ring
    exact mul_left_cancel₀ hG_ne hmul
  rw [hR'_eq] at h1
  calc G.det = R.det ^ 2 * (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
        rw [h1]; ring
    _ = (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
        rw [hR_sq, one_mul]

private theorem det_updateRow_add_mem_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    {w : Fin n → ℝ} (hw : w ∈ Submodule.span ℝ ((fun j => A j) '' {j : Fin n | j ≠ i})) :
    (A.updateRow i (A i + w)).det = A.det := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => (A.updateRow i u).det
    map_add' := fun u₁ u₂ => Matrix.det_updateRow_add A i u₁ u₂
    map_smul' := fun c u => by simpa using Matrix.det_updateRow_smul A i c u
  }
  have hker : Submodule.span ℝ ((fun j => A j) '' {j : Fin n | j ≠ i}) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change (A.updateRow i (A j)).det = 0
    have hji : j ≠ i := hj
    exact Matrix.det_zero_of_row_eq hji (funext fun k => by simp [hji])
  have hφw : φ w = 0 := LinearMap.mem_ker.mp (hker hw)
  change φ (A i + w) = A.det
  rw [map_add, hφw, add_zero]
  change (A.updateRow i (A i)).det = A.det
  simp

/-- Uniform `n × n` matrix with row `0 = vR` and row `k + 1 = zR k` for `k : Fin (n - 1)`. -/
def borderedBasis {n : ℕ} (vR : Fin n → ℝ) (zR : Fin (n - 1) → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => if _ : i.val = 0 then vR else zR ⟨i.val - 1, by have := i.isLt; omega⟩

theorem borderedBasis_succ {m : ℕ} (vR : Fin (m + 1) → ℝ) (zR : Fin m → (Fin (m + 1) → ℝ)) :
    borderedBasis vR zR = Matrix.of (Fin.cons vR zR) := by
  ext i k
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [borderedBasis]
  · simp [borderedBasis, Fin.cons_succ]

/-- Mutually orthogonal rows give a diagonal Gram matrix in the weighted inner product. -/
private theorem weightedGram_diagonal {m : ℕ} (q v : Fin (m + 1) → ℝ)
    (bStar : Fin m → (Fin (m + 1) → ℝ))
    (hbStar_orth : ∀ i : Fin m, bStar i ∈ wOrthogonal q v)
    (horth : ∀ ⦃i k : Fin m⦄, i < k → wInner q (bStar i) (bStar k) = 0) :
    let rowF := Fin.cons v bStar
    let R := Matrix.of rowF
    let Dinv := Matrix.diagonal (fun k => (q k)⁻¹)
    R * Dinv * Rᵀ = Matrix.diagonal (Fin.cons (wNormSq q v) (fun i => wNormSq q (bStar i))) := by
  intro rowF R Dinv
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R * Dinv * Rᵀ
  change G = _
  ext i j
  have hentry : G i j = wInner q (rowF i) (rowF j) := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, R, Dinv, Matrix.of_apply,
      Matrix.diagonal_apply, wInner]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hentry]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp [rowF, wNormSq]
  · simp only [rowF, Fin.cons_zero, Fin.cons_succ, Matrix.diagonal_apply,
      Ne.symm (Fin.succ_ne_zero _), ↓reduceIte]
    exact hbStar_orth j'
  · simp only [rowF, Fin.cons_zero, Fin.cons_succ, Matrix.diagonal_apply,
      Fin.succ_ne_zero, ↓reduceIte]
    rw [wInner_comm]
    exact hbStar_orth i'
  · simp only [rowF, Fin.cons_succ, Matrix.diagonal_apply, Fin.succ_inj]
    by_cases hij : i' = j'
    · subst hij; simp [wNormSq]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact horth hlt
      · rw [wInner_comm]; exact horth hgt

/-- **Dual Projected-Lattice Covolume Identity (`projected_covol_sq_eq`):**
For `q : Fin (m + 1) → ℝ` (`q k > 0`), `v : Fin (m + 1) → ℝ`, integer lift
`z : Fin m → (Fin (m + 1) → ℤ)` with `|det (Fin.cons v z)| = 1`, and `wInner q`-orthogonal
Gram–Schmidt vectors `bStar : Fin m → (Fin (m + 1) → ℝ)` of `b i = wProjOff q v (z i)`:
`(∏ i, wNormSq q (bStar i)) * (∏ k, q k) * (wNormSq q v) = 1`. -/
theorem projected_covol_sq_eq {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin (m + 1) → ℝ) (z : Fin m → (Fin (m + 1) → ℤ))
    (hdet : |(Matrix.of (Fin.cons v (fun i k => (z i k : ℝ)))).det| = 1)
    (bStar : Fin m → (Fin (m + 1) → ℝ))
    (horth : ∀ ⦃i k : Fin m⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin m,
      wProjOff q v (fun r => (z k r : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun r => (z i r : ℝ))) '' {i : Fin m | i < k})) :
    (∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) * wNormSq q v = 1 := by
  let zR : Fin m → (Fin (m + 1) → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin m → (Fin (m + 1) → ℝ) := fun i => wProjOff q v (zR i)
  have hb_orth : ∀ i : Fin m, b i ∈ wOrthogonal q v := fun i =>
    (wProjOff_mem_inf hq ⊤ trivial trivial).2
  have hbStar_orth : ∀ i : Fin m, bStar i ∈ wOrthogonal q v := by
    intro i
    have hmem : bStar i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) := by
      have hbi : b i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) :=
        Submodule.subset_span ⟨i, show i ≤ i from le_rfl, rfl⟩
      have hsub : b i - bStar i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) :=
        Submodule.span_mono (Set.image_mono (show {j : Fin m | j < i} ⊆ {j : Fin m | j ≤ i} from
          fun _ hj => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hj)))) (hgs i)
      have heq : bStar i = b i - (b i - bStar i) := (sub_sub_cancel _ _).symm
      rw [heq]
      exact Submodule.sub_mem _ hbi hsub
    have hle : Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) ≤ wOrthogonal q v := by
      rw [Submodule.span_le]
      rintro _ ⟨j, _, rfl⟩
      exact hb_orth j
    exact hle hmem
  let row0 : Fin (m + 1) → (Fin (m + 1) → ℝ) := Fin.cons v zR
  let rowF : Fin (m + 1) → (Fin (m + 1) → ℝ) := Fin.cons v bStar
  let R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of row0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of rowF
  have hprefix_det : ∀ r : ℕ, r ≤ m →
      (Matrix.of (fun i : Fin (m + 1) =>
        if i.val ≤ r then rowF i else row0 i)).det = R₀.det ∧
      ∀ (i : Fin m), i.val < r →
        zR i ∈ Submodule.span ℝ ((fun j : Fin (m + 1) =>
          if j.val ≤ r then rowF j else row0 j) '' {j : Fin (m + 1) | j.val ≤ r}) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun i hi => by omega⟩
      congr 1
      ext i k
      by_cases hi0 : i.val ≤ 0
      · have heq0 : i = 0 := by
          apply Fin.ext
          change i.val = 0
          omega
        subst heq0
        simp [rowF, row0, R₀]
      · have hne0 : i ≠ 0 := fun h => hi0 (by simp [h])
        simp [hne0, R₀]
    | succ r ih =>
      obtain ⟨ih_det, ih_span⟩ := ih (by omega)
      let Mprev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of (fun i : Fin (m + 1) => if i.val ≤ r then rowF i else row0 i)
      let idx : Fin (m + 1) := ⟨r + 1, by omega⟩
      let rFin : Fin m := ⟨r, hr⟩
      let S_prev : Set (Fin (m + 1) → ℝ) :=
        (fun j : Fin (m + 1) => Mprev j) '' {j : Fin (m + 1) | j.val ≤ r}
      have hv_mem : v ∈ Submodule.span ℝ S_prev := by
        refine Submodule.subset_span ⟨0, by simp, ?_⟩
        ext k
        simp [Mprev, rowF]
      have hz_mem : ∀ i : Fin m, i < rFin → zR i ∈ Submodule.span ℝ S_prev := fun i hi =>
        ih_span i hi
      have hb_mem : ∀ i : Fin m, i < rFin → b i ∈ Submodule.span ℝ S_prev := by
        intro i hi
        dsimp only [b, wProjOff]
        exact Submodule.sub_mem _ (hz_mem i hi) (Submodule.smul_mem _ _ hv_mem)
      have hdiff_mem : bStar rFin - zR rFin ∈ Submodule.span ℝ S_prev := by
        have h1 : bStar rFin - b rFin ∈ Submodule.span ℝ S_prev := by
          have hsub : Submodule.span ℝ (b '' {i : Fin m | i < rFin}) ≤ Submodule.span ℝ S_prev := by
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            exact hb_mem i hi
          rw [← neg_sub]
          exact Submodule.neg_mem _ (hsub (hgs rFin))
        have h2 : b rFin - zR rFin ∈ Submodule.span ℝ S_prev := by
          dsimp only [b, wProjOff]
          have hsub_eq : zR rFin - (wInner q (zR rFin) v / wNormSq q v) • v - zR rFin =
              (-(wInner q (zR rFin) v / wNormSq q v)) • v := by
            ext k; simp
          rw [hsub_eq]
          exact Submodule.smul_mem _ _ hv_mem
        have heq : bStar rFin - zR rFin = (bStar rFin - b rFin) + (b rFin - zR rFin) := by
          abel
        rw [heq]
        exact Submodule.add_mem _ h1 h2
      have hdiff_ne : bStar rFin - zR rFin ∈
          Submodule.span ℝ ((fun j : Fin (m + 1) => Mprev j) '' {j : Fin (m + 1) | j ≠ idx}) := by
        have himg : {j : Fin (m + 1) | j.val ≤ r} ⊆ {j : Fin (m + 1) | j ≠ idx} := by
          intro j hj heq
          have hjv : j.val ≤ r := hj
          have hv1 := congrArg Fin.val heq
          dsimp [idx] at hv1
          omega
        exact Submodule.span_mono (Set.image_mono himg) hdiff_mem
      have hupd_eq : Mprev.updateRow idx (Mprev idx + (bStar rFin - zR rFin)) =
          Matrix.of (fun i : Fin (m + 1) => if i.val ≤ r + 1 then rowF i else row0 i) := by
        ext i k
        by_cases hi_eq : i = idx
        · subst hi_eq
          have hi_not : ¬ (idx.val ≤ r) := by dsimp [idx]; omega
          have hi_le : idx.val ≤ r + 1 := by dsimp [idx]; omega
          have hidx_succ : idx = Fin.succ rFin := by ext; simp [idx, rFin]
          simp only [Matrix.updateRow_self, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
            hi_not, ↓reduceIte, hi_le, Mprev]
          rw [hidx_succ]
          simp [row0, rowF, Fin.cons_succ]
        · have hival_ne : i.val ≠ r + 1 := fun h => hi_eq (Fin.ext h)
          have hle_iff : (i.val ≤ r + 1) ↔ (i.val ≤ r) := by omega
          simp only [Matrix.updateRow_ne hi_eq, Matrix.of_apply, Mprev, hle_iff]
      have hdet_eq :
          (Matrix.of (fun i : Fin (m + 1) =>
            if i.val ≤ r + 1 then rowF i else row0 i)).det = R₀.det := by
        rw [← hupd_eq, det_updateRow_add_mem_span Mprev idx hdiff_ne, ih_det]
      refine ⟨hdet_eq, fun i hi => ?_⟩
      let Mnext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of (fun l : Fin (m + 1) => if l.val ≤ r + 1 then rowF l else row0 l)
      let S_next : Set (Fin (m + 1) → ℝ) :=
        (fun j : Fin (m + 1) => Mnext j) '' {j : Fin (m + 1) | j.val ≤ r + 1}
      have hS_sub : S_prev ⊆ S_next := by
        rintro _ ⟨j, hj, rfl⟩
        have hj_le : j.val ≤ r := hj
        have hj1 : j.val ≤ r + 1 := Nat.le_succ_of_le hj_le
        refine ⟨j, hj1, ?_⟩
        ext k
        simp [Mprev, Mnext, hj_le, hj1]
      have hprev_sub : Submodule.span ℝ S_prev ≤ Submodule.span ℝ S_next :=
        Submodule.span_mono hS_sub
      by_cases hir : i.val < r
      · exact hprev_sub (ih_span i hir)
      · have hieq : i = rFin := Fin.ext (by dsimp [rFin]; omega)
        have hidx_succ : idx = Fin.succ i := by
          ext
          change r + 1 = i.val + 1
          have : i.val = r := by omega
          omega
        have hrowF_mem : bStar i ∈ Submodule.span ℝ S_next := by
          refine Submodule.subset_span ⟨idx, by dsimp [idx]; omega, ?_⟩
          ext k
          have hi_le : idx.val ≤ r + 1 := by dsimp [idx]; omega
          simp only [Mnext, Matrix.of_apply, hi_le, ↓reduceIte]
          rw [hidx_succ]
          simp [rowF, Fin.cons_succ]
        have hdiff_i : bStar i - zR i ∈ Submodule.span ℝ S_next :=
          hprev_sub (hieq ▸ hdiff_mem)
        have heq : zR i = bStar i - (bStar i - zR i) := (sub_sub_cancel _ _).symm
        rw [heq]
        exact Submodule.sub_mem _ hrowF_mem hdiff_i
  have hR_eq_det : R.det = R₀.det := by
    have hfull := (hprefix_det m le_rfl).1
    have hR_eq : Matrix.of (fun i : Fin (m + 1) => if i.val ≤ m then rowF i else row0 i) = R := by
      ext i k
      have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      simp [hi, R]
    rwa [hR_eq] at hfull
  have hR_sq : R.det ^ 2 = 1 := by
    rw [hR_eq_det]
    have h1 : |R₀.det| ^ 2 = 1 ^ 2 := by rw [hdet]
    simpa [sq_abs, R₀] using h1
  let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (fun k => (q k)⁻¹)
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R * Dinv * Rᵀ
  have hG_diag : G = Matrix.diagonal (Fin.cons (wNormSq q v)
      (fun i : Fin m => wNormSq q (bStar i))) :=
    weightedGram_diagonal q v bStar hbStar_orth horth
  have hdet_eq : (∏ k : Fin (m + 1), (q k)⁻¹) =
      wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i) := by
    have hG_det1 : G.det = (∏ k : Fin (m + 1), (q k)⁻¹) := by
      simp only [G, Matrix.det_mul, Matrix.det_transpose, Dinv, Matrix.det_diagonal]
      rw [show R.det * (∏ k : Fin (m + 1), (q k)⁻¹) * R.det =
        R.det ^ 2 * ∏ k : Fin (m + 1), (q k)⁻¹ by ring, hR_sq, one_mul]
    have hG_det2 : G.det = wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i) := by
      rw [hG_diag, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    exact hG_det1.symm.trans hG_det2
  have hmul : (∏ k : Fin (m + 1), (q k)⁻¹) * (∏ k : Fin (m + 1), q k) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => inv_mul_cancel₀ (hq k).ne'
  calc (∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) * wNormSq q v
      = (wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) := by ring
    _ = (∏ k : Fin (m + 1), (q k)⁻¹) * (∏ k : Fin (m + 1), q k) := by rw [← hdet_eq]
    _ = 1 := hmul

end SchurComplementDeterminant

/-! ## §3  Clean Reduction of `HypFlagCovolume` to KZ Basis Bounds -/

section FlagCovolumeReduction

private theorem flagCRat_pos {n i : ℕ} (hi : i < n - 1) : (0 : ℚ) < flagCRat n i := by
  unfold flagCRat flagBRat
  have hlt1 : (2 * i : ℚ) / (((n + 1) * (n + 1 - i) : ℕ) : ℚ) <
      (2 * (i + 1 : ℕ) : ℚ) / (((n + 1) * (n + 1 - (i + 1)) : ℕ) : ℚ) := by
    have hd1 : (0 : ℚ) < (((n + 1) * (n + 1 - i) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (by omega : 0 < n + 1 - i)
    have hd2 : (0 : ℚ) < (((n + 1) * (n + 1 - (i + 1)) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (by omega : 0 < n + 1 - (i + 1))
    rw [div_lt_div_iff₀ hd1 hd2]
    have hnum : i * (n + 1 - (i + 1)) < (i + 1) * (n + 1 - i) := by
      zify [show i + 1 ≤ n + 1 by omega, show i ≤ n + 1 by omega]
      nlinarith
    have hnumQ : ((n + 1 : ℕ) : ℚ) * ((i * (n + 1 - (i + 1)) : ℕ) : ℚ) <
        ((n + 1 : ℕ) : ℚ) * (((i + 1) * (n + 1 - i) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left hnum (Nat.succ_pos n)
    push_cast at hnumQ ⊢
    linarith
  have h0_le : (0 : ℚ) ≤ (2 * i : ℚ) / (((n + 1) * (n + 1 - i) : ℕ) : ℚ) := by positivity
  have hsq : ((2 * i : ℚ) / (((n + 1) * (n + 1 - i) : ℕ) : ℚ)) ^ 2 <
      ((2 * (i + 1 : ℕ) : ℚ) / (((n + 1) * (n + 1 - (i + 1)) : ℕ) : ℚ)) ^ 2 := by
    nlinarith [hlt1, h0_le]
  push_cast at hsq ⊢
  linarith

private theorem sum_flagCRat_eq_flagBRat (n k : ℕ) :
    ∑ i ∈ Finset.range k, flagCRat n i = flagBRat n k := by
  induction k with
  | zero =>
    unfold flagBRat
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold flagCRat
    ring

private theorem sum_Iic_flagCRat_eq_flagBRat {m : ℕ} (n : ℕ) (k : Fin m) :
    ∑ i ∈ Finset.Iic k, flagCRat n i.val = flagBRat n (k.val + 1) := by
  have hbij : ∑ i ∈ Finset.Iic k, flagCRat n i.val =
      ∑ r ∈ Finset.range (k.val + 1), flagCRat n r := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range]
      have hle : i ≤ k := Finset.mem_Iic.mp hi
      have hval : i.val ≤ k.val := hle
      omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨⟨r, by omega⟩, Finset.mem_Iic.mpr (by change r ≤ k.val; omega), rfl⟩
    · intros; rfl
  rw [hbij, sum_flagCRat_eq_flagBRat]

private theorem prod_map_range_eq (f : ℕ → ℚ) :
    ∀ m : ℕ, ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, Finset.prod_range_succ]

private theorem flagKRat_eq_prod_fin (n : ℕ) :
    flagKRat n = ∏ i : Fin (n - 1), flagCRat n i.val := by
  unfold flagKRat
  rw [prod_map_range_eq, Fin.prod_univ_eq_prod_range]

/-- Strict-prefix version of `kz_prod_ge_of_pooled` (`NearestPlane.lean`):
if `m ≥ 1`, `3 * t_i ≤ 4 * t_{i+1}`, `4 * d_i ≤ 3 * d_{i+1}`, and every prefix sum satisfies
strict inequality `∑_{i ≤ k} d_i < ∑_{i ≤ k} t_i`, then `∏_i d_i < ∏_i t_i`. -/
theorem kz_prod_lt_of_strict_prefixes {m : ℕ} (hm : 0 < m) (t d : Fin m → ℝ)
    (ht_pos : ∀ i, 0 < t i) (hd_pos : ∀ i, 0 < d i)
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m), 3 * t i ≤ 4 * t ⟨i.val + 1, h⟩)
    (hd_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d i ≤ 3 * d ⟨i.val + 1, h⟩)
    (hpref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d i) < ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, d i < ∏ i : Fin m, t i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let ratio : Fin m → ℝ := fun k => (∑ i ∈ Finset.Iic k, t i) / (∑ i ∈ Finset.Iic k, d i)
  set α : ℝ := Finset.univ.inf' hne ratio
  have hden_pos : ∀ k : Fin m, 0 < ∑ i ∈ Finset.Iic k, d i := fun k =>
    Finset.sum_pos (fun i _ => hd_pos i) ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  have hα_gt1 : 1 < α := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact (one_lt_div (hden_pos k)).mpr (hpref k)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  let d' : Fin m → ℝ := fun i => α * d i
  have hd'_pos : ∀ i, 0 < d' i := fun i => mul_pos hα_pos (hd_pos i)
  have hd'_inc : ∀ (i : Fin m) (h : i.val + 1 < m), 4 * d' i ≤ 3 * d' ⟨i.val + 1, h⟩ := by
    intro i h
    change 4 * (α * d i) ≤ 3 * (α * d ⟨i.val + 1, h⟩)
    nlinarith [hd_inc i h, hα_pos]
  have hd'_pref : ∀ k : Fin m, (∑ i ∈ Finset.Iic k, d' i) ≤ ∑ i ∈ Finset.Iic k, t i := by
    intro k
    have hle : α ≤ ratio k := Finset.inf'_le ratio (Finset.mem_univ k)
    have hmul : α * (∑ i ∈ Finset.Iic k, d i) ≤ ∑ i ∈ Finset.Iic k, t i :=
      (le_div_iff₀ (hden_pos k)).mp hle
    simpa [d', Finset.mul_sum] using hmul
  have hprod_le : ∏ i : Fin m, d' i ≤ ∏ i : Fin m, t i :=
    kz_prod_ge_of_pooled t d' ht_pos hd'_pos ht_kz hd'_inc hd'_pref
  have hd'_prod : ∏ i : Fin m, d' i = α ^ m * ∏ i : Fin m, d i := by
    simp only [d']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hd_prod_pos : 0 < ∏ i : Fin m, d i := Finset.prod_pos fun i _ => hd_pos i
  have hpow_gt1 : 1 < α ^ m := one_lt_pow₀ hα_gt1 hm.ne'
  rw [hd'_prod] at hprod_le
  nlinarith

private theorem span_eq_top_of_abs_det_eq_one {n : ℕ} (vR : Fin n → ℝ)
    (zR : Fin (n - 1) → (Fin n → ℝ))
    (hdet : |(borderedBasis vR zR).det| = 1) (hn : 1 ≤ n) :
    Submodule.span ℝ (insert vR (Set.range zR)) = ⊤ := by
  let R₀ : Matrix (Fin n) (Fin n) ℝ := borderedBasis vR zR
  have hdet_ne : R₀.det ≠ 0 := by
    intro h0
    have : |(0 : ℝ)| = 1 := h0 ▸ hdet
    norm_num at this
  have hRt_unit : IsUnit R₀ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet_ne
  rw [eq_top_iff]
  intro y _
  let c : Fin n → ℝ := R₀ᵀ⁻¹ *ᵥ y
  have hy_eq : R₀ᵀ *ᵥ c = y := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRt_unit, Matrix.one_mulVec]
  have hy_sum : y = ∑ j : Fin n, c j • R₀ j := by
    ext k
    have hk := congrFun hy_eq k
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hk ⊢
    rw [← hk]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hy_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (Submodule.subset_span ?_)
  by_cases hj : j.val = 0
  · left
    ext k
    dsimp only [R₀, borderedBasis]
    simp [hj]
  · right
    refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
    ext k
    dsimp only [R₀, borderedBasis]
    simp [hj]

/-- **Clean Reduction of `HypFlagCovolume n` (`hypFlagCovolume_of_kz_bound`):**
Given `n ≥ 3` and `checkKZRatios n = true` (discharged by `kzRatios_4_to_16` for `4 ≤ n ≤ 16`),
reduces `HypFlagCovolume n` strictly to the existence of a unimodular integer lift
`z : Fin (n - 1) → (Fin n → ℤ)` of a Korkine–Zolotarev basis `bStar : Fin (n - 1) → ℝⁿ` on
`v^⊥` satisfying the KZ ratio condition `3 ‖b^*_i‖² ≤ 4 ‖b^*_{i+1}‖²` and the strict prefix
Gram–Schmidt lower bounds `flagBRat n r < ∑_{i < r} ‖b^*_i‖²` for `1 ≤ r < n - 1`
(the final full-rank prefix `r = n - 1` is discharged automatically via
`sum_bStar_gt_last_prefix`). -/
theorem hypFlagCovolume_of_kz_bound {n : ℕ} (hn : 3 ≤ n) (hcz : checkKZRatios n = true)
    (hKZ : HypH n → ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ k₀ : Fin n, (∀ k : Fin n, v k ≤ v k₀) →
        let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
        let q : Fin n → ℝ := fun k => speedWeight (u k)
        let vR : Fin n → ℝ := fun k => (v k : ℝ)
        ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
          |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 ∧
          (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
          (∀ k : Fin (n - 1),
            wProjOff q vR (fun r => (z k r : ℝ)) - bStar k ∈
              Submodule.span ℝ ((fun i => wProjOff q vR (fun r => (z i r : ℝ))) ''
                {i : Fin (n - 1) | i < k})) ∧
          (∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
            3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar ⟨i.val + 1, h⟩)) ∧
          (∀ (k : Fin (n - 1)), k.val + 1 < n - 1 →
            ((flagBRat n (k.val + 1) : ℚ) : ℝ) < ∑ i ∈ Finset.Iic k, wNormSq q (bStar i))) :
    HypFlagCovolume n := by
  intro H v hv hprim k₀ hmax
  dsimp only
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  obtain ⟨z, bStar, hdet, horth, hgs, hkz_ratio, hpref_lt⟩ := hKZ H v hv hprim k₀ hmax
  have hspan : Submodule.span ℝ (insert vR (Set.range fun i : Fin (n - 1) => fun k =>
    (z i k : ℝ))) = ⊤ :=
    span_eq_top_of_abs_det_eq_one vR (fun i k => (z i k : ℝ)) hdet (by omega)
  have hlast_lt : ((flagBRat n (n - 1) : ℚ) : ℝ) < ∑ i : Fin (n - 1), wNormSq q (bStar i) :=
    sum_bStar_gt_last_prefix (by omega) hv k₀ hmax z hspan bStar horth hgs
  have hpref_all : ∀ k : Fin (n - 1),
      ((flagBRat n (k.val + 1) : ℚ) : ℝ) < ∑ i ∈ Finset.Iic k, wNormSq q (bStar i) := by
    intro k
    by_cases hk : k.val + 1 < n - 1
    · exact hpref_lt k hk
    · have hk_last : k.val + 1 = n - 1 := by omega
      have hIic_univ : Finset.Iic k = Finset.univ := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
        change i.val ≤ k.val
        omega
      rw [hk_last, hIic_univ]
      exact hlast_lt
  have hcov1 : (∏ j : Fin (n - 1), wNormSq q (bStar j)) * (∏ k : Fin n, q k) * wNormSq q vR = 1 :=
    by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hdet' : |(Matrix.of (Fin.cons vR (fun i k => (z i k : ℝ)))).det| = 1 := by
      rw [← borderedBasis_succ]
      exact hdet
    exact projected_covol_sq_eq q hq vR z hdet' bStar horth hgs
  let tSeq : Fin (n - 1) → ℝ := fun i => wNormSq q (bStar i)
  let dSeq : Fin (n - 1) → ℝ := fun i => ((flagCRat n i.val : ℚ) : ℝ)
  have ht_pos : ∀ i : Fin (n - 1), 0 < tSeq i := by
    intro i
    by_contra hle
    have h0 : wNormSq q (bStar i) = 0 :=
      le_antisymm (not_lt.mp hle) (wNormSq_nonneg hq (bStar i))
    have hprod_0 : ∏ j : Fin (n - 1), wNormSq q (bStar j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod_0, zero_mul, zero_mul] at hcov1
    norm_num at hcov1
  have hd_pos : ∀ i : Fin (n - 1), 0 < dSeq i := fun i =>
    Rat.cast_pos.mpr (flagCRat_pos i.isLt)
  have hd_inc : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      4 * dSeq i ≤ 3 * dSeq ⟨i.val + 1, h⟩ := by
    intro i h
    unfold checkKZRatios at hcz
    rw [List.all_eq_true] at hcz
    have hi_mem : i.val ∈ List.range (n - 2) := List.mem_range.mpr (by omega)
    have hdec := hcz i.val hi_mem
    rw [decide_eq_true_eq] at hdec
    have hR : ((4 * flagCRat n i.val : ℚ) : ℝ) < ((3 * flagCRat n (i.val + 1) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hdec
    push_cast at hR
    exact hR.le
  have hpref_dSeq : ∀ k : Fin (n - 1), ∑ i ∈ Finset.Iic k, dSeq i < ∑ i ∈ Finset.Iic k, tSeq i := by
    intro k
    have hsum_eq : ∑ i ∈ Finset.Iic k, dSeq i = ((flagBRat n (k.val + 1) : ℚ) : ℝ) := by
      dsimp only [dSeq]
      rw [← Rat.cast_sum, sum_Iic_flagCRat_eq_flagBRat]
    rw [hsum_eq]
    exact hpref_all k
  have hprod_lt : ((flagKRat n : ℚ) : ℝ) < ∏ i : Fin (n - 1), wNormSq q (bStar i) := by
    have h1 := kz_prod_lt_of_strict_prefixes (by omega : 0 < n - 1) tSeq dSeq ht_pos hd_pos
      hkz_ratio hd_inc hpref_dSeq
    have hK_eq : ((flagKRat n : ℚ) : ℝ) = ∏ i : Fin (n - 1), dSeq i := by
      dsimp only [dSeq]
      rw [flagKRat_eq_prod_fin, Rat.cast_prod]
    rw [hK_eq]
    exact h1
  have hq_prod_pos : 0 < ∏ k : Fin n, q k := Finset.prod_pos fun k _ => hq k
  have hw_vR_eq : M ^ 2 * ∑ k : Fin n, u k ^ 2 / q k = wNormSq q vR := by
    unfold wNormSq wInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u, vR]
    field_simp [hM_pos.ne']
  have hw_vR_pos : 0 < wNormSq q vR := by
    unfold wNormSq wInner
    refine Finset.sum_pos (fun k _ => div_pos (mul_pos (Nat.cast_pos.mpr (hv.1 k))
      (Nat.cast_pos.mpr (hv.1 k))) (hq k)) ⟨k₀, Finset.mem_univ k₀⟩
  rw [hw_vR_eq]
  calc ((flagKRat n : ℚ) : ℝ) * (∏ k : Fin n, q k) * wNormSq q vR
      < (∏ j : Fin (n - 1), wNormSq q (bStar j)) * (∏ k : Fin n, q k) * wNormSq q vR := by
        gcongr
    _ = 1 := hcov1

end FlagCovolumeReduction

end LonelyRunner
