/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Direction control from nested chord defects. The geometric argument of
`Curvature/Profile/Strip/Direction.lean` applies to the free and strip metrics. -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem profileRoot_exists_double_radius {E : Type*} [SeminormedAddCommGroup E]
    (v : ℕ → E) {N i : ℕ} (hi : i ≤ N)
    (hstep : ∀ j < N, ‖v (j + 1) - v j‖ ≤ 1) (hr : 1 ≤ ‖v i‖)
    (hN : 2 * ‖v i‖ ≤ ‖v N‖) :
    ∃ j, i < j ∧ j ≤ N ∧ 2 * ‖v i‖ ≤ ‖v j‖ ∧ ‖v j‖ ≤ 3 * ‖v i‖ := by
  classical
  have hex : ∃ k, i ≤ k ∧ 2 * ‖v i‖ ≤ ‖v k‖ := ⟨N, hi, hN⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  have hjN : j ≤ N := Nat.find_min' hex ⟨hi, hN⟩
  have hij : i < j := by
    refine hj.1.lt_of_ne ?_
    intro h
    rw [← h] at hj
    linarith only [hj.2, hr]
  have hprev : ¬ (i ≤ j - 1 ∧ 2 * ‖v i‖ ≤ ‖v (j - 1)‖) :=
    Nat.find_min hex (by omega)
  have hlt : ‖v (j - 1)‖ < 2 * ‖v i‖ := lt_of_not_ge fun h => hprev ⟨by omega, h⟩
  have hst := hstep (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hst
  refine ⟨j, hij, hjN, hj.2, ?_⟩
  linarith only [hr, hlt, hst, norm_le_norm_sub_add (v j) (v (j - 1))]

private theorem profileRoot_norm_sub_le_of_double_radius {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
    (v : ℕ → E) (D : E → G) (N : ℕ) {R B β : ℝ} (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hstep : ∀ j < N, ‖v (j + 1) - v j‖ ≤ 1)
    (hclose : ∀ i j, i ≤ j → j ≤ N → R ≤ ‖v i‖ → ‖v j‖ ≤ 3 * ‖v i‖ →
      2 * ‖v i‖ ≤ ‖v j‖ → ‖D (v i) - D (v j)‖ ≤ B * ‖v i‖ ^ (-β))
    (hterminal : ∀ i ≤ N, R ≤ ‖v i‖ → ‖v N‖ < 2 * ‖v i‖ →
      ‖D (v i) - D (v N)‖ ≤ B * ‖v i‖ ^ (-β)) :
    ∀ i ≤ N, R ≤ ‖v i‖ →
      ‖D (v i) - D (v N)‖ ≤ (B / (1 - (2 : ℝ) ^ (-β))) * ‖v i‖ ^ (-β) := by
  let q := (2 : ℝ) ^ (-β)
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)
  let A := B / (1 - q)
  have hA₀ : 0 ≤ A := div_nonneg hB (by linarith)
  have hAid : B + A * q = A := by
    have h := div_mul_cancel₀ B (sub_ne_zero.mpr hq₁.ne')
    change A * (1 - q) = B at h
    linarith only [h]
  intro i hi hir
  induction hd : N - i using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hri : 0 < ‖v i‖ := by linarith only [hR, hir]
    by_cases hsmall : ‖v N‖ < 2 * ‖v i‖
    · exact (hterminal i hi hir hsmall).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hAid, mul_nonneg hA₀ hq₀.le])
          (Real.rpow_nonneg (norm_nonneg _) _))
    obtain ⟨j, hij, hj, hjr, hjr'⟩ := profileRoot_exists_double_radius v hi hstep
      (hR.trans hir) (le_of_not_gt hsmall)
    have hjR : R ≤ ‖v j‖ := by linarith only [hjr, hir, hri]
    have hdecay : ‖v j‖ ^ (-β) ≤ q * ‖v i‖ ^ (-β) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hri.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hjr (neg_nonpos.mpr hβ.le)
    have hji := ih (N - j) (by omega) j hj hjR rfl
    calc
      _ ≤ ‖D (v i) - D (v j)‖ + ‖D (v j) - D (v N)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B * ‖v i‖ ^ (-β) + A * (q * ‖v i‖ ^ (-β)) :=
        add_le_add (hclose i j hij.le hj hir hjr' hjr)
          (hji.trans (mul_le_mul_of_nonneg_left hdecay hA₀))
      _ = _ := by
        change _ = A * _
        rw [← mul_assoc, ← add_mul, hAid]

private theorem profileRoot_error_ratio {r K M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    (3 * K * (M * r) ^ (9 / 10 : ℝ)) / r =
      (3 * K * M ^ (9 / 10 : ℝ)) * r ^ (-1 / 10 : ℝ) := by
  rw [Real.mul_rpow hM hr.le, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub_one hr.ne']
  congr 2
  norm_num

/-- Supporting vectors along a curve whose nested chords have small triangle defects.
The distance from the initial endpoint doubles until it is comparable to the final chord. -/
private theorem exists_profileRoot_norm_fderiv_sub_le (μ : PtNorm 1) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC1 : IsC1HolderOnCircle μ α)
    (K : ℝ) (hK : 0 < K) :
    ∃ A β : ℝ, 0 < A ∧ 0 < β ∧
      ∀ (v : ℕ → Pt 1) (N : ℕ) (R : ℝ), 1 ≤ R → v N ≠ 0 →
        (∀ i < N, ‖v (i + 1) - v i‖ ≤ 1) →
        (∀ i j, i ≤ j → j ≤ N →
          μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤
            3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (9 / 10 : ℝ)) →
        ∀ i ≤ N, R ≤ ‖v i‖ →
          ‖fderiv ℝ (fun z => μ.val z) (v i) - fderiv ℝ (fun z => μ.val z) (v N)‖ ≤
            A * R ^ (-β) := by
  obtain ⟨C, hC, hdual⟩ := exists_norm_fderiv_sub_le_triangle μ hα hα₁ hC1
  let γ := α / (1 + α)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let β := γ / 10
  have hβ : 0 < β := by positivity
  let B := C * (3 * K * (4 : ℝ) ^ (9 / 10 : ℝ)) ^ γ
  have hB : 0 < B := by dsimp [B]; positivity
  let A := B / (1 - (2 : ℝ) ^ (-β))
  have hA : 0 < A := div_pos hB (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)))
  refine ⟨A, β, hA, hβ, fun v N R hR hN hstep hdef i hi hir => ?_⟩
  let D := fderiv ℝ (fun z => μ.val z)
  have hlocal (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) (hir : R ≤ ‖v i‖)
      (hj₀ : v j ≠ 0) (hjr : ‖v j‖ ≤ 3 * ‖v i‖) :
      ‖D (v i) - D (v j)‖ ≤ B * ‖v i‖ ^ (-β) := by
    have hri : 0 < ‖v i‖ := by linarith only [hR, hir]
    have hsum : max R (‖v i‖ + ‖v j‖) ≤ 4 * ‖v i‖ := by
      apply max_le <;> linarith only [hri, hir, hjr]
    have hdef' := (hdef i j hij hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_trans (by linarith) (le_max_left _ _)) hsum (by norm_num))
      (by positivity))
    have hratio := div_le_div_of_nonneg_right hdef' hri.le
    rw [profileRoot_error_ratio hri (by norm_num : (0 : ℝ) ≤ 4)] at hratio
    have hnon : 0 ≤ μ.val (v i) + μ.val (v j - v i) - μ.val (v j) := by
      rw [sub_nonneg]
      simpa only [add_sub_cancel] using map_add_le_add μ.val (v i) (v j - v i)
    refine (hdual _ _ (norm_pos_iff.mp hri) hj₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hnon hri.le) hratio hγ.le) hC.le |>.trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hri.le _), ← Real.rpow_mul hri.le,
      ← mul_assoc]
    congr 2
    dsimp [β]
    ring
  have htrack := profileRoot_norm_sub_le_of_double_radius v D N hR hB.le hβ hstep
    (fun j k hjk hk hjR hkr hd => hlocal j k hjk hk hjR
      (norm_pos_iff.mp (by linarith only [hR, hjR, hd])) hkr)
    (fun j hj hjR hs => hlocal j N hj le_rfl hjR hN (by linarith only [hR, hjR, hs]))
    i hi hir
  exact htrack.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hir (neg_nonpos.mpr hβ.le)) hA.le)

/-- Uniform direction control for curves with sufficiently small nested-chord defects. -/
theorem exists_profileRoot_curve_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC1 : IsC1HolderOnCircle μ α)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (v : ℕ → Pt 1) (N : ℕ) (R : ℝ), R₀ ≤ R → v N ≠ 0 →
      (∀ i < N, ‖v (i + 1) - v i‖ ≤ 1) →
      (∀ i j, i ≤ j → j ≤ N →
        μ.val (v i) + μ.val (v j - v i) - μ.val (v j) ≤
          3 * K * (max R (‖v i‖ + ‖v j‖)) ^ (9 / 10 : ℝ)) →
      ∀ i ≤ N, R ≤ ‖v i‖ →
        ‖(‖v i‖ : ℝ)⁻¹ • v i - (‖v N‖ : ℝ)⁻¹ • v N‖ ≤ ε := by
  obtain ⟨A, β, _, hβ, htrack⟩ := exists_profileRoot_norm_fderiv_sub_le μ hα hα₁ hC1 K hK
  obtain ⟨η, hη, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC1.1 hε
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-β)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ).const_mul A
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hη))
  refine ⟨max 1 r₀, le_max_left _ _, fun v N R hR hN hstep hdef i hi hir => ?_⟩
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hvi : v i ≠ 0 := norm_pos_iff.mp (by linarith only [hR₁, hir])
  have hd := htrack v N R hR₁ hN hstep hdef i hi hir
  let e : Pt 1 := (‖v i‖ : ℝ)⁻¹ • v i
  let e' : Pt 1 := (‖v N‖ : ℝ)⁻¹ • v N
  change ‖e - e'‖ ≤ ε
  apply hinv e e' (norm_smul_inv_norm (𝕜 := ℝ) hvi) (norm_smul_inv_norm (𝕜 := ℝ) hN)
  dsimp only [e, e']
  rw [fderiv_smul_eq μ (x := v i) (inv_pos.mpr (norm_pos_iff.mpr hvi)),
    fderiv_smul_eq μ (x := v N) (inv_pos.mpr (norm_pos_iff.mpr hN))]
  exact hd.trans (hr₀ R ((le_max_right _ _).trans hR)).le

end FPPCurvature
