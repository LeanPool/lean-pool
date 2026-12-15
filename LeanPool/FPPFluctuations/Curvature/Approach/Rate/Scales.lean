/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Selection of the trial scale and comparison of the saving scales (pl:3866–3873). -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Number of blocks of `J` layers at the largest scale satisfying the width budget. -/
@[expose] noncomputable def approachTrialBlockCount (μ : PtNorm 1) (t : ℝ)
    (L ρ J : ℕ) (D K : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => m * J ≤ ρ ∧
    D * K * scaleW μ ((m * J : ℕ) * (L : ℝ)) t ≤ scaleW μ ((ρ : ℝ) * L) t) ρ

/-- There is a uniform lower bound on the number of available layers at which
the largest qualifying multiple of `JL` exists and satisfies both width bounds. -/
theorem approachTrialBlockCount_spec (μ : PtNorm 1) (c D K : ℝ)
    (hc : 0 < c) (hD : 2 ≤ D) (hK : 1 ≤ K) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ ρ₀ : ℕ, ∀ {t : ℝ},
      (∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
        scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t) →
      ∀ {L ρ : ℕ}, 1 ≤ L → ρ₀ ≤ ρ →
      let m := approachTrialBlockCount μ t L ρ J D K
      let s := ((m * J : ℕ) * (L : ℝ))
      let r := ((ρ : ℝ) * L)
      1 ≤ m ∧ 1 ≤ s ∧ 2 * K * (m * J : ℕ) ≤ ρ ∧
        D * K * scaleW μ s t ≤ scaleW μ r t ∧
        scaleW μ r t ≤ 2 * D * K * scaleW μ s t := by
  classical
  have hlim := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (Real.sqrt (D * K)))
  refine ⟨max 1 N * J, ?_⟩
  intro t hg L ρ hL hρ
  dsimp only
  let m := approachTrialBlockCount μ t L ρ J D K
  let s := ((m * J : ℕ) * (L : ℝ))
  let r := ((ρ : ℝ) * L)
  let l := ((J : ℝ) * L)
  have hlo : (1 : ℝ) ≤ l := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hJ) (by exact_mod_cast hL)
  have hJρ : J ≤ ρ := by
    have h : J ≤ max 1 N * J := by simpa only [one_mul] using Nat.mul_le_mul_right J (le_max_left 1
    N)
    exact h.trans hρ
  have hlr : l ≤ r := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJρ) (Nat.cast_nonneg L)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hquot : r / l = (ρ : ℝ) / J := by
    dsimp only [r, l]
    field_simp
  have hNρ : (N : ℝ) ≤ r / l := by
    rw [hquot, le_div_iff₀ hJpos]
    exact_mod_cast (Nat.mul_le_mul_right J (le_max_right 1 N)).trans hρ
  have hQ (u : ℝ) (hu : 0 < u) : 0 < scaleR μ u t :=
    (FPPLattice.Provider.scaleR_spec μ hu t).1
  have hlQ := hQ l (zero_lt_one.trans_le hlo)
  have hcN : Real.sqrt (D * K) ≤ c * (N : ℝ) ^ (1 / 10 : ℝ) := hN N le_rfl
  have hratio : Real.sqrt (D * K) * scaleR μ l t ≤ scaleR μ r t := by
    refine le_trans (mul_le_mul_of_nonneg_right (hcN.trans ?_) hlQ.le) (hg l r hlo hlr).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNρ (by norm_num)) hc.le
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hDK : 0 ≤ D * K := mul_nonneg hD₀ hK₀
  have hbudget : D * K * scaleW μ l t ≤ scaleW μ r t := by
    have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hlQ.le) hratio 2
    rw [mul_pow, Real.sq_sqrt hDK] at h
    exact h
  let good (i : ℕ) : Prop := i * J ≤ ρ ∧
    D * K * scaleW μ ((i * J : ℕ) * (L : ℝ)) t ≤ scaleW μ r t
  have hgood : good 1 := by
    simpa only [good, one_mul] using And.intro hJρ hbudget
  have hm : 1 ≤ m := Nat.le_findGreatest (P := good) (by omega) hgood
  have hspec : good m := Nat.findGreatest_spec (P := good) (by omega) hgood
  have hs : 1 ≤ s := by
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (one_le_mul_of_one_le_of_one_le hm hJ)) (by exact_mod_cast hL)
  have hsr : s ≤ r := mul_le_mul_of_nonneg_right (by exact_mod_cast hspec.1) hLpos.le
  have hupper (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
      scaleW μ v t ≤ (v / u) * scaleW μ u t := by
    have h := pow_le_pow_left₀ (hQ v (by linarith)).le (hg u v hu huv).2 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at h
    exact h
  have hDKle : D * K ≤ r / s := by
    exact le_of_mul_le_mul_right (hspec.2.trans (hupper s r hs hsr))
      (scaleW_pos μ (zero_lt_one.trans_le hs) t)
  have hband : 2 * K * (m * J : ℕ) ≤ (ρ : ℝ) := by
    have hgain := (le_div_iff₀ (zero_lt_one.trans_le hs)).mp hDKle
    have h2K : 2 * K ≤ D * K := mul_le_mul_of_nonneg_right hD hK₀
    have hbound := (mul_le_mul_of_nonneg_right h2K (zero_le_one.trans hs)).trans hgain
    apply le_of_mul_le_mul_right _ hLpos
    dsimp only [s, r] at hbound
    rwa [mul_assoc]
  have hnextNat : (m + 1) * J ≤ ρ := by
    have hnext : (m + 1) * J ≤ 2 * (m * J) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right J (by omega)
    have h₂ : (2 : ℝ) * (m * J : ℕ) ≤ (ρ : ℝ) := by
      refine le_trans ?_ hband
      have h₂K : (2 : ℝ) ≤ 2 * K := by linarith
      exact mul_le_mul_of_nonneg_right h₂K (Nat.cast_nonneg _)
    exact hnext.trans (by exact_mod_cast h₂)
  have hnextIndex : m + 1 ≤ ρ :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < J)).trans hnextNat
  have hnot : ¬good (m + 1) := Nat.findGreatest_is_greatest (P := good)
    (show m < m + 1 by omega) hnextIndex
  have hnextW : scaleW μ r t < D * K * scaleW μ (((m + 1) * J : ℕ) * (L : ℝ)) t :=
    lt_of_not_ge (fun h => hnot ⟨hnextNat, h⟩)
  let s' := (((m + 1) * J : ℕ) * (L : ℝ))
  have hss' : s ≤ s' := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_right J (Nat.le_succ m)) hLpos.le
  have hs' : s' ≤ 2 * s := by
    dsimp only [s, s']
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (m + 1) * J ≤ 2 * (m * J) by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right J (by omega))) hLpos.le
  have hW' : scaleW μ s' t ≤ 2 * scaleW μ s t :=
    (hupper s s' hs hss').trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (zero_lt_one.trans_le hs)).mpr hs') (scaleW_pos μ (by linarith only [hs]) t).le)
  refine ⟨hm, hs, hband, hspec.2, hnextW.le.trans ?_⟩
  calc D * K * scaleW μ s' t
    _ ≤ D * K * (2 * scaleW μ s t) := mul_le_mul_of_nonneg_left hW' hDK
    _ = _ := by ring

/-- The two-sided width budget yields the bounds on total saving in e:gain. -/
theorem approach_gain_bounds (μ : PtNorm 1) (t : ℝ) {r s D K : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hD : 0 < D) (hK : 0 < K)
    (h₁ : D * K * scaleW μ s t ≤ scaleW μ r t)
    (h₂ : scaleW μ r t ≤ 2 * D * K * scaleW μ s t) :
    Real.sqrt (K / (2 * D)) * scaleR μ r t ≤ K * scaleR μ s t ∧
      K * scaleR μ s t ≤ Real.sqrt (K / D) * scaleR μ r t := by
  have hQr := (FPPLattice.Provider.scaleR_spec μ hr t).1
  have hQs := (FPPLattice.Provider.scaleR_spec μ hs t).1
  simp only [scaleW] at h₁ h₂
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hQr.le) (mul_nonneg hK.le hQs.le)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    calc K / (2 * D) * scaleR μ r t ^ 2
      _ ≤ K / (2 * D) * (2 * D * K * scaleR μ s t ^ 2) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by field_simp
  · apply (sq_le_sq₀ (mul_nonneg hK.le hQs.le) (mul_nonneg (Real.sqrt_nonneg _) hQr.le)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc K ^ 2 * scaleR μ s t ^ 2 = K / D * (D * K * scaleR μ s t ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end FPPCurvature
