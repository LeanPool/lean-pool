/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMeshChaining
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumCompactModulusScalar
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicCompactEdgeRandomConstant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicMeasurableExtension

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Headline landscape nearby modulus -/

@[expose] public section

open PathLaws ClippedAssembly
open scoped BigOperators

namespace PathLaws.DL

local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)
local notation "δ[" p "]" => (p.1 3 - p.1 2)
local notation "Center[" g "," p "]" => (g p + (p.1 0 - p.1 1)^2 / δ[p])
local notation "LévyC" => (2 * (504 * (∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) + 1))

local notation "Clipped[" K "," p "," d "]" =>
  (d ^ (1 / (p : ℝ)) *
    (Real.log (2 * ((2 : ℝ) ^ (K : ℤ)) ^ (p : ℕ) / d) / Real.log 2) ^ (1 - 1 / (p : ℝ)))
local notation "Space[" b "," ξ "]" =>
  (ite ((ξ : ℝ) = 0) 0 (ξ ^ ((1 : ℝ) / 2) * (Real.log (4 * b / ξ)) ^ ((1 : ℝ) / 2)))
local notation "Time[" τ "]" =>
  (ite ((τ : ℝ) = 0) 0 (τ ^ ((1 : ℝ) / 3) * (Real.log τ⁻¹) ^ ((2 : ℝ) / 3)))

private theorem levyC_pos : 0 < LévyC := by
  have h : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
    tsum_nonneg fun _ => by positivity
  positivity

private theorem base_mesh_eq (B : CompactModulusDyadicBox) (j : Fin 4) :
    (2 : ℝ) ^ compactEdgeBaseExponent B j = compactModulusBoxMesh B j := by
  fin_cases j <;> simp [compactEdgeBaseExponent, compactModulusBoxMesh, B.hHpow, B.hhpow]

private theorem power_cases (j : Fin 4) : compactEdgePower j = 2 ∨ compactEdgePower j = 3 := by
  by_cases hj : j.val < 2 <;> simp [compactEdgePower, hj]

-- The ratio of the substep to the full displacement absorbs its extra logarithm.
private theorem clipped_log_comparison {d r U V a c : ℝ} (hd : 0 < d) (hdr : d ≤ r)
    (hdU : d ≤ U) (hV : 2 ≤ V) (hUV : Real.log (U / r) ≤ 4 * Real.log V)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hca : c / 2 ≤ a) :
    d ^ a * (Real.log (U / d) / Real.log 2) ^ c ≤ 16 * (r ^ a * (Real.log V) ^ c) := by
  have hr := hd.trans_le hdr
  have hU := hd.trans_le hdU
  have hlog₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL := hlog₂.trans (Real.log_le_log (by norm_num) hV)
  let w := Real.log (r / d)
  have hw : 0 ≤ w := Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hdr))
  have hd_eq : d = r * Real.exp (-w) := by
    rw [show w = Real.log (r / d) from rfl, Real.exp_neg, Real.exp_log (div_pos hr hd)]
    field_simp
  have hlog : Real.log (U / d) = Real.log (U / r) + w := by
    rw [show U / d = U / r * (r / d) by field_simp,
      Real.log_mul (div_ne_zero hU.ne' hr.ne') (div_ne_zero hr.ne' hd.ne')]
  have hupper : Real.log (U / d) / Real.log 2 ≤
      16 * Real.log V * Real.exp (w / 2) := by
    have hbase : 4 * Real.log V + w ≤ 8 * Real.log V * (1 + w / 2) := by
      nlinarith [mul_nonneg (show 0 ≤ 4 * Real.log V - 2 by linarith) hw]
    have hlog₀ : 0 ≤ Real.log (U / d) :=
      Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hdU))
    calc
      _ ≤ Real.log (U / d) / (1 / 2) := div_le_div_of_nonneg_left hlog₀ (by norm_num) hlog₂
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w / 2))
          (show 0 ≤ 8 * Real.log V by linarith)
        linarith [hlog, hUV, hbase]
  have hcancel : (Real.exp (-w)) ^ a * (Real.exp (w / 2)) ^ c ≤ 1 := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hca)]
  have hcoef : (16 : ℝ) ^ c ≤ 16 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16)
      hc₁
  have hquot : 0 ≤ Real.log (U / d) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hdU))) (by linarith)
  calc
    _ ≤ d ^ a * (16 * Real.log V * Real.exp (w / 2)) ^ c :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hquot hupper hc) (by positivity)
    _ = (16 ^ c) * ((Real.exp (-w)) ^ a * (Real.exp (w / 2)) ^ c) *
        (r ^ a * (Real.log V) ^ c) := by
      rw [hd_eq, Real.mul_rpow hr.le (Real.exp_pos _).le,
        Real.mul_rpow (by linarith : 0 ≤ 16 * Real.log V) (Real.exp_pos _).le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by linarith : 0 ≤ Real.log V)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul hcoef hcancel (by positivity) (by norm_num))
      (by exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (by linarith) _))

private theorem clipped_spatial_bound (B : CompactModulusDyadicBox) (K : ℤ) {d ξ : ℝ}
    (hK : (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b)
    (hd : 0 < d) (hdξ : d ≤ ξ) (hξ : ξ ≤ 2 * B.b)
    (hdK : d ≤ 2 * ((2 : ℝ) ^ K) ^ 2) :
    Clipped[K, (2 : ℕ), d] ≤ 16 * Space[B.b, ξ] := by
  have hξ₀ := hd.trans_le hdξ
  have hb : 0 ≤ B.b := by linarith [B.hb]
  have hR := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ K) hK 2
  rw [mul_pow, Real.sq_sqrt hb] at hR
  have hV : 2 ≤ 4 * B.b / ξ := (le_div_iff₀ hξ₀).2 (by linarith)
  have hlog := Real.log_le_log
    (show 0 < 2 * ((2 : ℝ) ^ K) ^ 2 / ξ by positivity)
    (show 2 * ((2 : ℝ) ^ K) ^ 2 / ξ ≤ 8 * (4 * B.b / ξ) by
      rw [show 8 * (4 * B.b / ξ) = (32 * B.b) / ξ by ring]
      exact div_le_div_of_nonneg_right (by linarith) hξ₀.le)
  rw [Real.log_mul (by norm_num) (by positivity),
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hlog
  have hL := Real.log_le_log (by norm_num) hV
  have h := clipped_log_comparison hd hdξ hdK hV (by linarith : _ ≤ 4 * Real.log (4 * B.b / ξ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num : (1 / 2 : ℝ) / 2 ≤ 1 / 2)
  simpa only [Nat.cast_ofNat, ite_eq_right hξ₀.ne', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    h

private theorem clipped_temporal_bound (B : CompactModulusDyadicBox) (K : ℤ) {d τ : ℝ}
    (hK : (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b)
    (hd : 0 < d) (hdτ : d ≤ τ) (hτ : τ ≤ B.ε ^ 3 / B.b ^ 3)
    (hdK : d ≤ 2 * ((2 : ℝ) ^ K) ^ 3) :
    Clipped[K, (3 : ℕ), d] ≤ 16 * Time[τ] := by
  have hτ₀ := hd.trans_le hdτ
  have hb : 0 < B.b := by linarith [B.hb]
  have hε := pow_le_pow_left₀ B.hε₀.le B.hε₁ 3
  have hτb : B.b ^ 3 ≤ τ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hτ₀).2
    have h := (le_div_iff₀ (pow_pos hb 3)).1 hτ
    simpa only [mul_comm, one_pow] using h.trans hε
  have hb₃ : (8 : ℝ) ≤ B.b ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) B.hb 3
    norm_num at h
    exact h
  have hV : 2 ≤ τ⁻¹ := by linarith
  have hR := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ K) hK 3
  have hsqrt : Real.sqrt B.b ≤ B.b := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith [B.hb]))
  rw [mul_pow, show Real.sqrt B.b ^ 3 = B.b * Real.sqrt B.b by
    rw [pow_succ, Real.sq_sqrt hb.le]] at hR
  have hR' : 2 * ((2 : ℝ) ^ K) ^ 3 ≤ 128 * B.b ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hb.le]
  have hb₇ : (128 : ℝ) ≤ B.b ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) B.hb 7
    norm_num at h
    exact h
  have hU : 2 * ((2 : ℝ) ^ K) ^ 3 ≤ (τ⁻¹) ^ 3 := calc
    _ ≤ 128 * B.b ^ 2 := hR'
    _ ≤ (B.b ^ 3) ^ 3 := by
      simpa only [← pow_mul, ← pow_add] using mul_le_mul_of_nonneg_right hb₇ (sq_nonneg B.b)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hτb 3
  have hlog := Real.log_le_log (show 0 < 2 * ((2 : ℝ) ^ K) ^ 3 / τ by positivity)
    (show 2 * ((2 : ℝ) ^ K) ^ 3 / τ ≤ (τ⁻¹) ^ 4 by
      rw [pow_succ, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hU (by positivity))
  rw [Real.log_pow] at hlog
  have h := clipped_log_comparison hd hdτ hdK hV
    (by simpa using hlog : _ ≤ 4 * Real.log τ⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) (by norm_num : (2 / 3 : ℝ) / 2 ≤ 1 / 3)
  simpa only [Nat.cast_ofNat, ite_eq_right hτ₀.ne', show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] using
    h

-- All subdivision points lie in the convex coordinate rectangle.
private theorem compactModulusBox_convex (B : CompactModulusDyadicBox) :
    Convex ℝ (compactModulusBox B) := by
  rw [show compactModulusBox B = Set.Icc (compactModulusBoxOrigin B)
    (fun j => compactModulusBoxOrigin B j + compactModulusBoxWidth B j * compactModulusBoxMesh B j)
      by
      ext v
      exact forall_and]
  exact convex_Icc _ _

private theorem subdivided_axis_bound (B : CompactModulusDyadicBox)
    (F : (Fin 4 → ℝ) → ℝ) {u v : Fin 4 → ℝ} (hu : u ∈ compactModulusBox B)
    (hv : v ∈ compactModulusBox B) (i : Fin 4) (hshared : ∀ j, j ≠ i → v j = u j)
    (N : ℕ) (hN : 0 < N) (W : ℝ)
    (hstep : ∀ x y : Fin 4 → ℝ, x ∈ compactModulusBox B → y ∈ compactModulusBox B →
      (∀ j, j ≠ i → y j = x j) → |y i - x i| = |v i - u i| / N → |F x - F y| ≤ W) :
    |F u - F v| ≤ N * W := by
  let z (k : ℕ) : Fin 4 → ℝ := (1 - (k : ℝ) / N) • u + ((k : ℝ) / N) • v
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem (k : ℕ) (hk : k ≤ N) : z k ∈ compactModulusBox B := by
    have hfrac : (k : ℝ) / N ≤ 1 := (div_le_one hN₀).2 (by exact_mod_cast hk)
    exact compactModulusBox_convex B hu hv (sub_nonneg.mpr hfrac) (by positivity) (by ring)
  have hz₀ : z 0 = u := by simp [z]
  have hzN : z N = v := by simp [z, hN₀.ne']
  have h := dist_le_range_sum_of_dist_le (f := F ∘ z) N (d := fun _ => W) (by
    intro k hk
    simp only [Function.comp_apply, Real.dist_eq]
    refine hstep _ _ (hmem k hk.le) (hmem (k + 1) hk) ?_ ?_
    · intro j hj
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hshared j hj]
      ring
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [show (1 - ((k : ℝ) + 1) / N) * u i + (((k : ℝ) + 1) / N) * v i -
        ((1 - (k : ℝ) / N) * u i + ((k : ℝ) / N) * v i) = (v i - u i) / N by ring,
        abs_div, abs_of_pos hN₀])
  simpa [Function.comp_apply, Real.dist_eq, hz₀, hzN, nsmul_eq_mul] using h

local notation "Chained[" K "," x "," y "]" =>
  (∑ j : Fin 4, ite ((x j : ℝ) = y j) 0
    Clipped[K, compactEdgePower j, |y j - x j|])

-- Subdivide each axis separately, then sum the spatial and temporal estimates.
private theorem subdivided_box_bound (B : CompactModulusDyadicBox)
    (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (hscale : (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b)
    (A : ℝ) (hA : 0 ≤ A) (F : (Fin 4 → ℝ) → ℝ)
    (hchain : ∀ x y, x ∈ compactModulusBox B → y ∈ compactModulusBox B → (∀ j, |y j - x j|
      ≤ compactModulusBoxMesh B j) →
      |F x - F y| ≤ LévyC * A * Chained[K,x,y])
    {x y : Fin 4 → ℝ} (hx : x ∈ compactModulusBox B) (hy : y ∈ compactModulusBox B)
    (ξ τ : ℝ) (hξ : ξ ≤ 2 * B.b) (hτ : τ ≤ B.ε ^ 3 / B.b ^ 3)
    (hspace : ∀ i : Fin 4, i.val < 2 → |y i - x i| ≤ ξ)
    (htime : ∀ i : Fin 4, 2 ≤ i.val → |y i - x i| ≤ 2 * τ) :
    |F x - F y| ≤ (131072 * LévyC * A) * (Time[τ] + Space[B.b,ξ]) := by
  obtain ⟨z, hz₀, hz₄, hmem, hcoord, hshared, _⟩ := clipped_box_coordinate_path
    (compactModulusBoxOrigin B)
    (fun j => compactModulusBoxOrigin B j + compactModulusBoxWidth B j * compactModulusBoxMesh B j)
    x y hx hy
  let N (i : Fin 4) : ℕ := if i.val < 2 then 2 else 4096
  let W (i : Fin 4) : ℝ := if i.val < 2 then Space[B.b,ξ] else Time[τ]
  have hSpace : 0 ≤ Space[B.b,ξ] := by
    split_ifs with he
    · exact le_rfl
    · have hpos := lt_of_le_of_ne ((abs_nonneg _).trans (hspace 0 (by decide))) (Ne.symm he)
      have hlog : 0 ≤ Real.log (4 * B.b / ξ) := Real.log_nonneg
        ((le_div_iff₀ hpos).2 (by linarith [B.hb]))
      positivity
  have hTime : 0 ≤ Time[τ] := by
    split_ifs with he
    · exact le_rfl
    · have hpos : 0 < τ := by
        have h := (abs_nonneg _).trans (htime 2 (by decide))
        exact lt_of_le_of_ne (by linarith) (Ne.symm he)
      have hb : 0 < B.b := by linarith [B.hb]
      have hε := pow_le_pow_left₀ B.hε₀.le B.hε₁ 3
      have hb₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) B.hb 3
      have hτ₁ : τ ≤ 1 := hτ.trans ((div_le_one (pow_pos hb 3)).2 (by linarith))
      have hlog : 0 ≤ Real.log τ⁻¹ := Real.log_nonneg (one_le_inv₀ hpos |>.2 hτ₁)
      positivity
  have hW (i : Fin 4) : 0 ≤ W i := by
    dsimp only [W]
    exact ite_nonneg hSpace hTime
  have hsub (i : Fin 4) :
      |y i - x i| / N i ≤ compactModulusBoxMesh B i := by
    by_cases hi : i.val < 2
    · have hm := compactModulusBox_spatial_half_le_H B ((hspace i hi).trans hξ)
      have hj : i = 0 ∨ i = 1 := by omega
      rcases hj with hj | hj <;> subst i <;> simpa [N, compactModulusBoxMesh] using hm
    · have hm := compactModulusBox_time_substep_le_mesh B
        (show |y i - x i| ≤ 2 * B.ε ^ 3 / B.b ^ 3 by
          rw [mul_div_assoc]
          exact (htime i (by omega)).trans (mul_le_mul_of_nonneg_left hτ (by norm_num)))
      have hj : i = 2 ∨ i = 3 := by omega
      rcases hj with hj | hj <;> subst i <;> simpa [N, compactModulusBoxMesh] using hm
  have hN (i : Fin 4) : 0 < N i := by unfold N; split <;> decide
  have hcoef : 0 ≤ LévyC * A := mul_nonneg levyC_pos.le hA
  have haxis (i : Fin 4) :
      |F (z i.castSucc) - F (z i.succ)| ≤ (N i : ℝ) * (LévyC * A * (16 * W i)) := by
    refine subdivided_axis_bound B F (hmem _) (hmem _) i (hshared i) (N i) (hN i) _ ?_
    intro u v hu hv huv hgap
    rw [(hcoord i).1, (hcoord i).2] at hgap
    have hnear : ∀ j, |v j - u j| ≤ compactModulusBoxMesh B j := by
      intro j
      by_cases hji : j = i
      · subst j
        rw [hgap]
        exact hsub i
      · rw [huv j hji, sub_self, abs_zero, ← base_mesh_eq]
        positivity
    have hdU : |v i - u i| ≤ 2 * ((2 : ℝ) ^ K) ^ compactEdgePower i := calc
      _ ≤ compactModulusBoxMesh B i := hnear i
      _ ≤ ((2 : ℝ) ^ K) ^ compactEdgePower i := by
        rw [← base_mesh_eq, ← zpow_natCast, ← zpow_mul]
        exact zpow_le_zpow_right₀ (by norm_num) (by simpa [mul_comm] using hK i)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
    have hs := hchain u v hu hv hnear
    rw [Finset.sum_eq_single i] at hs
    · refine hs.trans (mul_le_mul_of_nonneg_left ?_ hcoef)
      by_cases heq : u i = v i
      · simp only [heq, ite_true]
        exact mul_nonneg (by norm_num) (hW i)
      · simp only [heq, ite_false]
        have hd : 0 < |v i - u i| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm heq))
        by_cases hi : i.val < 2
        · have hdξ : |v i - u i| ≤ ξ := by
            rw [hgap]
            exact (div_le_self (abs_nonneg _) (by
              simp only [N, ite_eq_left hi, Nat.cast_ofNat]
              norm_num)).trans (hspace i hi)
          simpa only [W, compactEdgePower, hi, ite_true] using
            clipped_spatial_bound B K hscale hd hdξ hξ (by simpa [compactEdgePower, hi] using hdU)
        · have hdτ : |v i - u i| ≤ τ := by
            rw [hgap]
            simp only [N, ite_eq_right hi, Nat.cast_ofNat]
            apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4096)).2
            have hdle := htime i (by omega)
            linarith [abs_nonneg (y i - x i)]
          simpa only [W, compactEdgePower, hi, ite_false] using
            clipped_temporal_bound B K hscale hd hdτ hτ (by simpa [compactEdgePower, hi] using hdU)
    · intro j _ hj
      simp [huv j hj]
    · simp
  have htri := (dist_triangle4 (F (z 0)) (F (z 1)) (F (z 2)) (F (z 4))).trans
    (add_le_add_right (dist_triangle (F (z 2)) (F (z 3)) (F (z 4))) _)
  rw [← hz₀, ← hz₄]
  simp only [Real.dist_eq] at htri
  have hsum := add_le_add (add_le_add (haxis 0) (haxis 1)) (add_le_add (haxis 2) (haxis 3))
  change |F (z 0) - F (z 1)| + |F (z 1) - F (z 2)| +
    (|F (z 2) - F (z 3)| + |F (z 3) - F (z 4)|) ≤ (2 * (LévyC * A * (16 * Space[B.b,ξ])) +
    2 * (LévyC * A * (16 * Space[B.b,ξ]))) +
    (4096 * (LévyC * A * (16 * Time[τ])) + 4096 * (LévyC * A * (16 * Time[τ]))) at hsum
  have hpad := mul_nonneg hcoef hSpace
  refine htri.trans (hsum.trans ?_)
  nlinarith only [hpad]

local notation "Y" => {v : Fin 4 → ℝ // 0 < v 3}

-- The positive-duration chart lets the chaining theorem read the centered field.
private theorem exists_centered_chart (B : CompactModulusDyadicBox) (g : Field) :
    ∃ F : (Fin 4 → ℝ) → ℝ, Continuous F ∧
      ∀ v : Y, B.d₀ ≤ v.val 3 → F v.val = Center[g,strictTimeDurationHomeomorph.symm v] := by
  have hd₀ : 0 < B.d₀ := (half_pos B.hε₀).trans_le B.hd₀.1
  let w (v : Fin 4 → ℝ) : Y :=
    ⟨![v 0, v 1, v 2, max B.d₀ (v 3)], hd₀.trans_le (le_max_left _ _)⟩
  have hw : Continuous w := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply (0 : Fin 4)
    · exact continuous_apply (1 : Fin 4)
    · exact continuous_apply (2 : Fin 4)
    · exact continuous_const.max (continuous_apply (3 : Fin 4))
  let F (v : Fin 4 → ℝ) :=
    g (strictTimeDurationHomeomorph.symm (w v)) + (v 0 - v 1) ^ 2 / max B.d₀ (v 3)
  refine ⟨F, ?_, ?_⟩
  · have hf := g.continuous.comp (strictTimeDurationHomeomorph.symm.continuous.comp hw)
    have hden : Continuous (fun v : Fin 4 → ℝ => max B.d₀ (v 3)) :=
      continuous_const.max (continuous_apply _)
    exact hf.add (((continuous_apply (0 : Fin 4)).sub (continuous_apply (1 : Fin 4))).pow 2 |>.div
      hden
      fun v => (hd₀.trans_le (le_max_left _ (v 3))).ne')
  · intro v hv
    have hfixed : w v.val = v := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [w, max_eq_right hv]
    dsimp only [F]
    rw [hfixed, max_eq_right hv]
    simp [strictTimeDurationHomeomorph]

private theorem duration_chart_mem (B : CompactModulusDyadicBox) (p : X)
    (hp : ∀ j, |p.val j| ≤ B.b) (hd : B.ε ≤ δ[p]) :
    (strictTimeDurationHomeomorph p).val ∈ compactModulusBox B := by
  refine compactModulusBox_contains_target B (abs_le.mp (hp 0)).1 (abs_le.mp (hp 0)).2
    (abs_le.mp (hp 1)).1 (abs_le.mp (hp 1)).2
    (abs_le.mp (hp 2)).1 (abs_le.mp (hp 2)).2 hd ?_
  change δ[p] ≤ 2 * B.b
  linarith [(abs_le.mp (hp 3)).2, (abs_le.mp (hp 2)).1]

private theorem centered_chart_edge_readout (g : Field) (f : DyadicLandscape)
    (hAgree : ∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val I.val.2.val I.property g =
        f I)
    (v : Y) (I : DyadicInterval) (hstart : I.val.1.val = v.val 2)
    (hend : I.val.2.val = v.val 2 + v.val 3) :
    dyadicStationary f I (v.val 0, v.val 1) = Center[g,strictTimeDurationHomeomorph.symm v] := by
  have hp : continuumMetricPoint (v.val 0) (v.val 1) I.val.1.val I.val.2.val I.property =
      strictTimeDurationHomeomorph.symm v := by
    apply Subtype.ext
    change ![v.val 0, v.val 1, I.val.1.val, I.val.2.val] = ![v.val 0, v.val 1, v.val 2,
        v.val 2 + v.val 3]
    rw [hstart, hend]
  have hv := congrArg (fun S : C(ℝ × ℝ, ℝ) => S (v.val 0, v.val 1)) (hAgree I)
  change g (continuumMetricPoint (v.val 0) (v.val 1) I.val.1.val I.val.2.val I.property) = _ at hv
  rw [hp] at hv
  rw [dyadicStationary, add_apply, ← hv]
  simp [strictTimeDurationHomeomorph, hstart, hend]

local notation "EdgeWeight[" B "," K "," i "," n "," j "," A "]" =>
  (A * (compactEdgeMesh B K i j n) ^
    (ite (Fin.val j < 2) ((1 : ℝ) / 2) ((1 : ℝ) / 3)) *
      ((n : ℝ) + 1) ^ (1 / (ite (Fin.val j < 2) (2 : ℝ) ((3 : ℝ) / 2))))

-- Match the clipped theorem's grid numerators and weights to the compact edge family.
private theorem compact_edge_chaining (B : CompactModulusDyadicBox) (K : ℤ)
    (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
    (A : ℝ) (hA : 0 ≤ A) (F : (Fin 4 → ℝ) → ℝ) (hF : Continuous F)
    (he : ∀ i n (e : compactEdgeFamily B K i n),
      |F (compactEdgeUpperVertex B K i n e) - F (compactEdgeLowerVertex B K i n e)| ≤
        EdgeWeight[B,K,i,n,e.val.1,A])
    (x y : Fin 4 → ℝ) (hx : x ∈ compactModulusBox B) (hy : y ∈ compactModulusBox B)
    (hnear : ∀ j, |y j - x j| ≤ compactModulusBoxMesh B j) :
    |F x - F y| ≤ LévyC * A * Chained[K,x,y] := by
  have hmem (v : Fin 4 → ℝ) (hv : v ∈ compactModulusBox B) (j : Fin 4) :
      compactModulusBoxOrigin B j ≤ v j ∧
        v j - compactModulusBoxOrigin B j ≤
          (compactModulusBoxWidth B j : ℝ) * (2 : ℝ) ^ compactEdgeBaseExponent B j := by
    rw [base_mesh_eq]
    exact ⟨(hv j).1, sub_le_iff_le_add'.2 (hv j).2⟩
  refine clipped_mesh_uniform_two_point (compactModulusBoxOrigin B) x y
    (compactEdgeBaseExponent B) (compactModulusBoxWidth B) compactEdgePower K A F
    power_cases hK (hmem x hx) (hmem y hy) (by simpa only [base_mesh_eq] using hnear)
    hA hF.continuousOn ?_
  have hrate (i j : Fin 4) :
      (if j = i then 1 else 2) * compactEdgePower j = compactEdgeRate i j := by
    by_cases hj : j = i <;> simp [compactEdgeRate, hj]
  intro i n j
  have hwidth : (fun l => compactModulusBoxWidth B l *
      2 ^ clippedSubdivisionExponent (((compactEdgePower l : ℤ) * K - compactEdgeBaseExponent B
        l).toNat)
        ((if l = i then 1 else 2) * compactEdgePower l) n) = compactEdgeGridWidth B K i n := by
    funext l
    rw [hrate]
    rfl
  rw [hwidth]
  intro v hv
  simp only [hrate]
  let e : compactEdgeFamily B K i n := ⟨(j, v), hv⟩
  let D (l : Fin 4) := clippedSubdivisionExponent (compactEdgeOffset B K l) (compactEdgeRate i l) n
  have hmesh (l : Fin 4) :
      (2 : ℝ) ^ compactEdgeBaseExponent B l / 2 ^ D l = compactEdgeMesh B K i l n := by
    rw [base_mesh_eq, compactEdgeMesh_eq_subdivision B K i l n (hK l)]
  have hlo : (fun l => compactModulusBoxOrigin B l +
      (2 : ℝ) ^ compactEdgeBaseExponent B l * (v l : ℕ) / 2 ^ D l) =
      compactEdgeLowerVertex B K i n e := by
    funext l
    rw [compactEdgeLowerVertex, mul_comm, mul_div_assoc, hmesh]
  have hhi : (fun l => compactModulusBoxOrigin B l + (2 : ℝ) ^ compactEdgeBaseExponent B l *
      (anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) l : ℝ) / 2 ^ D l) =
      compactEdgeUpperVertex B K i n e := by
    funext l
    have hl := congrFun hlo l
    rw [compactEdgeUpperVertex, ← hl]
    by_cases hj : l = j
    · subst l
      simp only [anisotropicReplaceCoordinate, e, ite_true, Nat.cast_add, Nat.cast_one]
      change _ = _ + compactEdgeMesh B K i j n
      rw [← hmesh j]
      ring
    · simp only [anisotropicReplaceCoordinate, e, hj, ite_false, add_zero]
  change |F (fun l => compactModulusBoxOrigin B l + (2 : ℝ) ^ compactEdgeBaseExponent B l *
      (anisotropicReplaceCoordinate (fun t => (v t : ℕ)) j ((v j : ℕ) + 1) l : ℝ) / 2 ^ D l) -
    F (fun l => compactModulusBoxOrigin B l +
      (2 : ℝ) ^ compactEdgeBaseExponent B l * (v l : ℕ) / 2 ^ D l)| ≤
    A * ((2 : ℝ) ^ compactEdgeBaseExponent B j / 2 ^ D j) ^
    (1 / (compactEdgePower j : ℝ)) * ((n : ℝ) + 1) ^ (1 - 1 / (compactEdgePower j : ℝ))
  rw [hhi, hlo, hmesh]
  have h : _ ≤ EdgeWeight[B,K,i,n,j,A] := he i n e
  by_cases hj : j.val < 2
  · simpa only [compactEdgePower, hj, ite_true, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_one] using h
  · simpa only [compactEdgePower, hj, ite_false, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] using h

/-- The continuous chaining step of DOV `P:mod-land` and the nearby-pair
bound `E:Ku1`, using `compactEdgeSlab_endpoints` from
`DL-PROVE-HL-EDGE-READOUT` to identify the dyadic slab evaluations. -/
theorem continuum_modulus_nearby_of_edges_of_deps
    (h_compactEdgeSlab_endpoints :
      ∀ (B : CompactModulusDyadicBox) (K : ℤ)
        (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K)
        (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n) (upper : Bool),
      let p := if upper then compactEdgeUpperVertex B K i n e
        else compactEdgeLowerVertex B K i n e
      let I := compactEdgeSlab B K hK i n e upper
      I.val.1.val = p 2 ∧ I.val.2.val = p 2 + p 3) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (B : CompactModulusDyadicBox) (K : ℤ)
        (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b →
      ∀ (f : DyadicLandscape) (g : Field), (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property (g) = (f) I) →
      ∀ (A : ℝ), 0 ≤ A → (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤
      (A) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^
          (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) →
      ∀ (n : ℕ), B.ε = ((2 : ℝ) ^ (n + 1))⁻¹ →
      ∀ p q : X, (∀ i, |p.val i| ≤ B.b) → (∀ i, |q.val i| ≤ B.b) →
        B.ε ≤ δ[p] → B.ε ≤ δ[q] →
        0 < ‖p.val - q.val‖ → ‖p.val - q.val‖ ≤ B.ε ^ 3 / B.b ^ 3 →
        |Center[g,p] - Center[g,q]| ≤
          (M * A) * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC, hscalar⟩ := compact_modulus_scalar_to_zeroDecay
  refine ⟨131072 * LévyC * C, by have := levyC_pos; positivity, ?_⟩
  intro B K hK hscale f g hAgree A hA hEdges n hε p q hp hq hpδ hqδ hδ hclose
  obtain ⟨F, hF, hcenter⟩ := exists_centered_chart B g
  have hd₀ : 0 < B.d₀ := (half_pos B.hε₀).trans_le B.hd₀.1
  -- Identify the actual dyadic edge values on the continuous extension.
  have hEdge (i : Fin 4) (m : ℕ) (e : compactEdgeFamily B K i m) :
      |F (compactEdgeUpperVertex B K i m e) - F (compactEdgeLowerVertex B K i m e)| ≤
        EdgeWeight[B,K,i,m,e.val.1,A] := by
    have hread (upper : Bool) :
        let v := if upper then compactEdgeUpperVertex B K i m e
          else compactEdgeLowerVertex B K i m e
        F v = dyadicStationary f (compactEdgeSlab B K hK i m e upper) (v 0, v 1) := by
      let v := if upper then compactEdgeUpperVertex B K i m e
        else compactEdgeLowerVertex B K i m e
      have hv : v ∈ compactModulusBox B := by
        obtain ⟨hl, hu⟩ := compactEdgeVertices_mem B K hK i m e
        cases upper
        · exact hl
        · exact hu
      have hd := (compactModulusBox_spatial_duration_bounds B hv).2.2
      let v' : Y := ⟨v, hd₀.trans_le hd⟩
      have ⟨ht, hs⟩ := h_compactEdgeSlab_endpoints B K hK i m e upper
      exact (hcenter v' hd).trans (centered_chart_edge_readout g f hAgree v' _ ht hs).symm
    have hu := hread true
    have hl := hread false
    simp only [ite_true, Bool.false_eq_true, ite_false] at hu hl
    rw [hu, hl, abs_sub_comm]
    exact hEdges i m e
  have hchain := compact_edge_chaining B K hK A hA F hF hEdge
  -- Use the rectangular enlargement in duration coordinates and the endpoint distances.
  let x := (strictTimeDurationHomeomorph p).val
  let y := (strictTimeDurationHomeomorph q).val
  have hx : x ∈ compactModulusBox B := duration_chart_mem B p hp hpδ
  have hy : y ∈ compactModulusBox B := duration_chart_mem B q hq hqδ
  let ξ := max |p.val 0 - q.val 0| |p.val 1 - q.val 1|
  let τ := compactModulusChartTau x y
  have hτ_eq : τ = max |p.val 2 - q.val 2| |p.val 3 - q.val 3| := by
    simp [τ, x, y, compactModulusChartTau, strictTimeDurationHomeomorph]
  have hcoord (i : Fin 4) : |p.val i - q.val i| ≤ ‖p.val - q.val‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (p.val - q.val) i
  have hξδ : ξ ≤ ‖p.val - q.val‖ := max_le (hcoord 0) (hcoord 1)
  have hτδ : τ ≤ ‖p.val - q.val‖ := by rw [hτ_eq]; exact max_le (hcoord 2) (hcoord 3)
  have hξ₀ : 0 ≤ ξ := (abs_nonneg _).trans (le_max_left _ _)
  have hτ₀ : 0 ≤ τ := (abs_nonneg _).trans (le_max_left _ _)
  have hspace (i : Fin 4) (hi : i.val < 2) : |y i - x i| ≤ ξ := by
    have hj : i = 0 ∨ i = 1 := by omega
    rcases hj with rfl | rfl
    · rw [show |y 0 - x 0| = |p.val 0 - q.val 0| from abs_sub_comm _ _]
      exact le_max_left _ _
    · rw [show |y 1 - x 1| = |p.val 1 - q.val 1| from abs_sub_comm _ _]
      exact le_max_right _ _
  have htime (i : Fin 4) (hi : 2 ≤ i.val) : |y i - x i| ≤ 2 * τ := by
    have hj : i = 2 ∨ i = 3 := by omega
    rw [hτ_eq]
    rcases hj with rfl | rfl
    · rw [show |y 2 - x 2| = |p.val 2 - q.val 2| from abs_sub_comm _ _]
      linarith [le_max_left |p.val 2 - q.val 2| |p.val 3 - q.val 3|, abs_nonneg (p.val 2 - q.val 2)]
    · rw [show y 3 - x 3 = (p.val 2 - q.val 2) - (p.val 3 - q.val 3) by
        change (q.val 3 - q.val 2) - (p.val 3 - p.val 2) = _
        ring]
      have htri := abs_sub_le (p.val 2 - q.val 2) 0 (p.val 3 - q.val 3)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith [le_max_left |p.val 2 - q.val 2| |p.val 3 - q.val 3|,
        le_max_right |p.val 2 - q.val 2| |p.val 3 - q.val 3|]
  have hξbox : ξ ≤ 2 * B.b := by
    have hdist (i : Fin 4) : |p.val i - q.val i| ≤ 2 * B.b := by
      have ht := abs_sub_le (p.val i) 0 (q.val i)
      simp only [sub_zero, zero_sub, abs_neg] at ht
      linarith [hp i, hq i]
    exact max_le (hdist 0) (hdist 1)
  have hmod := subdivided_box_bound B K hK hscale A hA F hchain hx hy ξ τ hξbox
    (hτδ.trans hclose) hspace htime
  -- Apply the scalar comparison at the same dyadic cutoff and with the same edge witness.
  have hεcube : B.ε ^ 3 = (2 : ℝ) ^ (-(3 * ((n + 1 : ℕ) : ℝ))) := by
    rw [hε, inv_pow ((2 : ℝ) ^ (n + 1)) 3, ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hs := hscalar B.b (n + 1) ‖p.val - q.val‖ ξ τ B.hb (by omega) hδ
    (by rwa [hεcube] at hclose) hξ₀ (by linarith) hτ₀ (by linarith)
  have hvp := hcenter (strictTimeDurationHomeomorph p)
    ((compactModulusBox_spatial_duration_bounds B hx).2.2)
  have hvq := hcenter (strictTimeDurationHomeomorph q)
    ((compactModulusBox_spatial_duration_bounds B hy).2.2)
  rw [strictTimeDurationHomeomorph.symm_apply_apply] at hvp hvq
  change F x = _ at hvp
  change F y = _ at hvq
  calc
    _ = |F x - F y| := by rw [hvp, hvq]
    _ ≤ _ := hmod
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by have := levyC_pos; positivity)).trans_eq (by ring)

end PathLaws.DL
