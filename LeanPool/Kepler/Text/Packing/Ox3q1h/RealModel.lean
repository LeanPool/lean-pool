/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.Ox3q1h.MergedIneqs

/-!
# Kepler.Text.Packing.Ox3q1h.RealModel

Completes `IXPOTPA_MERGED`, `TXQTPVC_MERGED`, `TEWNSCJ_MERGED`, real
cell-cluster model assembly (`cc_real_model_data`), `CELL_CLUSTER_ESTIMATE_PROPS`,
and the Flyspeck `OXLZLEZ` cell-cluster inequality capstone.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p25_arctan_taylor_mono {P P' : ℝ → ℝ} (h0 : P 0 = 0)
    (hderiv : ∀ u, HasDerivAt P (P' u) u) (t : ℝ) (ht : 0 ≤ t)
    (hsign : ∀ u, 0 ≤ u → 0 ≤ 1 / (1 + u ^ 2) - P' u) : P t ≤ Real.arctan t := by
  let g : ℝ → ℝ := fun u => Real.arctan u - P u
  have hg : ∀ u, HasDerivAt g (1 / (1 + u ^ 2) - P' u) u :=
    fun u => (Real.hasDerivAt_arctan u).sub (hderiv u)
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ => (hg u).continuousAt.continuousWithinAt)
    (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hg u).deriv]; exact hsign u (interior_subset hu))
  have hle : g 0 ≤ g t := hmono (le_refl 0) ht ht
  simp only [g, Real.arctan_zero, h0, sub_self] at hle; linarith

private theorem p25_arctan_taylor_anti {P P' : ℝ → ℝ} (h0 : P 0 = 0)
    (hderiv : ∀ u, HasDerivAt P (P' u) u) (t : ℝ) (ht : 0 ≤ t)
    (hsign : ∀ u, 0 ≤ u → 1 / (1 + u ^ 2) - P' u ≤ 0) : Real.arctan t ≤ P t := by
  let g : ℝ → ℝ := fun u => P u - Real.arctan u
  have hg : ∀ u, HasDerivAt g (P' u - 1 / (1 + u ^ 2)) u :=
    fun u => (hderiv u).sub (Real.hasDerivAt_arctan u)
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ => (hg u).continuousAt.continuousWithinAt)
    (fun u _ => (hg u).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hg u).deriv]; linarith [hsign u (interior_subset hu)])
  have hle : g 0 ≤ g t := hmono (le_refl 0) ht ht
  simp only [g, Real.arctan_zero, h0, sub_self] at hle; linarith

theorem c2089 : Real.arctan (Real.sqrt 3.07) < Real.pi - 2.089 := by
  have hcomp := Real.arctan_inv_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3.07)
  have hlow : ∀ t : ℝ, 0 ≤ t →
      t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ Real.arctan t :=
    p25_arctan_taylor_mono (by norm_num) (fun u => by
      have hd : ∀ n : ℕ, HasDerivAt (fun v : ℝ => v ^ (n + 1) / (n + 1 : ℝ)) (u ^ n) u := fun n =>
        by
        have := ((hasDerivAt_id u).pow (n + 1)).div_const ((n : ℝ) + 1)
        simpa [mul_div_cancel_left₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)] using this
      convert (((((hasDerivAt_id u).sub (hd 2)).add (hd 4)).sub (hd 6)).add (hd 8)).sub (hd 10)
        using 1; ext t; norm_num)
      (hsign := fun u _ => by
        rw [show 1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) =
          u ^ 12 / (1 + u ^ 2) by field_simp; ring]; positivity)
  have h1 := hlow (Real.sqrt 3.07)⁻¹ (by positivity)
  have hz2 : (Real.sqrt 3.07)⁻¹ ^ 2 = 100 / 307 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfact : (Real.sqrt 3.07)⁻¹ - (Real.sqrt 3.07)⁻¹ ^ 3 / 3 + (Real.sqrt 3.07)⁻¹ ^ 5 / 5 -
      (Real.sqrt 3.07)⁻¹ ^ 7 / 7 + (Real.sqrt 3.07)⁻¹ ^ 9 / 9 - (Real.sqrt 3.07)⁻¹ ^ 11 / 11 =
      (Real.sqrt 3.07)⁻¹ * (1 - ((Real.sqrt 3.07)⁻¹ ^ 2) / 3 + ((Real.sqrt 3.07)⁻¹ ^ 2) ^ 2 / 5 -
        ((Real.sqrt 3.07)⁻¹ ^ 2) ^ 3 / 7 + ((Real.sqrt 3.07)⁻¹ ^ 2) ^ 4 / 9 -
        ((Real.sqrt 3.07)⁻¹ ^ 2) ^ 5 / 11) := by ring
  rw [hfact, hz2] at h1
  have hzge : (190 / 333 : ℝ) ≤ (Real.sqrt 3.07)⁻¹ := by
    rw [show (190 / 333 : ℝ) = (333 / 190)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (by positivity)).2 (Real.sqrt_le_iff.mpr ⟨by norm_num, by
      norm_num⟩)
  have hL0 : (190 : ℝ) * 9086 / (333 * 10000) ≤ Real.arctan (Real.sqrt 3.07)⁻¹ := by nlinarith
  linarith [Real.pi_gt_d6]

theorem c1946 : Real.pi - 1.946 < Real.arctan (Real.sqrt 6.45) := by
  have hcomp := Real.arctan_inv_of_pos (by positivity : (0 : ℝ) < Real.sqrt 6.45)
  have hupp : ∀ t : ℝ, 0 ≤ t →
      Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 :=
    p25_arctan_taylor_anti (by norm_num) (fun u => by
      have hd : ∀ n : ℕ, HasDerivAt (fun v : ℝ => v ^ (n + 1) / (n + 1 : ℝ)) (u ^ n) u := fun n =>
        by
        have := ((hasDerivAt_id u).pow (n + 1)).div_const ((n : ℝ) + 1)
        simpa [mul_div_cancel_left₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)] using this
      convert ((((hasDerivAt_id u).sub (hd 2)).add (hd 4)).sub (hd 6)).add (hd 8)
        using 1; ext t; norm_num)
      (hsign := fun u _ => by
        rw [show 1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) =
          -(u ^ 10 / (1 + u ^ 2)) by field_simp; ring]
        exact neg_nonpos.mpr (by positivity))
  have h1 := hupp (Real.sqrt 6.45)⁻¹ (by positivity)
  have hz2 : (Real.sqrt 6.45)⁻¹ ^ 2 = 20 / 129 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfact : (Real.sqrt 6.45)⁻¹ - (Real.sqrt 6.45)⁻¹ ^ 3 / 3 + (Real.sqrt 6.45)⁻¹ ^ 5 / 5 -
      (Real.sqrt 6.45)⁻¹ ^ 7 / 7 + (Real.sqrt 6.45)⁻¹ ^ 9 / 9 =
      (Real.sqrt 6.45)⁻¹ * (1 - ((Real.sqrt 6.45)⁻¹ ^ 2) / 3 + ((Real.sqrt 6.45)⁻¹ ^ 2) ^ 2 / 5 -
        ((Real.sqrt 6.45)⁻¹ ^ 2) ^ 3 / 7 + ((Real.sqrt 6.45)⁻¹ ^ 2) ^ 4 / 9) := by ring
  rw [hfact, hz2] at h1
  have hzle : (Real.sqrt 6.45)⁻¹ ≤ 1969 / 5000 := by
    rw [show (1969 / 5000 : ℝ) = (5000 / 1969)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by positivity) (by norm_num)).2 (Real.le_sqrt_of_sq_le (by norm_num))
  have hL0 : Real.arctan (Real.sqrt 6.45)⁻¹ ≤ (1969 : ℝ) * 95266 / (5000 * 100000) := by nlinarith
  linarith [Real.pi_lt_d4]

private theorem p25_gamma23Full8X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus) :
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun + gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  change gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y2 * y2) (y6 * y6) +
      gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5) +
      (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
        (dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) +
          dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2)) * 0.008 = _
  rw [mi_gamma3_x_gamma3f 0 0 0 y1 y2 y6 hy1.1 hb2 hb2' hb6 hb6',
    mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5']
  unfold dihY; rw [hsq2]

/-- HOL `IXPOTPA`: merged 4-cell dihedral and `gamma4f` inequality on critical-edge clusters. -/
theorem IXPOTPA_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : packNonlinearNonOx3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : Real.sqrt 8 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : etaAtEdgeLengths y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : etaAtEdgeLengths y1 y3 y5 ^ 2 ≤
      1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  have hy1pos : 0 < y1 := by linarith [hcey.1, mi_hminus_prop.1]
  have hd4neg : delta4Y y1 y2 y3 y4 y5 y6 < 0 :=
    mi_dih_gt_pi2 (x1 := y1 * y1) (by positivity) hd
      (by have hdi2' : 1.946 ≤ dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
        hdi2
          linarith [Real.pi_lt_d4])
  have h307 : (3.07 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 <
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 := by
    have h := (mi_lindihpi_lt_y (a := Real.sqrt 3.07) hy1pos (by positivity) hd hd4neg).mp
      (by linarith [c2089])
    rwa [Real.sq_sqrt (by norm_num)] at h
  have h645 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
      (6.45 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
    have h := (mi_lindihpi_gt_y (a := Real.sqrt 6.45) hy1pos (by positivity) hd hd4neg).mp
      (by linarith [c1946])
    rwa [Real.sq_sqrt (by norm_num)] at h
  rcases proj_bank_IXPOTPA hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2' hb3 hb3' hb4
      (by linarith) hb5 hb5' hb6 hb6' with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3' hb5 hb5' hb6 hb6'] at h7
    linarith

/-- HOL `TXQTPVC`: merged nonlinear bound for 4-cells with `rad2Y ≥ 2` and `y4 ≥ √8`. -/
theorem TXQTPVC_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : packNonlinearNonOx3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : etaAtEdgeLengths y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : etaAtEdgeLengths y1 y3 y5 ^ 2 ≤
      1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  rcases le_or_gt (Real.sqrt 8) y4 with hge | hsub
  · exact IXPOTPA_MERGED y1 y2 y3 y4 y5 y6 hnl hcey hb2 hb2' hb3 hb3' hge hb4' hb5 hb5' hb6 hb6'
      hd hdi1 hdi2 he1 he2
  · have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := hrad
    rcases proj_bank_TXQTPVC hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2' hb3 hb3' hb4 hsub.le
        hb5 hb5' hb6 hb6' with h1 | h2 | h3 | h4 | h5 | h6
    · have hgamma := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
        hb5 hb5' hb6 hb6'
      rw [hgamma] at h1
      linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith

/-- HOL `TEWNSCJ`: merged nonlinear bound for 4-cells with `rad2Y ≥ 2` and `y4 ≤ √8`. -/
theorem TEWNSCJ_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : packNonlinearNonOx3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (he1 : etaAtEdgeLengths y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : etaAtEdgeLengths y1 y3 y5 ^ 2 ≤
      1.34 ^ 2) :
    spine5CoefficientA + spine5CoefficientB * dihY y1 y2 y3 y4 y5 y6 ≤
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
        gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 -
            (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
              dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := hrad
  rcases proj_bank_TEWNSCJ hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2' hb3 hb3' hb4 hb4'
      hb5 hb5' hb6 hb6' with h1 | h2 | h3 | h4
  · rw [p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3' hb5 hb5' hb6 hb6'] at h1
    change aSpine5 + bSpine5 * _ ≤ _; linarith
  · linarith
  · linarith
  · linarith

private theorem p25w3_exists_combo_of_mem_affineSpan3 {a b c z : V3}
    (hz : z ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ d1 d2 : ℝ, z = a + d1 • (b - a) + d2 • (c - a) := by
  have h1 : z -ᵥ a ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, b, c} : Set V3))] at h1
  have hle : Submodule.span ℝ ((· -ᵥ a) '' ({a, b, c} : Set V3)) ≤
      Submodule.span ℝ ({b - a, c - a} : Set V3) := Submodule.span_le.mpr <| by
    rintro _ ⟨z', hz'set, rfl⟩
    rcases (by simpa using hz'set : z' = a ∨ z' = b ∨ z' = c) with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp (hle h1)
  exact ⟨d1, d2, by rw [show z = a + (z - a) by abel, ← vsub_eq_sub, ← hd]; abel⟩

private theorem p25w3_azim_eq_0_or_pi_of_coplanar {x u v w : V3}
    (hncv : ¬ Collinear3 x u v) (hncw : ¬ Collinear3 x u w)
    (hcop : Coplanar ({x, u, v, w} : Set V3)) :
    azim x u w v = 0 ∨ azim x u w v = Real.pi := by
  have hux : u ≠ x := fun he => hncw (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u - x) (sub_ne_zero.mpr hux)
  have hax : (u - x : V3) = dist u x • f3 := by rw [dist_eq_norm]; exact halign
  have hzwne : zOf f1 f2 (w - x) ≠ 0 := (zOf_ne_zero_iff hon hax hux w).mpr hncw
  obtain ⟨ψ, rb, ra, _, hra, hzwrep, hzvrep⟩ := azim_frame_spec hncw hncv hon hax hux
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, zOf f1 f2 (v - x) = ((μ : ℝ) : ℂ) * zOf f1 f2 (w - x) := by
    obtain ⟨a, b, c, hsub⟩ := hcop
    obtain ⟨ξ1, ξ2, hξ⟩ := p25w3_exists_combo_of_mem_affineSpan3 (z := x) (hsub (by simp))
    obtain ⟨β1, β2, hβ⟩ := p25w3_exists_combo_of_mem_affineSpan3 (z := u) (hsub (by simp))
    obtain ⟨α1, α2, hα⟩ := p25w3_exists_combo_of_mem_affineSpan3 (z := v) (hsub (by simp))
    obtain ⟨γ1, γ2, hγ⟩ := p25w3_exists_combo_of_mem_affineSpan3 (z := w) (hsub (by simp))
    have hzlin : ∀ p q : V3, ∀ d1 d2 : ℝ, p - q = d1 • (b - a) + d2 • (c - a) →
        zOf f1 f2 (p - q) = (d1 : ℂ) * zOf f1 f2 (b - a) + (d2 : ℂ) * zOf f1 f2 (c - a) :=
      fun _ _ _ _ hd => by rw [hd, zOf_add, zOf_smul, zOf_smul]
    have hzc := hzlin v x (α1 - ξ1) (α2 - ξ2) (by rw [hα, hξ]; module)
    have hzd := hzlin w x (γ1 - ξ1) (γ2 - ξ2) (by rw [hγ, hξ]; module)
    have hzu0 := hzlin u x (β1 - ξ1) (β2 - ξ2) (by rw [hβ, hξ]; module)
    have hf3z : zOf f1 f2 f3 = 0 := by
      obtain ⟨-, -, -, -, h13, h23, -⟩ := hon
      unfold zOf; rw [dotProduct_comm f3 f1, dotProduct_comm f3 f2, h13, h23]; norm_num
    rw [hax, zOf_smul, hf3z, mul_zero] at hzu0
    have hne2 : β1 - ξ1 ≠ 0 ∨ β2 - ξ2 ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply hux
      rw [hβ, hξ, show β1 = ξ1 by linarith, show β2 = ξ2 by linarith]
    set P := zOf f1 f2 (b - a); set Q := zOf f1 f2 (c - a)
    by_cases hβ1 : β1 - ξ1 = 0
    · have hβ2 : β2 - ξ2 ≠ 0 := hne2.resolve_left (not_not.mpr hβ1)
      have hQ : Q = 0 := (mul_eq_zero.mp (by simpa [hβ1] using hzu0.symm)).resolve_left (by
        exact_mod_cast hβ2)
      have hγ1 : γ1 - ξ1 ≠ 0 := fun h0 => hzwne (by simp [hzd, h0, hQ])
      refine ⟨(α1 - ξ1) / (γ1 - ξ1), ?_⟩
      rw [hzc, hzd, hQ]; push_cast
      have hγ1c : (γ1 : ℂ) - (ξ1 : ℂ) ≠ 0 := by exact_mod_cast hγ1
      field_simp [hγ1c]; ring
    · have hβ1' : ((β1 - ξ1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ1
      have hβ1c : (β1 : ℂ) - (ξ1 : ℂ) ≠ 0 := by exact_mod_cast hβ1
      have hP : P = (-((β2 - ξ2) / (β1 - ξ1) : ℝ) : ℂ) * Q := by
        apply mul_left_cancel₀ hβ1'
        push_cast at hzu0 ⊢; field_simp [hβ1c]; linear_combination hzu0.symm
      have hzvQ : zOf f1 f2 (v - x) = ((α2 - ξ2 - (α1 - ξ1) * (β2 - ξ2) / (β1 - ξ1) : ℝ) : ℂ) * Q :=
        by
        rw [hzc, hP]; push_cast; ring
      have hzwQ : zOf f1 f2 (w - x) = ((γ2 - ξ2 - (γ1 - ξ1) * (β2 - ξ2) / (β1 - ξ1) : ℝ) : ℂ) * Q :=
        by
        rw [hzd, hP]; push_cast; ring
      have hκ : γ2 - ξ2 - (γ1 - ξ1) * (β2 - ξ2) / (β1 - ξ1) ≠ 0 := fun h0 => hzwne (by simp [hzwQ,
        h0])
      refine ⟨(α2 - ξ2 - (α1 - ξ1) * (β2 - ξ2) / (β1 - ξ1)) /
          (γ2 - ξ2 - (γ1 - ξ1) * (β2 - ξ2) / (β1 - ξ1)), ?_⟩
      rw [hzvQ, hzwQ, ← mul_assoc]; congr 1; exact_mod_cast (div_mul_cancel₀ _ hκ).symm
  have hkey : (ra : ℂ) * Complex.exp ((azim x u w v : ℂ) * Complex.I) = ((μ * rb : ℝ) : ℂ) := by
    have h1 := hzvrep.symm.trans (hμ.trans (by rw [hzwrep]))
    rw [show ((ψ + azim x u w v : ℝ) : ℂ) * Complex.I = (ψ : ℂ) * Complex.I + (azim x u w v : ℂ) *
      Complex.I
      by push_cast; ring, Complex.exp_add] at h1
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((ψ : ℂ) * Complex.I))
    push_cast; linear_combination h1
  have hsin : Real.sin (azim x u w v) = 0 := by
    have h := congrArg Complex.im hkey
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      add_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hra.ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi := Real.pi_pos
  have hn0 : (0 : ℤ) ≤ n := by_contra fun hcon => by
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    linarith [azim_nonneg x u w v, show azim x u w v < 0 by rw [← hn]; nlinarith]
  have hn2 : n < 2 := by_contra fun hcon => by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith [azim_lt_two_pi x u w v, show 2 * Real.pi ≤ azim x u w v by rw [← hn]; nlinarith]
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact Or.inl (by rw [← hn]; simp)
  · exact Or.inr (by rw [← hn]; simp)

theorem CC_3_AZIM_LT_PI_COPLANAR (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (_hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (_hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (_h0 : u0 ∈ V)
    (_h1 : u1 ∈ V) (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (_hno4 : ¬ cc4 V u0 u1 f i)
    (hr : leafRank V [u0, u1] w0 n f)
    (hapi : azim u0 u1 (f i) (f (i + 1)) < Real.pi) :
    ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := fun hcop => by
  have hnc1 : ¬ Collinear3 u0 u1 (f i) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 u0 u1 (f (i + 1)) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f (i + 1) hp hs hr
  have hset : ({u0, u1, f i, f (i + 1)} : Set V3) = {u0, u1, f (i + 1), f i} := by
    ext q
    simp
    tauto
  rcases p25w3_azim_eq_0_or_pi_of_coplanar hnc2 hnc1 (hset ▸ hcop) with h | h
  · exact LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc (by simpa [elV] using h)
  · linarith

private theorem p25_txq_tew_id (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ) (y4 : ℝ)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leafRank V [u0, u1] w0 n f) (hno4 : ¬ cc4 V u0 u1 f i)
    (hjA : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hjB : dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) :
    gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun +
      gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) (Real.sqrt 2) lmfun +
      (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f
        i)) -
        (dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (dist u1 (f i))
          +
          dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2) (dist u1 (f (i + 1)))
            (Real.sqrt 2))) *
        0.008 =
      (gammaX V (ccCell V [u0, u1, f i]) lmfun * criticalWeight V (ccCell V [u0, u1, f i]) -
        0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
      (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun * criticalWeight V (ccCell V [u1, u0, f (i +
        1)]) -
        0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
      0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
        (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  rw [mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    p25w4_dihY_sym23 (dist u0 u1) (dist u0 (f (i + 1))) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      (dist u1 (f (i + 1))),
    critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjA,
    critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjB]
  ring

theorem real_model_txq (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        1.946 ≤ azimMcell V f u0 u1 i ∧ azimMcell V f u0 u1 i ≤ 2.089 →
      3.0 * 0.0057 ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨hno4, hltA, hltB, hge, hle⟩
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA hltA.le hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB hltB.le hcey.1 hd03 hd13
  have hpi : azim u0 u1 (f i) (f (i + 1)) < Real.pi := by rw [← hazm]; linarith [Real.pi_gt_three]
  have haz : azimMcell V f u0 u1 i = dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hazm, azim_dihv_same hcolA hcolB hpi]; exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1))
      hcolA hcolB
  have hncop := CC_3_AZIM_LT_PI_COPLANAR V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey
    hno4 hr hpi
  have hradVle : Real.sqrt 2 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := not_lt.mp fun hlt => by
    obtain ⟨ul, hsub, hbar, hedge⟩ := RAD_PI_IMP_WEDGE4 V f w0 n i u0 u1 hn hp hs hnc hr hpi hlt
    exact hno4 ⟨ul, hbar, hedge, hsub⟩
  have hrad2 : (2 : ℝ) ≤ rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    simp only [rad2YP25, ← sq]
    rw [← GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop, sq]
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) hradVle
    rwa [Real.mul_self_sqrt (by norm_num)] at this
  have hbank := TXQTPVC_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey hd02 hjA.1.le
    hd03 hjB.1.le (DIST_I_SUCI V u0 u1 w0 n f i hnl hn hp hs hnc hr)
    (by linarith [dist_triangle (f i) u1 (f (i + 1)), dist_comm (f i) u1])
    hrad2 hd13 hjB.2.le hd12 hjA.2.le ((coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop)
    (haz ▸ hle) (haz ▸ hge)
    (ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA hltA.le)
    (ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB hltB.le)
  have hEq := p25_txq_tew_id V u0 u1 w0 n f i (dist (f i) (f (i + 1))) hnl hn hp hs hsize h0 h1
    hper hnc hcey hr hno4 hjA hjB
  rw [← haz] at hEq
  have h3 : (3.0 : ℝ) * 0.0057 = 3 * 0.0057 := by norm_num
  linarith

theorem real_model_tew (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : packNonlinearNonOx3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 →
      spine5CoefficientA + spine5CoefficientB * azimMcell V f u0 u1 i ≤ ggMcell V f u0 u1 i := by
  rintro i ⟨hno4, hltA, hltB⟩
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, -, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm,
    ⟨y4, hy4lo, hy4hi, -, hy4dih, hy4rad2, -⟩⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA hltA.le hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB hltB.le hcey.1 hd03 hd13
  have hbneg : spine5CoefficientB ≤ 0 := by unfold spine5CoefficientB; norm_num
  have hbank := TEWNSCJ_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    y4 (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey hd02 hjA.1.le hd03 hjB.1.le
    hy4lo (mi_sqrt8_eq.symm ▸ hy4hi) hy4rad2 hd13 hjB.2.le hd12 hjA.2.le
    (ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA hltA.le)
    (ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB hltB.le)
  have hEq := p25_txq_tew_id V u0 u1 w0 n f i y4 hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 hjA
    hjB
  have hdyle : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1)))
      (dist u1 (f i)) ≤ azimMcell V f u0 u1 i := hazm.symm ▸ hy4dih
  have hmul := mul_le_mul_of_nonpos_left hdyle hbneg
  linarith

theorem cc_real_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : packNonlinearNonOx3q1h) (hox : ox3q1hP25) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (sLeaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leafRank V [u0, u1] w0 n f) :
    ccRealModelV11 (ccDataV8 V f u0 u1) := by
  have hcard : ccCardV11 (ccDataV8 V f u0 u1) = n := by rw [cc_card_data]; exact hsize.2
  have hpd := real_periodic_data V u0 u1 f n hper
  have hdat := cc_real_dat_def V f u0 u1
  have hquG := fun i hq => (congrFun hdat.2.2.1 i).mp hq
  have hqxG := fun i hx => (congrFun hdat.1 i).mp hx
  have hqyG := fun i hy => (congrFun hdat.2.1 i).mp hy
  have hsmG := fun i hm => (congrFun hdat.2.2.2 i).mp hm
  refine ⟨fun i => by rw [hcard]; exact hpd.1 i,
    fun i => by rw [hcard]; exact hpd.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.2 i,
    real_model_gckb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    real_model_azim_c4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    by
      rw [hcard]
      exact real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · rintro ⟨h4n, i, hi4, hcrit, hq1, hq2, hq3⟩; rw [hcard]
    exact real_model_ox3q1h_merge V u0 u1 w0 n f hnl hox hn hp hs hsize h0 h1 hper hnc hcey hr
      ⟨h4n, i, hi4, hcrit.1, hcrit.2, hq1.2.1, hq1.1.1, hq1.1.2.1, hq1.1.2.2, hq1.2.2,
        hq2.2.1, hq2.1.1, hq2.1.2.1, hq2.1.2.2, hq2.2.2, hq3.2.1, hq3.1.1, hq3.1.2.1, hq3.1.2.2,
          hq3.2.2⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gamma_qu V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1,
      hp2, hp3, hp4⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1,
      hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1,
      hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_quqy V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2,
      hp3, hp4⟩, hqyG (i + 1) hqy⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG (i + 1) hq
    exact real_model_quqy_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1,
      hp2, hp3, hp4⟩, hqyG i hqy⟩
  · exact real_model_ztg4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_azim1 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2,
      hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2,
      hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz6 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2,
      hp3, hp4⟩
  · intro i hx; obtain ⟨h4, hn5⟩ := hqxG i hx
    exact real_model_gamma_qx V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 hn5
  · rintro i ⟨hx, haz⟩
    exact real_model_g_qxd V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqxG i hx)
      haz
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma10 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx,
      hsmG i hsm, hqyG (i + 1) hqy⟩
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma11 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG (i +
      1) hx, hsmG (i + 1) hsm, hqyG i hqy⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx,
      hsm1, hsm2⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx,
      hsm1, hsm2⟩
  · rintro i ⟨hx, hsm⟩
    exact real_model_gaz9 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx,
      hsmG i hsm⟩
  · rintro i ⟨hx, hsm, hsc⟩
    exact real_model_azim2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx,
      hsmG i hsm, hsc⟩
  · intro i hqy
    exact real_model_cell23 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · intro i hqy
    exact real_model_3a V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · intro i hqy
    exact real_model_3b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · intro i hqy
    exact real_model_gr V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pema V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy,
      hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pemb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy,
      hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2⟩
    exact real_model_tew V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy,
      hse1, hse2⟩
  · rintro i ⟨hqy, hse1, hse2, haz1, haz2⟩
    rw [show (3 : ℝ) * ccEps = 3.0 * 0.0057 by norm_num [ccEps]]
    exact real_model_txq V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy,
      hse1, hse2, haz1, haz2⟩

theorem CELL_CLUSTER_ESTIMATE_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : packNonlinearNonOx3q1h)
    (hox : ox3q1hP25) :
    ∃ u0 u1 n f, 1 < n ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), ggMcell V f u0 u1 i < 0 ∧
      n = ccCardV11 (ccDataV8 V f u0 u1) ∧
      ccBoolModelV11 (ccDataV8 V f u0 u1) ∧
      ccBoolPrepV11 (ccDataV8 V f u0 u1) ∧
      ccRealModelV11 (ccDataV8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, _, _, _, hnc, hr, h0, h1, hper, _, hcey, hneg, -, -, hbm,
    hbp⟩ :=
    LEAF_RANK_PROPS V hp hs hcc hnl
  exact ⟨u0, u1, n, f, hn, hneg, by rw [cc_card_data]; exact hsize.2.symm, hbm, hbp,
    cc_real_model_data V f w0 n u0 u1 hnl hox hn hp hs hsize h0 h1 hper hnc hcey hr⟩

/-- HOL `OXLZLEZ`: the cell-cluster inequality `cellClusterInequality V` holds for every saturated
packing `V`. -/
theorem OXLZLEZ (V : Set V3) (hnl : packNonlinearNonOx3q1h) (hox : ox3q1hP25)
    (hp : Packing V) (hs : saturated V) : cellClusterInequality V := by
  by_contra hcc
  obtain ⟨u0, u1, n, f, _, hneg, hcard, hbm, hprep, hr⟩ :=
    CELL_CLUSTER_ESTIMATE_PROPS V hp hs hcc hnl hox
  have hsum : ∑ i ∈ Finset.Icc 0 (ccCardV11 (ccDataV8 V f u0 u1) - 1),
      ccGgV11 (ccDataV8 V f u0 u1) i < 0 := by
    rw [← hcard, (cc_real_data V f u0 u1).2.1]; exact hneg
  exact GRHIDFA_concl _ hbm hprep hr hsum

end Kepler.Text
