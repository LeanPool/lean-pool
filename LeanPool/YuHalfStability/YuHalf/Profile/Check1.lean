/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import LeanPool.YuHalfStability.YuHalf.Duality.Coefficients
public import LeanPool.YuHalfStability.YuHalf.Profile.IsoProfile
public import LeanPool.YuHalfStability.YuHalf.Cert.Check1Eval

/-!
# `YuHalf.Profile.Check1`: Curvature Ceiling, Small-`x`, and Linear Half-Collar Closure (Prop. 4.2)

Connects `YuHalf.Cert.Check1Eval.check1All_true` to `ℝ`:
1. `1 < rho_iso_real`, `0 < kap0_iso_real`, and global curvature ceiling
   `-S_iso_deriv2 c * S_iso c / 8 ≤ π * rho_iso_real / 4` on `(0, 1) \ knots`.
2. Symmetric Cauchy–Schwarz lower-bound functional `Phi_sym_real` and uniform positivity of
   `cs_c1` and `cs_c2` for `(u, s) ∈ (0, 1/200] × [0, s_hi]`.
3. Analytical closure across all 19 bands of:
   * **Small-`x` regime (`check1_small_x_band`)**: `c ∈ [1/512, 1/2]` and `0 < x ≤ S_iso c / 500`.
   * **Linear half-collar (`check1_half_collar_band`)**: `c ∈ (0, 1/512]` and `0 < x ≤ 2 * c`.
-/

@[expose] public section

namespace YuHalf.Profile

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check1Eval
open YuHalf.Kernel
open YuHalf.Profile.IsoHelpers

/-! ## Symmetric Cauchy–Schwarz Coefficients (Section 4.1 & Lemma 6.1) -/

/-- Symmetric Cauchy–Schwarz lower-bound operator `Φ_sym(c, x, s; t)`. -/
noncomputable def Phi_sym_real (b : BandSpec) (t s c x : ℝ) : ℝ :=
  Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) *
    (S_iso (c + x / 2) + S_iso (c - x / 2)) +
  cs_c0 b.muR b.lamR t * x

/-! ## Proposition 4.2: Curvature Ceiling & Small-`x` / Half-Collar Strict Positivity -/

theorem rho_iso_gt_one : 1 < rho_iso_real :=
  rho_iso_gt_one_aux

theorem kap0_iso_pos : 0 < kap0_iso_real :=
  kap0_iso_pos_aux

/-! ### Helper Lemmas for Curvature Ceiling -/

private theorem S_iso_le_Y_iso_mid {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso c ≤ Y_iso c := by
  have hderiv_le : ∀ x ∈ Set.Icc a1_iso a2_iso, Y_ext_deriv x ≤ S_iso_deriv x := by
    intro x hx
    let g' : ℝ → ℝ := fun y => Y_ext_deriv y - S_iso_deriv y
    have hg'_cont : ContinuousOn g' (Set.Icc x a2_iso) := by
      refine ContinuousOn.sub (fun y hy => ?_)
        (S_iso_deriv_continuousOn.mono
          (Set.Icc_subset_Icc (by unfold a1_iso at hx; linarith [hx.1])
            (by unfold a2_iso; norm_num)))
      exact (Y_ext_deriv_hasDerivAt (c := y) (by unfold a1_iso at hx; linarith [hx.1, hy.1])
        (by unfold a2_iso at hy; linarith [hy.2])).continuousAt.continuousWithinAt
    have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hx.2 hg'_cont (fun y hy _ => by
      have hy_lo : a1_iso < y := lt_of_le_of_lt hx.1 hy.1
      have hy_hi : y < a2_iso := hy.2
      have hknot : ¬IsIsoKnot y := by
        unfold IsIsoKnot a1_iso a2_iso at *
        rintro (h | h | h | h) <;> linarith
      have hsd2 : S_iso_deriv2 y = -(2 * Real.pi * rho_iso_real) / Y_ext y := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        have hhalf : y ≤ 1 / 2 := by unfold a2_iso at hy_hi; linarith
        rw [ite_eq_left hhalf, ite_eq_right (not_lt.mpr hy_lo.le), ite_eq_left hy_hi,
          Y_iso_eq_Y_ext hy_lo.le hhalf]
      have hd1 := Y_ext_deriv_hasDerivAt (c := y) (by unfold a1_iso at hy_lo; linarith)
        (by unfold a2_iso at hy_hi; linarith)
      have hd2 := S_iso_deriv_hasDerivAt (c := y) (by unfold a1_iso at hy_lo; linarith)
        (by unfold a2_iso at hy_hi; linarith) hknot
      rw [hsd2] at hd2
      refine ⟨-(2 * Real.pi) / Y_ext y - (-(2 * Real.pi * rho_iso_real) / Y_ext y), hd1.sub hd2, ?_⟩
      have hY_pos : 0 < Y_ext y := by unfold Y_ext; positivity
      have hrho : 1 < rho_iso_real := rho_iso_gt_one
      have heq : -(2 * Real.pi) / Y_ext y - (-(2 * Real.pi * rho_iso_real) / Y_ext y) =
          (2 * Real.pi * (rho_iso_real - 1)) / Y_ext y := by ring
      rw [heq]
      exact div_nonneg (by nlinarith [Real.pi_pos]) hY_pos.le)
    have ha2_eq : g' a2_iso = 0 := by
      dsimp only [g']
      rw [S_iso_deriv_eq_Y_ext_deriv_mid le_rfl (by unfold a2_iso; norm_num), sub_self]
    dsimp only [g'] at hle
    linarith
  let g : ℝ → ℝ := fun y => S_iso y - Y_ext y
  have hg_cont : ContinuousOn g (Set.Icc c a2_iso) := by
    refine (S_iso_continuousOn.mono
      (Set.Icc_subset_Icc (by unfold a1_iso at hc0; linarith) (by unfold a2_iso; norm_num))).sub
      (fun y hy => ?_)
    exact (Y_ext_hasDerivAt (c := y) (by unfold a1_iso at hc0; linarith [hy.1])
      (by unfold a2_iso at hy; linarith [hy.2])).continuousAt.continuousWithinAt
  have hle := YuHalf.Profile.IsoHelpers.le_of_hasDerivAt_nonneg_off_finset ∅ hc1 hg_cont
    (fun y hy _ => by
      have hy_lo : a1_iso < y := lt_of_le_of_lt hc0 hy.1
      have hy_hi : y < a2_iso := hy.2
      have hdS := S_iso_hasDerivAt (c := y) (by unfold a1_iso at hy_lo; linarith)
        (by unfold a2_iso at hy_hi; linarith)
      have hdY := YuHalf.Profile.IsoHelpers.Y_ext_hasDerivAt (c := y)
        (by unfold a1_iso at hy_lo; linarith) (by unfold a2_iso at hy_hi; linarith)
      exact ⟨S_iso_deriv y - YuHalf.Profile.IsoHelpers.Y_ext_deriv y, hdS.sub hdY,
        sub_nonneg.mpr (hderiv_le y ⟨hy_lo.le, hy_hi.le⟩)⟩)
  have ha2_eq : g a2_iso = 0 := by
    dsimp only [g]
    rw [S_iso_eq_Y_ext_mid le_rfl (by unfold a2_iso; norm_num), sub_self]
  dsimp only [g] at hle
  rw [Y_iso_eq_Y_ext hc0 (by unfold a2_iso at hc1; linarith)]
  linarith

private theorem S_iso_curv_ceiling_left {w : ℝ}
    (hw0 : 0 < w) (hw1 : w ≤ 1 / 2) (hne1 : w ≠ a1_iso) (hne2 : w ≠ a2_iso) :
    -S_iso_deriv2_left w * S_iso w / 8 ≤ Real.pi * rho_iso_real / 4 := by
  have _ := hw0
  have hrho : 1 < rho_iso_real := rho_iso_gt_one
  unfold S_iso_deriv2_left
  rcases lt_trichotomy w a1_iso with hlt1 | rfl | hgt1
  · rw [ite_eq_left hlt1]
    have h0 : -(0 : ℝ) * S_iso w / 8 = 0 := by ring
    rw [h0]
    positivity
  · exact absurd rfl hne1
  · rw [ite_eq_right (not_lt.mpr hgt1.le)]
    rcases lt_trichotomy w a2_iso with hlt2 | rfl | hgt2
    · rw [ite_eq_left hlt2]
      have hSY : S_iso w ≤ Y_iso w := S_iso_le_Y_iso_mid hgt1.le hlt2.le
      have hYp : 0 < Y_iso w := Y_iso_pos w
      have hdiv : S_iso w / Y_iso w ≤ 1 := (div_le_one hYp).mpr hSY
      calc -(-(2 * Real.pi * rho_iso_real) / Y_iso w) * S_iso w / 8
          = (Real.pi * rho_iso_real / 4) * (S_iso w / Y_iso w) := by ring
        _ ≤ (Real.pi * rho_iso_real / 4) * 1 :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = Real.pi * rho_iso_real / 4 := mul_one _
    · exact absurd rfl hne2
    · rw [ite_eq_right (not_lt.mpr hgt2.le)]
      have hSY : S_iso w = Y_iso w :=
        (S_iso_eq_Y_ext_mid hgt2.le (by linarith)).trans
          (Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hw1).symm
      have hYp : 0 < Y_iso w := Y_iso_pos w
      rw [hSY]
      have heq : -(-(2 * Real.pi) / Y_iso w) * Y_iso w / 8 = Real.pi / 4 := by
        field_simp [hYp.ne']
        ring
      rw [heq]
      nlinarith [Real.pi_pos]

theorem S_iso_curv_ceiling {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hknot : ¬IsIsoKnot c) :
    -S_iso_deriv2 c * S_iso c / 8 ≤ Real.pi * rho_iso_real / 4 := by
  have hne1 : c ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : c ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : c ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : c ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  unfold S_iso_deriv2
  by_cases hhalf : c ≤ 1 / 2
  · rw [ite_eq_left hhalf]
    exact S_iso_curv_ceiling_left hc0 hhalf hne1 hne2
  · rw [ite_eq_right hhalf, ← S_iso_symm c]
    exact S_iso_curv_ceiling_left (by linarith) (by linarith)
      (fun h => hne4 (by linarith)) (fun h => hne3 (by linarith))

/-! ### Certificate Extraction & Band Cauchy–Schwarz Helpers -/

private theorem nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true := by
  unfold B.nonneg at h
  exact (band_eq_true_iff.mp h).1

private theorem lt_ok_left {a b : B} (h : B.lt a b = true) : a.ok = true := by
  unfold B.lt at h
  exact (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1

private theorem ubOf_ge_of_upperBall_ok {a : B} {x : ℝ}
    (hok : a.upperBall.ok = true) (hx : Bmem a x) :
    x ≤ a.ubOf :=
  ((Bin_iff_Icc a x).mp (hx ((B.upperBall_spec a).1.symm.trans hok))).2

private noncomputable def u_max_real : ℝ := 1 / 200

private noncomputable def t_min_real : ℝ := Real.sqrt (1 - u_max_real ^ 2)

private noncomputable def K_sup_real : ℝ :=
  (B.div (B.mul B.pi rhoIso) B.four).ubOf

private noncomputable def K_eff_real : ℝ :=
  K_sup_real / (1 - kap0_iso_real / 1000)

private theorem Bmem_uMax : Bmem uMax u_max_real := by
  simpa [uMax, u_max_real] using Bmem_ofRat 1 200

private theorem Bmem_tMin : Bmem tMin t_min_real :=
  Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq Bmem_uMax))

private theorem t_min_props :
    0 < t_min_real ∧ t_min_real < 1 ∧ t_min_real ^ 2 = 1 - u_max_real ^ 2 ∧
    Real.sqrt (1 - t_min_real ^ 2) = u_max_real := by
  have h1 : 0 < 1 - u_max_real ^ 2 := by unfold u_max_real; norm_num
  have h2 : 1 - u_max_real ^ 2 < 1 := by unfold u_max_real; norm_num
  have hpos : 0 < t_min_real := Real.sqrt_pos.mpr h1
  have hsq : t_min_real ^ 2 = 1 - u_max_real ^ 2 := Real.sq_sqrt h1.le
  have hlt1 : t_min_real < 1 := by
    calc t_min_real = Real.sqrt (1 - u_max_real ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1.le h2
      _ = 1 := Real.sqrt_one
  have hsq2 : Real.sqrt (1 - t_min_real ^ 2) = u_max_real := by
    rw [show 1 - t_min_real ^ 2 = u_max_real ^ 2 by linarith,
      Real.sqrt_sq (by unfold u_max_real; norm_num)]
  exact ⟨hpos, hlt1, hsq, hsq2⟩

private theorem check1_global_props :
    (1 / 500) * kap0_iso_real < 2 ∧
    Real.pi * rho_iso_real / 4 ≤ K_sup_real ∧
    0 < 1 - kap0_iso_real / 1000 ∧
    Bmem kEff K_eff_real := by
  have hall := check1All_true
  unfold check1All at hall
  obtain ⟨hp, hrest⟩ := band_eq_true_iff.mp hall
  obtain ⟨hc, _⟩ := band_eq_true_iff.mp hrest
  unfold checkProfileProps at hp
  obtain ⟨_, hp2⟩ := band_eq_true_iff.mp hp
  obtain ⟨_, hp3⟩ := band_eq_true_iff.mp hp2
  obtain ⟨hxsmall, _⟩ := band_eq_true_iff.mp hp3
  have hkap_lt : (1 / 500) * kap0_iso_real < 2 :=
    B.lt_sound hxsmall
      (Bmem_mul (by simpa [xSmallRatio] using Bmem_ofRat 1 500) Bmem_kap0Iso) Bmem_two
  unfold checkCurvatureBounds at hc
  obtain ⟨hksup_lt, hc2⟩ := band_eq_true_iff.mp hc
  obtain ⟨hsratio_pos, _⟩ := band_eq_true_iff.mp hc2
  have hksup_ge : Real.pi * rho_iso_real / 4 ≤ K_sup_real :=
    ubOf_ge_of_upperBall_ok (lt_ok_left hksup_lt)
      (Bmem_div (Bmem_mul Bmem_pi Bmem_rhoIso) Bmem_four)
  have hsratio_mem : Bmem sRatioLo (1 - kap0_iso_real / 1000) :=
    Bmem_sub Bmem_one (Bmem_div Bmem_kap0Iso (by simpa using Bmem_ofInt 1000))
  have hsratio : 0 < 1 - kap0_iso_real / 1000 :=
    B.pos_sound hsratio_pos hsratio_mem
  have hkeff_mem : Bmem kEff K_eff_real :=
    Bmem_div (Bmem_upperBall_ubOf _) hsratio_mem
  exact ⟨hkap_lt, hksup_ge, hsratio, hkeff_mem⟩

private theorem checkSmallXList_get : ∀ (bs : List BandSpec), checkSmallXList bs = true →
    ∀ (j : Fin bs.length), checkSmallXBand (bs.get j) = true
  | [], _, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)
  | _ :: _, h, ⟨0, _⟩ => (band_eq_true_iff.mp h).1
  | _ :: bs, h, ⟨k + 1, hk⟩ =>
      checkSmallXList_get bs (band_eq_true_iff.mp h).2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem checkSmallXBand_true (i : Fin 19) :
    checkSmallXBand (allBands.get (i.cast allBands_length.symm)) = true := by
  have hall := check1All_true
  unfold check1All at hall
  have hlist := (band_eq_true_iff.mp (band_eq_true_iff.mp hall).2).2
  exact checkSmallXList_get allBands hlist (i.cast allBands_length.symm)

private noncomputable def bandBracket (b : BandSpec) : ℝ :=
  1 / (b.lamR * (1 + t_min_real)) +
    ((b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 +
      ((2 * b.alR - 1) / (b.lamR * (1 + t_min_real))) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)))

private noncomputable def bandDMin (b : BandSpec) : ℝ :=
  1 + 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
    cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR))

private structure BandCheck1Cert (b : BandSpec) : Prop where
  kap_exists : ∃ kap : ℝ,
    0 ≤ kap ∧
    (1 - t_min_real) / (2 * b.lamR) < 1 / 2 ∧
    0 < cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) ∧
    0 < cs_c2 b.alR b.muR b.lamR t_min_real 0 ∧
    bandBracket b / bandDMin b ≤ (1 + kap) / (4 * b.lamR) ∧
    2 * Real.sqrt (b.lamR * b.muR) * (1 / 500) / (1 + kap) ≤ u_max_real ∧
    K_eff_real < b.muR / (1 + kap)

private theorem unpack_band_cert {b : BandSpec} (hb : b.Valid) (hchk : checkSmallXBand b = true) :
    BandCheck1Cert b := by
  unfold checkSmallXBand at hchk
  dsimp only [] at hchk
  obtain ⟨_, h1⟩ := band_eq_true_iff.mp hchk
  obtain ⟨hdelta, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨hc1m, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hc2m0, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hkap_nn, h5⟩ := band_eq_true_iff.mp h4
  obtain ⟨hu_le, hmargin⟩ := band_eq_true_iff.mp h5
  have hcL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two hcL
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four hcL
  have hdHi_mem : Bmem b.dHi.toB b.dHiR := Bmem_RatPair_toB b.dHi
  have hal_mem : Bmem b.al.toB b.alR := Bmem_RatPair_toB b.al
  have hmu_mem : Bmem b.mu.toB b.muR := Bmem_RatPair_toB b.mu
  have hlam_mem : Bmem b.lam.toB b.lamR := Bmem_RatPair_toB b.lam
  have hsHi_mem : Bmem (sArb b.dHi.toB) (s_real b.dHiR) :=
    Bmem_sArb hdHi_mem (hb.dLo_nonneg.trans hb.dLo_lt_dHi.le)
      (hb.dHi_le_max.trans (by norm_num))
  have hc0m_eq : cs_c0 b.muR b.lamR t_min_real = Real.sqrt (b.muR / b.lamR) * u_max_real := by
    unfold cs_c0; rw [t_min_props.2.2.2]
  have hc0m_mem : Bmem (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB)) uMax)
      (Real.sqrt (b.muR / b.lamR) * u_max_real) :=
    Bmem_mul (Bmem_sqrt (Bmem_div hmu_mem hlam_mem)) Bmem_uMax
  have hdelta_mem : Bmem (B.div (B.sub B.one tMin) (B.mul B.two b.lam.toB))
      ((1 - t_min_real) / (2 * b.lamR)) :=
    Bmem_div (Bmem_sub Bmem_one Bmem_tMin) (Bmem_mul Bmem_two hlam_mem)
  have hsh4_mem : Bmem (B.div (sArb b.dHi.toB) fourL) (s_real b.dHiR / (4 * cL_real)) :=
    Bmem_div hsHi_mem hfourL
  have hc1m_mem : Bmem
      (B.sub (B.sub B.half (B.mul b.al.toB (B.div (B.sub B.one tMin) (B.mul B.two b.lam.toB))))
        (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB)) uMax)))
      (cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR)) := by
    have heq : 1 / 2 - b.alR * ((1 - t_min_real) / (2 * b.lamR)) -
        (s_real b.dHiR / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real) =
        cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) := by
      unfold cs_c1; rw [hc0m_eq]; ring
    rw [← heq]
    exact Bmem_sub (Bmem_sub Bmem_half (Bmem_mul hal_mem hdelta_mem)) (Bmem_mul hsh4_mem hc0m_mem)
  have hc2m0_mem : Bmem
      (B.sub B.half (B.mul (B.sub B.one b.al.toB) (B.div (B.sub B.one tMin) (B.mul B.two
        b.lam.toB))))
      (cs_c2 b.alR b.muR b.lamR t_min_real 0) := by
    have heq : 1 / 2 - (1 - b.alR) * ((1 - t_min_real) / (2 * b.lamR)) =
        cs_c2 b.alR b.muR b.lamR t_min_real 0 := by
      unfold cs_c2; ring
    rw [← heq]
    exact Bmem_sub Bmem_half (Bmem_mul (Bmem_sub Bmem_one hal_mem) hdelta_mem)
  have hc2mHi_mem : Bmem
      (B.add (B.sub B.half (B.mul (B.sub B.one b.al.toB) (B.div (B.sub B.one tMin) (B.mul B.two
        b.lam.toB))))
        (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB)) uMax)))
      (cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR)) := by
    have heq : cs_c2 b.alR b.muR b.lamR t_min_real 0 +
        (s_real b.dHiR / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real) =
        cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) := by
      unfold cs_c2; rw [hc0m_eq]; ring
    rw [← heq]
    exact Bmem_add hc2m0_mem (Bmem_mul hsh4_mem hc0m_mem)
  have hdMin_mem : Bmem _ (bandDMin b) :=
    Bmem_add Bmem_one (Bmem_mul Bmem_two (Bmem_sqrt (Bmem_mul hc1m_mem hc2mHi_mem)))
  have hs2L_mem : Bmem (B.div (sArb b.dHi.toB) twoL) (s_real b.dHiR / (2 * cL_real)) :=
    Bmem_div hsHi_mem htwoL
  have hlam1t_mem : Bmem (B.mul b.lam.toB (B.add B.one tMin)) (b.lamR * (1 + t_min_real)) :=
    Bmem_mul hlam_mem (Bmem_add Bmem_one Bmem_tMin)
  have hbr_mem : Bmem _ (bandBracket b) :=
    Bmem_add (Bmem_div Bmem_one hlam1t_mem)
      (Bmem_add (Bmem_mul (Bmem_div hmu_mem hlam_mem) (Bmem_sq hs2L_mem))
        (Bmem_mul (Bmem_div (Bmem_sub (Bmem_mul Bmem_two hal_mem) Bmem_one) hlam1t_mem)
          (Bmem_mul hs2L_mem hc0m_mem)))
  have hkapRaw_mem :=
    Bmem_sub (Bmem_mul (Bmem_div (Bmem_mul Bmem_four hlam_mem) hdMin_mem) hbr_mem) Bmem_one
  let kap : ℝ :=
    (B.sub
      (B.mul
        (B.div (B.mul B.four b.lam.toB)
          (B.add B.one (B.mul B.two (B.sqrt (B.mul
            (B.sub (B.sub B.half (B.mul b.al.toB (B.div (B.sub B.one tMin) (B.mul B.two
              b.lam.toB))))
              (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax)))
            (B.add (B.sub B.half (B.mul (B.sub B.one b.al.toB) (B.div (B.sub B.one tMin) (B.mul
              B.two b.lam.toB))))
              (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax))))))))
        (B.add (B.div B.one (B.mul b.lam.toB (B.add B.one tMin)))
          (B.add (B.mul (B.div b.mu.toB b.lam.toB) (B.sq (B.div (sArb b.dHi.toB) twoL)))
            (B.mul (B.div (B.sub (B.mul B.two b.al.toB) B.one) (B.mul b.lam.toB (B.add B.one tMin)))
              (B.mul (B.div (sArb b.dHi.toB) twoL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax))))))
      B.one).ubOf
  have hkap_mem := Bmem_upperBall_ubOf
    (B.sub
      (B.mul
        (B.div (B.mul B.four b.lam.toB)
          (B.add B.one (B.mul B.two (B.sqrt (B.mul
            (B.sub (B.sub B.half (B.mul b.al.toB (B.div (B.sub B.one tMin) (B.mul B.two
              b.lam.toB))))
              (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax)))
            (B.add (B.sub B.half (B.mul (B.sub B.one b.al.toB) (B.div (B.sub B.one tMin) (B.mul
              B.two b.lam.toB))))
              (B.mul (B.div (sArb b.dHi.toB) fourL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax))))))))
        (B.add (B.div B.one (B.mul b.lam.toB (B.add B.one tMin)))
          (B.add (B.mul (B.div b.mu.toB b.lam.toB) (B.sq (B.div (sArb b.dHi.toB) twoL)))
            (B.mul (B.div (B.sub (B.mul B.two b.al.toB) B.one) (B.mul b.lam.toB (B.add B.one tMin)))
              (B.mul (B.div (sArb b.dHi.toB) twoL) (B.mul (B.sqrt (B.div b.mu.toB b.lam.toB))
                uMax))))))
      B.one)
  have hkap_ge0 : 0 ≤ kap := B.nonneg_sound hkap_nn hkap_mem
  have hkap_raw_le : (4 * b.lamR / bandDMin b) * bandBracket b - 1 ≤ kap :=
    ubOf_ge_of_upperBall_ok (nonneg_ok hkap_nn) hkapRaw_mem
  have hlam_pos : 0 < b.lamR := hb.mu_pos.trans hb.mu_lt_lam
  have hbr_le : bandBracket b / bandDMin b ≤ (1 + kap) / (4 * b.lamR) := by
    refine (le_div_iff₀' (by positivity)).mpr ?_
    have hmul : 4 * b.lamR * (bandBracket b / bandDMin b) =
        (4 * b.lamR / bandDMin b) * bandBracket b := by ring
    linarith only [hmul, hkap_raw_le]
  have h1kap_mem := Bmem_add Bmem_one hkap_mem
  have huChoice_le : 2 * Real.sqrt (b.lamR * b.muR) * (1 / 500) / (1 + kap) ≤ u_max_real :=
    B.le_sound hu_le
      (Bmem_div (Bmem_mul (Bmem_mul Bmem_two (Bmem_sqrt (Bmem_mul hlam_mem hmu_mem)))
        (by simpa [xSmallRatio] using Bmem_ofRat 1 500)) h1kap_mem)
      Bmem_uMax
  have hmargin_pos : K_eff_real < b.muR / (1 + kap) := by
    have hp := B.pos_sound hmargin (Bmem_sub (Bmem_div hmu_mem h1kap_mem) check1_global_props.2.2.2)
    linarith only [hp]
  exact ⟨⟨kap, hkap_ge0, B.lt_sound hdelta hdelta_mem Bmem_half,
    B.pos_sound hc1m hc1m_mem, B.pos_sound hc2m0 hc2m0_mem,
    hbr_le, huChoice_le, hmargin_pos⟩⟩

private theorem bandCoefficientDenominatorLowerBound (b : BandSpec) (hb : b.Valid) (u s : ℝ)
    (hdeltaM : (1 - t_min_real) / (2 * b.lamR) < 1 / 2) :
    let t : ℝ := √(1 - u ^ 2);
    ∀ (_hc0_eq : cs_c0 b.muR b.lamR t = √(b.muR / b.lamR) * u),
    ∀ (_hc0m_eq : cs_c0 b.muR b.lamR t_min_real = √(b.muR / b.lamR) * u_max_real),
    let delta : ℝ := (1 - t) / (2 * b.lamR);
    let deltaM : ℝ := (1 - t_min_real) / (2 * b.lamR);
    let gam : ℝ := s / (4 * cL_real) * (√(b.muR / b.lamR) * u);
    let gamM : ℝ := s_real b.dHiR / (4 * cL_real) * (√(b.muR / b.lamR) * u_max_real);
    ∀ (_hdelta_pos : 0 < delta),
    ∀ (_hdelta_le : delta ≤ deltaM),
    ∀ (_hgam_nn : 0 ≤ gam),
    ∀ (_hgam_le : gam ≤ gamM),
    ∀ (_hal_prod_le1 : 4 * b.alR * (1 - b.alR) ≤ 1),
    bandDMin b ≤
      1 + 2 * √(cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) := by
  intro t hc0_eq hc0m_eq delta deltaM gam gamM hdelta_pos hdelta_le hgam_nn hgam_le hal_prod_le1
  unfold bandDMin
  have hdiff : 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s -
      4 * cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
        cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) =
      2 * (deltaM - delta) * (1 - 2 * b.alR * (1 - b.alR) * (deltaM + delta)) +
      4 * (gamM + gam) * (gamM - gam) +
      4 * (2 * b.alR - 1) * (deltaM * gamM - delta * gam) := by
    dsimp only [delta, deltaM, gam, gamM]
    unfold cs_c1 cs_c2
    rw [hc0_eq, hc0m_eq]
    ring
  have hp1 : 0 ≤ 2 * (deltaM - delta) * (1 - 2 * b.alR * (1 - b.alR) * (deltaM + delta)) := by
    refine mul_nonneg (by linarith only [hdelta_le]) ?_
    have hsum_le1 : deltaM + delta ≤ 1 := by linarith only [hdelta_le, hdeltaM]
    have hsum_nn : 0 ≤ deltaM + delta := by linarith only [hdelta_pos, hdelta_le]
    have hal2_le : 2 * b.alR * (1 - b.alR) ≤ 1 / 2 := by linarith only [hal_prod_le1]
    have hprod_le : (2 * b.alR * (1 - b.alR)) * (deltaM + delta) ≤ (1 / 2) * 1 :=
      mul_le_mul hal2_le hsum_le1 hsum_nn (by norm_num)
    linarith only [hprod_le]
  have hp2 : 0 ≤ 4 * (gamM + gam) * (gamM - gam) :=
    mul_nonneg (by linarith only [hgam_nn, hgam_le]) (by linarith only [hgam_le])
  have hp3 : 0 ≤ 4 * (2 * b.alR - 1) * (deltaM * gamM - delta * gam) := by
    have hdg : delta * gam ≤ deltaM * gamM :=
      mul_le_mul hdelta_le hgam_le hgam_nn (by linarith only [hdelta_pos, hdelta_le])
    exact mul_nonneg (by linarith only [hb.al_gt_half]) (by linarith only [hdg])
  have hle_prod : cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
      cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) ≤
      cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s := by
    have h4_le : 4 * (cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
        cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR)) ≤
        4 * (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) := by
      have hid1 : 4 * (cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
          cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR)) =
          4 * cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) *
            cs_c2 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) := by ring
      have hid2 : 4 * (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) =
          4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s := by ring
      linarith only [hdiff, hp1, hp2, hp3, hid1, hid2]
    linarith only [h4_le]
  have hsq_le := Real.sqrt_le_sqrt hle_prod
  linarith only [hsq_le]

private theorem bandCoefficientNumeratorUpperBound
    (b : BandSpec)
    (hb : b.Valid)
    (u : ℝ)
    (s : ℝ)
    (hu0 : 0 < u)
    (hs0 : 0 ≤ s)
    (hs1 : s ≤ s_real b.dHiR)
    (hlam_pos : 0 < b.lamR)
    (hcL_pos : 0 < cL_real)
    (htm_pos : 0 < t_min_real)
    (ht_ge :
      let t : ℝ := √(1 - u ^ 2);
      t_min_real ≤ t)
    (ht_pos :
      let t : ℝ := √(1 - u ^ 2);
      0 < t)
    (ht_sq :
      let t : ℝ := √(1 - u ^ 2);
      t ^ 2 = 1 - u ^ 2)
    (hrml_pos : 0 < √(b.muR / b.lamR))
    (hgam_le :
      let gam : ℝ := s / (4 * cL_real) * (√(b.muR / b.lamR) * u);
      let gamM : ℝ := s_real b.dHiR / (4 * cL_real) * (√(b.muR / b.lamR) * u_max_real);
      gam ≤ gamM)
    (hal_prod_nn : 0 ≤ 4 * b.alR * (1 - b.alR))
    (hprod_id :
      let t : ℝ := √(1 - u ^ 2);
      let delta : ℝ := (1 - t) / (2 * b.lamR);
      let gam : ℝ := s / (4 * cL_real) * (√(b.muR / b.lamR) * u);
      1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s =
        2 * delta - 4 * b.alR * (1 - b.alR) * delta ^ 2 + (2 * gam) ^ 2 +
          2 * (2 * b.alR - 1) * delta * (2 * gam)) :
    let t : ℝ := √(1 - u ^ 2);
    1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s ≤
      bandBracket b * u ^ 2 := by
  let t : ℝ := √(1 - u ^ 2)
  let delta : ℝ := (1 - t) / (2 * b.lamR)
  let gam : ℝ := s / (4 * cL_real) * (√(b.muR / b.lamR) * u)
  let gamM : ℝ := s_real b.dHiR / (4 * cL_real) * (√(b.muR / b.lamR) * u_max_real)
  change t_min_real ≤ t at ht_ge
  change 0 < t at ht_pos
  change t ^ 2 = 1 - u ^ 2 at ht_sq
  change gam ≤ gamM at hgam_le
  change 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s =
    2 * delta - 4 * b.alR * (1 - b.alR) * delta ^ 2 + (2 * gam) ^ 2 +
      2 * (2 * b.alR - 1) * delta * (2 * gam) at hprod_id
  change 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s ≤
    bandBracket b * u ^ 2
  unfold bandBracket
  rw [hprod_id]
  have h2del_eq : 2 * delta = u ^ 2 / (b.lamR * (1 + t)) := by
    dsimp only [delta]
    have hpos1 : 0 < 1 + t := by linarith only [ht_pos]
    field_simp [hlam_pos.ne', hpos1.ne']
    have hid : (1 - t) * (1 + t) = 1 - t ^ 2 := by ring
    linarith only [hid, ht_sq]
  have h2del_le : 2 * delta ≤ (1 / (b.lamR * (1 + t_min_real))) * u ^ 2 := by
    rw [h2del_eq, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg u)
      (mul_pos hlam_pos (by linarith only [t_min_props.1]))
      (mul_le_mul_of_nonneg_left (by linarith only [ht_ge]) hlam_pos.le)
  have hneg_sq : 0 ≤ 4 * b.alR * (1 - b.alR) * delta ^ 2 :=
    mul_nonneg hal_prod_nn (sq_nonneg delta)
  have h2gam_le_u : 2 * gam ≤ (s_real b.dHiR / (2 * cL_real)) * Real.sqrt (b.muR / b.lamR) * u :=
    by
    have heq : 2 * gam = (s / (2 * cL_real)) * Real.sqrt (b.muR / b.lamR) * u := by
      dsimp only [gam]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs1 (by positivity)) hrml_pos.le)
      hu0.le
  have h2gam_sq : (2 * gam) ^ 2 ≤ (b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 * u ^ 2
    := by
    have hsq_le : (2 * gam) ^ 2 ≤
        ((s_real b.dHiR / (2 * cL_real)) * Real.sqrt (b.muR / b.lamR) * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2gam_le_u 2
    have hrhs : ((s_real b.dHiR / (2 * cL_real)) * Real.sqrt (b.muR / b.lamR) * u) ^ 2 =
        (b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 * u ^ 2 := by
      calc ((s_real b.dHiR / (2 * cL_real)) * Real.sqrt (b.muR / b.lamR) * u) ^ 2
          = (Real.sqrt (b.muR / b.lamR)) ^ 2 * (s_real b.dHiR / (2 * cL_real)) ^ 2 * u ^ 2 := by
            ring
        _ = (b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 * u ^ 2 := by
            rw [Real.sq_sqrt (div_pos hb.mu_pos hlam_pos).le]
    linarith only [hsq_le, hrhs]
  have hcross : 2 * (2 * b.alR - 1) * delta * (2 * gam) ≤
      ((2 * b.alR - 1) / (b.lamR * (1 + t_min_real))) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)) * u ^ 2 :=
          by
    have h2gam_max : 2 * gam ≤
        (s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real) := by
      have heq : 2 * gamM =
          (s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real) := by
        dsimp only [gamM]; ring
      linarith only [hgam_le, heq]
    have h1 : (2 * delta) * (2 * gam) ≤
        ((1 / (b.lamR * (1 + t_min_real))) * u ^ 2) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)) :=
      mul_le_mul h2del_le h2gam_max (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hb.al_gt_half] : 0 ≤ 2 * b.alR - 1)
    have hidL : (2 * b.alR - 1) * ((2 * delta) * (2 * gam)) =
        2 * (2 * b.alR - 1) * delta * (2 * gam) := by ring
    have hidR : (2 * b.alR - 1) * (((1 / (b.lamR * (1 + t_min_real))) * u ^ 2) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real))) =
        ((2 * b.alR - 1) / (b.lamR * (1 + t_min_real))) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)) * u ^ 2 :=
          by ring
    linarith only [h2, hidL, hidR]
  have hdist : (1 / (b.lamR * (1 + t_min_real)) +
      ((b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 +
        ((2 * b.alR - 1) / (b.lamR * (1 + t_min_real))) *
          ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)))) * u ^ 2
            =
      (1 / (b.lamR * (1 + t_min_real))) * u ^ 2 +
      (b.muR / b.lamR) * (s_real b.dHiR / (2 * cL_real)) ^ 2 * u ^ 2 +
      ((2 * b.alR - 1) / (b.lamR * (1 + t_min_real))) *
        ((s_real b.dHiR / (2 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)) * u ^ 2 :=
          by ring
  linarith only [h2del_le, hneg_sq, h2gam_sq, hcross, hdist]

private theorem band_cs_quad_lower {b : BandSpec} (hb : b.Valid)
    {kap u s c x : ℝ} (hkap0 : 0 ≤ kap)
    (hdeltaM : (1 - t_min_real) / (2 * b.lamR) < 1 / 2)
    (hc1m_pos : 0 < cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR))
    (hc2m0_pos : 0 < cs_c2 b.alR b.muR b.lamR t_min_real 0)
    (hbr_le : bandBracket b / bandDMin b ≤ (1 + kap) / (4 * b.lamR))
    (hu0 : 0 < u) (hu1 : u ≤ u_max_real)
    (hs0 : 0 ≤ s) (hs1 : s ≤ s_real b.dHiR)
    (hSc_nn : 0 ≤ S_iso c)
    (hmid_le : (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2 ≤ S_iso c) :
    let t := Real.sqrt (1 - u ^ 2)
    t ∈ Set.Ico (0 : ℝ) 1 ∧
    0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) ∧
    0 < cs_c2 b.alR b.muR b.lamR t 0 ∧
    -((S_iso c - (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2)) -
      ((1 + kap) / (4 * b.lamR)) * S_iso c * u ^ 2 +
      Real.sqrt (b.muR / b.lamR) * x * u ≤ Phi_sym_real b t s c x - S_iso c := by
  have _ := hkap0
  let t := Real.sqrt (1 - u ^ 2)
  have hlam_pos : 0 < b.lamR := hb.mu_pos.trans hb.mu_lt_lam
  have hcL_pos : 0 < cL_real := by unfold cL_real; norm_num
  have htm_pos : 0 < t_min_real := t_min_props.1
  have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
  have hu_sq_le : u ^ 2 ≤ u_max_real ^ 2 := pow_le_pow_left₀ hu0.le hu1 2
  have h1mu_pos : 0 < 1 - u ^ 2 := by
    have htm_sq := t_min_props.2.2.1
    have htm_sq_pos : 0 < t_min_real ^ 2 := sq_pos_of_pos htm_pos
    linarith only [hu_sq_le, htm_sq, htm_sq_pos]
  have ht_ge : t_min_real ≤ t := Real.sqrt_le_sqrt (by linarith only [hu_sq_le])
  have ht_pos : 0 < t := lt_of_lt_of_le t_min_props.1 ht_ge
  have ht_lt1 : t < 1 := by
    calc t = Real.sqrt (1 - u ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mu_pos.le (by linarith only [hu_sq_pos])
      _ = 1 := Real.sqrt_one
  have ht_sq : t ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1mu_pos.le
  have hc0_eq : cs_c0 b.muR b.lamR t = Real.sqrt (b.muR / b.lamR) * u := by
    unfold cs_c0
    rw [show 1 - t ^ 2 = u ^ 2 by linarith only [ht_sq], Real.sqrt_sq hu0.le]
  have hc0m_eq : cs_c0 b.muR b.lamR t_min_real = Real.sqrt (b.muR / b.lamR) * u_max_real := by
    unfold cs_c0; rw [t_min_props.2.2.2]
  have hrml_pos : 0 < Real.sqrt (b.muR / b.lamR) :=
    Real.sqrt_pos.mpr (div_pos hb.mu_pos hlam_pos)
  have hsHi_pos : 0 < s_real b.dHiR :=
    s_real_pos (lt_of_le_of_lt hb.dLo_nonneg hb.dLo_lt_dHi) (hb.dHi_le_max.trans (by norm_num))
  have hc1_sHi_ge : cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) ≤
      cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) := by
    have hdiff : cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) -
        cs_c1 b.alR b.muR b.lamR t_min_real (s_real b.dHiR) =
        b.alR * (t - t_min_real) / (2 * b.lamR) +
        (s_real b.dHiR / (4 * cL_real)) * Real.sqrt (b.muR / b.lamR) * (u_max_real - u) := by
      unfold cs_c1; rw [hc0_eq, hc0m_eq]; ring
    have h1 : 0 ≤ b.alR * (t - t_min_real) / (2 * b.lamR) :=
      div_nonneg (mul_nonneg (by linarith only [hb.al_gt_half]) (by linarith only [ht_ge])) (by
        positivity)
    have h2 : 0 ≤ (s_real b.dHiR / (4 * cL_real)) * Real.sqrt (b.muR / b.lamR) * (u_max_real - u) :=
      mul_nonneg (mul_nonneg (by positivity) hrml_pos.le) (by linarith only [hu1])
    linarith only [hdiff, h1, h2]
  have hc1_sHi_pos : 0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) :=
    lt_of_lt_of_le hc1m_pos hc1_sHi_ge
  have hc1_pos : 0 < cs_c1 b.alR b.muR b.lamR t s := by
    have hdiff : cs_c1 b.alR b.muR b.lamR t s - cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) =
        ((s_real b.dHiR - s) / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u) := by
      unfold cs_c1; rw [hc0_eq]; ring
    have hnn : 0 ≤ ((s_real b.dHiR - s) / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u) :=
      mul_nonneg (div_nonneg (by linarith only [hs1]) (by positivity)) (by positivity)
    linarith only [hdiff, hnn, hc1_sHi_pos]
  have hc2_0_ge : cs_c2 b.alR b.muR b.lamR t_min_real 0 ≤ cs_c2 b.alR b.muR b.lamR t 0 := by
    have hdiff : cs_c2 b.alR b.muR b.lamR t 0 - cs_c2 b.alR b.muR b.lamR t_min_real 0 =
        (1 - b.alR) * (t - t_min_real) / (2 * b.lamR) := by
      unfold cs_c2; ring
    have hnn : 0 ≤ (1 - b.alR) * (t - t_min_real) / (2 * b.lamR) :=
      div_nonneg (mul_nonneg (by linarith only [hb.al_lt_one]) (by linarith only [ht_ge])) (by
        positivity)
    linarith only [hdiff, hnn]
  have hc2_0_pos : 0 < cs_c2 b.alR b.muR b.lamR t 0 :=
    lt_of_lt_of_le hc2m0_pos hc2_0_ge
  have hc2_pos : 0 < cs_c2 b.alR b.muR b.lamR t s := by
    have hdiff : cs_c2 b.alR b.muR b.lamR t s - cs_c2 b.alR b.muR b.lamR t 0 =
        (s / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u) := by
      unfold cs_c2; rw [hc0_eq]; ring
    have hnn : 0 ≤ (s / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u) :=
      mul_nonneg (div_nonneg hs0 (by positivity)) (by positivity)
    linarith only [hdiff, hnn, hc2_0_pos]
  let delta := (1 - t) / (2 * b.lamR)
  let deltaM := (1 - t_min_real) / (2 * b.lamR)
  let gam := (s / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u)
  let gamM := (s_real b.dHiR / (4 * cL_real)) * (Real.sqrt (b.muR / b.lamR) * u_max_real)
  have hdelta_pos : 0 < delta := div_pos (by linarith only [ht_lt1]) (by positivity)
  have hdelta_le : delta ≤ deltaM :=
    div_le_div_of_nonneg_right (by linarith only [ht_ge]) (by positivity)
  have hgam_nn : 0 ≤ gam := mul_nonneg (div_nonneg hs0 (by positivity)) (by positivity)
  have hgam_le : gam ≤ gamM :=
    mul_le_mul (div_le_div_of_nonneg_right hs1 (by positivity))
      (mul_le_mul_of_nonneg_left hu1 hrml_pos.le) (by positivity) (by positivity)
  have hal_prod_nn : 0 ≤ 4 * b.alR * (1 - b.alR) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hb.al_gt_half]))
      (by linarith only [hb.al_lt_one])
  have hal_prod_le1 : 4 * b.alR * (1 - b.alR) ≤ 1 := by
    have hsq := sq_nonneg (2 * b.alR - 1)
    have hid : (2 * b.alR - 1) ^ 2 = 1 - 4 * b.alR * (1 - b.alR) := by ring
    linarith only [hsq, hid]
  have hprod_id : 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s =
      2 * delta - 4 * b.alR * (1 - b.alR) * delta ^ 2 + (2 * gam) ^ 2 +
      2 * (2 * b.alR - 1) * delta * (2 * gam) := by
    dsimp only [delta, gam]
    unfold cs_c1 cs_c2
    rw [hc0_eq]
    ring
  have h1m4_pos : 0 < 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s := by
    rw [hprod_id]
    have hsub : 4 * b.alR * (1 - b.alR) * delta ^ 2 ≤ delta ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg delta) hal_prod_le1
    have h4 : 0 ≤ (2 * gam) ^ 2 + 2 * (2 * b.alR - 1) * delta * (2 * gam) := by
      have : 0 < 2 * b.alR - 1 := by linarith only [hb.al_gt_half]
      positivity
    have hdel_lt : delta < 1 / 2 := lt_of_le_of_lt hdelta_le hdeltaM
    have h2d : 0 < 2 * delta - delta ^ 2 := by
      have hfac : 2 * delta - delta ^ 2 = delta * (2 - delta) := by ring
      rw [hfac]
      exact mul_pos hdelta_pos (by linarith only [hdel_lt])
    linarith only [hsub, h4, h2d]
  have h2sqrt_lt1 : 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) < 1
    := by
    calc 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)
        = Real.sqrt (4 * (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by
              norm_num)]]
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) (by
          have hid : 4 * (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) =
              4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s := by ring
          linarith only [h1m4_pos, hid])
      _ = 1 := Real.sqrt_one
  have hdMin_le : bandDMin b ≤
      1 + 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) := by
    exact bandCoefficientDenominatorLowerBound b hb u s hdeltaM hc0_eq hc0m_eq hdelta_pos hdelta_le
      hgam_nn hgam_le hal_prod_le1
  have h1m4_le : 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s ≤
      bandBracket b * u ^ 2 := by
    exact bandCoefficientNumeratorUpperBound b hb u s hu0 hs0 hs1 hlam_pos hcL_pos htm_pos ht_ge
      ht_pos ht_sq hrml_pos hgam_le hal_prod_nn hprod_id
  have h1m2_le : 1 - 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) ≤
      ((1 + kap) / (4 * b.lamR)) * u ^ 2 := by
    have hdMin_pos : 0 < bandDMin b := by unfold bandDMin; positivity
    have hconj : 1 - 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) =
        (1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) /
          (1 + 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) := by
      refine (eq_div_iff (by positivity)).mpr ?_
      calc (1 - 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) *
            (1 + 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s))
          = 1 - 4 * (Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) ^ 2
            := by ring
        _ = 1 - 4 * (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) := by
            rw [Real.sq_sqrt (mul_pos hc1_pos hc2_pos).le]
        _ = 1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s := by ring
    rw [hconj]
    calc (1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) /
            (1 + 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s))
        ≤ (1 - 4 * cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) / bandDMin b :=
          div_le_div_of_nonneg_left h1m4_pos.le hdMin_pos hdMin_le
      _ ≤ (bandBracket b * u ^ 2) / bandDMin b :=
          div_le_div_of_nonneg_right h1m4_le hdMin_pos.le
      _ = (bandBracket b / bandDMin b) * u ^ 2 := by ring
      _ ≤ ((1 + kap) / (4 * b.lamR)) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hbr_le (sq_nonneg u)
  refine ⟨⟨ht_pos.le, ht_lt1⟩, hc1_sHi_pos, hc2_0_pos, ?_⟩
  unfold Phi_sym_real
  rw [hc0_eq]
  have hdecomp : Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s) *
      (S_iso (c + x / 2) + S_iso (c - x / 2)) +
      Real.sqrt (b.muR / b.lamR) * u * x - S_iso c =
      -(2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) *
        (S_iso c - (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2) -
      (1 - 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) * S_iso c +
      Real.sqrt (b.muR / b.lamR) * x * u := by ring
  rw [hdecomp]
  have hdef_le :
      (2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) *
        (S_iso c - (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2) ≤
      1 * (S_iso c - (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2) :=
    mul_le_mul_of_nonneg_right h2sqrt_lt1.le (sub_nonneg.mpr hmid_le)
  have hloss_le :
      (1 - 2 * Real.sqrt (cs_c1 b.alR b.muR b.lamR t s * cs_c2 b.alR b.muR b.lamR t s)) * S_iso c ≤
      ((1 + kap) / (4 * b.lamR)) * u ^ 2 * S_iso c :=
    mul_le_mul_of_nonneg_right h1m2_le hSc_nn
  have hloss_comm : ((1 + kap) / (4 * b.lamR)) * u ^ 2 * S_iso c =
      ((1 + kap) / (4 * b.lamR)) * S_iso c * u ^ 2 := by ring
  linarith only [hdef_le, hloss_le, hloss_comm]

/-! ### Small-`x` Curvature Deficit Helper -/

private theorem small_x_curv_deficit {c x : ℝ}
    (hc_lo : 1 / 512 ≤ c) (hc_hi : c ≤ 1 / 2)
    (hx_pos : 0 < x) (hx_hi : x ≤ S_iso c / 500) :
    let M := (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2
    M ≤ S_iso c ∧ S_iso c - M ≤ K_eff_real * (x ^ 2 / S_iso c) := by
  obtain ⟨hkap_lt, hksup_ge, hsratio_pos, _⟩ := check1_global_props
  have hc_pos : 0 < c := by linarith
  have hSc_pos : 0 < S_iso c := S_iso_pos hc_pos (by linarith)
  have hSc_kap : S_iso c ≤ kap0_iso_real * c := S_iso_le_kap0_mul hc_pos.le (by linarith)
  have hx_lt_2c : x < 2 * c := by
    calc x ≤ S_iso c / 500 := hx_hi
      _ ≤ (kap0_iso_real * c) / 500 := by linarith
      _ = ((1 / 500) * kap0_iso_real) * c := by ring
      _ < 2 * c := mul_lt_mul_of_pos_right hkap_lt hc_pos
  have hcA_pos : 0 < c - x / 2 := by linarith
  have hcB_lt1 : c + x / 2 < 1 := by linarith
  obtain ⟨_, hconc_fn⟩ := S_iso_concaveOn
  have hconc := @hconc_fn
    (c + x / 2) ⟨by linarith, hcB_lt1.le⟩
    (c - x / 2) ⟨hcA_pos.le, by linarith⟩
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * (c + x / 2) + (1 / 2) * (c - x / 2) = c by ring] at hconc
  have hmid_le : (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2 ≤ S_iso c := by linarith
  have hSw_lower : ∀ w ∈ Set.Icc (c - x / 2) (c + x / 2),
      S_iso c * (1 - kap0_iso_real / 1000) ≤ S_iso w := by
    intro w hw
    have hScA_ge : S_iso c * (1 - kap0_iso_real / 1000) ≤ S_iso (c - x / 2) := by
      have hsub := S_iso_sub_le_kap0_mul hcA_pos.le (by linarith : c - x / 2 ≤ c) (by linarith)
      have hkap_pos : 0 < kap0_iso_real := kap0_iso_pos
      have hmul : kap0_iso_real * (c - (c - x / 2)) ≤ kap0_iso_real * (S_iso c / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) hkap_pos.le
      linarith
    have hScA_le_Sw : S_iso (c - x / 2) ≤ S_iso w := by
      by_cases hw_half : w ≤ 1 / 2
      · exact S_iso_strictMonoOn_left.monotoneOn ⟨hcA_pos.le, by linarith⟩ ⟨by linarith [hw.1],
        hw_half⟩ hw.1
      · rw [← S_iso_symm w]
        exact S_iso_strictMonoOn_left.monotoneOn ⟨hcA_pos.le, by linarith⟩
          ⟨by linarith [hw.2], by linarith⟩ (by linarith [hw.2])
    exact hScA_ge.trans hScA_le_Sw
  let K : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso}
  let L2 : ℝ := -(8 * K_eff_real / S_iso c)
  have htaylor := c11_taylor_lower (H := S_iso) (H' := S_iso_deriv) (H'' := S_iso_deriv2)
    (K := K) (cA := c - x / 2) (cB := c + x / 2) (L2 := L2) (by linarith)
    (fun w hw => (S_iso_hasDerivAt (lt_of_lt_of_le hcA_pos hw.1) (lt_of_le_of_lt hw.2
      hcB_lt1)).hasDerivWithinAt)
    (S_iso_deriv_continuousOn.mono (Set.Icc_subset_Icc hcA_pos.le hcB_lt1.le))
    (fun w hw hwK => by
      have hknot : ¬IsIsoKnot w := by
        intro hk
        apply hwK
        rcases hk with rfl | rfl | rfl | rfl <;> simp [K]
      refine ⟨S_iso_deriv_hasDerivAt (lt_trans hcA_pos hw.1) (lt_trans hw.2 hcB_lt1) hknot, ?_⟩
      have hceil := (S_iso_curv_ceiling (lt_trans hcA_pos hw.1) (lt_trans hw.2 hcB_lt1)
        hknot).trans hksup_ge
      have hSw_ge := hSw_lower w ⟨hw.1.le, hw.2.le⟩
      have hksup_pos : 0 < K_sup_real :=
        lt_of_lt_of_le (by have := rho_iso_gt_one; positivity) hksup_ge
      have hkeff_pos : 0 < K_eff_real := div_pos hksup_pos hsratio_pos
      dsimp only [L2]
      by_cases hsd_nn : -S_iso_deriv2 w ≤ 0
      · have : 0 ≤ 8 * K_eff_real / S_iso c := by positivity
        linarith
      · have hsd_pos : 0 < -S_iso_deriv2 w := not_le.mp hsd_nn
        have hm : (-S_iso_deriv2 w) * (S_iso c * (1 - kap0_iso_real / 1000)) / 8 ≤ K_sup_real := by
          have := mul_le_mul_of_nonneg_left hSw_ge hsd_pos.le
          linarith
        have hdiv : -S_iso_deriv2 w ≤ 8 * K_eff_real / S_iso c := by
          unfold K_eff_real
          rw [show 8 * (K_sup_real / (1 - kap0_iso_real / 1000)) / S_iso c =
              (8 * K_sup_real) / (S_iso c * (1 - kap0_iso_real / 1000)) by
                field_simp [hsratio_pos.ne', hSc_pos.ne']]
          refine (le_div_iff₀ (mul_pos hSc_pos hsratio_pos)).mpr ?_
          linarith
        linarith)
  have hcM : ((c - x / 2) + (c + x / 2)) / 2 = c := by ring
  have ht_hi := htaylor (c + x / 2) ⟨by linarith, le_rfl⟩
  have ht_lo := htaylor (c - x / 2) ⟨le_rfl, by linarith⟩
  rw [hcM] at ht_hi ht_lo
  refine ⟨hmid_le, ?_⟩
  have havg : S_iso c - (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2 ≤ -(L2 / 8) * x ^ 2 := by
    linarith
  have hL2_eq : -(L2 / 8) * x ^ 2 = K_eff_real * (x ^ 2 / S_iso c) := by
    dsimp only [L2]; ring
  linarith

/-- Proposition 4.2(1): Small-`x` regime (`c ∈ [1/512, 1/2]`, `0 < x ≤ S_iso c / 500`) across all 19
bands. -/
theorem check1_small_x_band (i : Fin 19) {s c x : ℝ} :
    let b := allBands.get (i.cast allBands_length.symm)
    0 ≤ s → s ≤ s_real b.dHiR →
    1 / 512 ≤ c → c ≤ 1 / 2 →
    0 < x → x ≤ S_iso c / 500 →
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) ∧
      0 < cs_c2 b.alR b.muR b.lamR t 0 ∧
      S_iso c < Phi_sym_real b t s c x := by
  intro b hs0 hs1 hc0 hc1 hx0 hx1
  have hb : b.Valid := band_valid i
  obtain ⟨⟨kap, hkap0, hdeltaM, hc1m_pos, hc2m0_pos, hbr_le, huChoice_le, hmargin⟩⟩ :=
    unpack_band_cert hb (checkSmallXBand_true i)
  have hlam_pos : 0 < b.lamR := hb.mu_pos.trans hb.mu_lt_lam
  have hSc_pos : 0 < S_iso c := S_iso_pos (by linarith) (by linarith)
  have h1kap_pos : 0 < 1 + kap := by linarith
  let u := 2 * Real.sqrt (b.lamR * b.muR) * x / ((1 + kap) * S_iso c)
  have hsqrt_pos : 0 < Real.sqrt (b.lamR * b.muR) :=
    Real.sqrt_pos.mpr (mul_pos hlam_pos hb.mu_pos)
  have hu_pos : 0 < u := div_pos (by positivity) (mul_pos h1kap_pos hSc_pos)
  have hu_le : u ≤ u_max_real := by
    have hx_rat : x / S_iso c ≤ 1 / 500 := (div_le_iff₀ hSc_pos).mpr (by linarith)
    calc u = (2 * Real.sqrt (b.lamR * b.muR) / (1 + kap)) * (x / S_iso c) := by
          dsimp only [u]; rw [div_mul_div_comm]
      _ ≤ (2 * Real.sqrt (b.lamR * b.muR) / (1 + kap)) * (1 / 500) :=
          mul_le_mul_of_nonneg_left hx_rat (by positivity)
      _ = 2 * Real.sqrt (b.lamR * b.muR) * (1 / 500) / (1 + kap) := by ring
      _ ≤ u_max_real := huChoice_le
  obtain ⟨hmid_le, hdef_le⟩ := small_x_curv_deficit hc0 hc1 hx0 hx1
  obtain ⟨ht_mem, hc1_pos, hc2_pos, hphi_ge⟩ :=
    band_cs_quad_lower hb hkap0 hdeltaM hc1m_pos hc2m0_pos hbr_le hu_pos hu_le hs0 hs1
      hSc_pos.le hmid_le
  refine ⟨Real.sqrt (1 - u ^ 2), ht_mem, hc1_pos, hc2_pos, ?_⟩
  have hsqrt_rel : Real.sqrt (b.lamR * b.muR) = b.lamR * Real.sqrt (b.muR / b.lamR) := by
    have h1 : b.lamR * b.muR = b.lamR ^ 2 * (b.muR / b.lamR) := by
      field_simp [hlam_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
  have hquad_eq :
      -((1 + kap) / (4 * b.lamR)) * S_iso c * u ^ 2 + Real.sqrt (b.muR / b.lamR) * x * u =
      (b.muR / (1 + kap)) * (x ^ 2 / S_iso c) := by
    dsimp only [u]
    rw [hsqrt_rel]
    set r := Real.sqrt (b.muR / b.lamR)
    have hr2 : r ^ 2 = b.muR / b.lamR := Real.sq_sqrt (div_pos hb.mu_pos hlam_pos).le
    have halg : -((1 + kap) / (4 * b.lamR)) * S_iso c *
        (2 * (b.lamR * r) * x / ((1 + kap) * S_iso c)) ^ 2 +
        r * x * (2 * (b.lamR * r) * x / ((1 + kap) * S_iso c)) =
        (b.lamR * r ^ 2 / (1 + kap)) * (x ^ 2 / S_iso c) := by
      field_simp [hlam_pos.ne', h1kap_pos.ne', hSc_pos.ne']
      ring
    rw [halg, hr2]
    have hbl : b.lamR * (b.muR / b.lamR) = b.muR := by field_simp [hlam_pos.ne']
    rw [hbl]
  have hpos_gain : 0 < (b.muR / (1 + kap) - K_eff_real) * (x ^ 2 / S_iso c) :=
    mul_pos (by linarith only [hmargin]) (div_pos (sq_pos_of_pos hx0) hSc_pos)
  linarith only [hphi_ge, hquad_eq, hdef_le, hpos_gain]

/-- Proposition 4.2(2): Linear half-collar (`c ∈ (0, 1/512]`, `0 < x ≤ 2c`) across all 19 bands. -/
theorem check1_half_collar_band (i : Fin 19) {s c x : ℝ} :
    let b := allBands.get (i.cast allBands_length.symm)
    0 ≤ s → s ≤ s_real b.dHiR →
    0 < c → c ≤ 1 / 512 →
    0 < x → x ≤ 2 * c →
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t (s_real b.dHiR) ∧
      0 < cs_c2 b.alR b.muR b.lamR t 0 ∧
      S_iso c < Phi_sym_real b t s c x := by
  intro b hs0 hs1 hc0 hc1 hx0 hx1
  have hb : b.Valid := band_valid i
  obtain ⟨⟨kap, hkap0, hdeltaM, hc1m_pos, hc2m0_pos, hbr_le, _, _⟩⟩ :=
    unpack_band_cert hb (checkSmallXBand_true i)
  have hlam_pos : 0 < b.lamR := hb.mu_pos.trans hb.mu_lt_lam
  have hSc_pos : 0 < S_iso c := S_iso_pos hc0 (by linarith)
  have h1kap_pos : 0 < 1 + kap := by linarith
  have hlin_c : S_iso c = kap0_iso_real * c :=
    S_iso_linear_collar hc0.le (by unfold a1_iso; linarith)
  have hlin_hi : S_iso (c + x / 2) = kap0_iso_real * (c + x / 2) :=
    S_iso_linear_collar (by linarith) (by unfold a1_iso; linarith)
  have hlin_lo : S_iso (c - x / 2) = kap0_iso_real * (c - x / 2) :=
    S_iso_linear_collar (by linarith) (by unfold a1_iso; linarith)
  have hmid_eq : (S_iso (c + x / 2) + S_iso (c - x / 2)) / 2 = S_iso c := by
    rw [hlin_c, hlin_hi, hlin_lo]; ring
  let u_star := 2 * Real.sqrt (b.lamR * b.muR) * x / ((1 + kap) * S_iso c)
  have hsqrt_pos : 0 < Real.sqrt (b.lamR * b.muR) :=
    Real.sqrt_pos.mpr (mul_pos hlam_pos hb.mu_pos)
  have hustar_pos : 0 < u_star := div_pos (by positivity) (mul_pos h1kap_pos hSc_pos)
  let u := min u_max_real u_star
  have hu_pos : 0 < u := lt_min (by unfold u_max_real; norm_num) hustar_pos
  have hu_le : u ≤ u_max_real := min_le_left _ _
  have hu_le_star : u ≤ u_star := min_le_right _ _
  obtain ⟨ht_mem, hc1_pos, hc2_pos, hphi_ge⟩ :=
    band_cs_quad_lower hb hkap0 hdeltaM hc1m_pos hc2m0_pos hbr_le hu_pos hu_le hs0 hs1
      hSc_pos.le hmid_eq.le
  refine ⟨Real.sqrt (1 - u ^ 2), ht_mem, hc1_pos, hc2_pos, ?_⟩
  rw [hmid_eq, sub_self, neg_zero] at hphi_ge
  have hsqrt_rel : Real.sqrt (b.lamR * b.muR) = b.lamR * Real.sqrt (b.muR / b.lamR) := by
    have h1 : b.lamR * b.muR = b.lamR ^ 2 * (b.muR / b.lamR) := by
      field_simp [hlam_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
  have hustar_id : ((1 + kap) / (4 * b.lamR)) * S_iso c * u_star =
      (1 / 2) * Real.sqrt (b.muR / b.lamR) * x := by
    dsimp only [u_star]
    rw [hsqrt_rel]
    field_simp [hlam_pos.ne', h1kap_pos.ne', hSc_pos.ne']
    ring
  have hquad_le : ((1 + kap) / (4 * b.lamR)) * S_iso c * u ^ 2 ≤
      (1 / 2) * Real.sqrt (b.muR / b.lamR) * x * u := by
    calc ((1 + kap) / (4 * b.lamR)) * S_iso c * u ^ 2
        = (((1 + kap) / (4 * b.lamR)) * S_iso c * u) * u := by ring
      _ ≤ (((1 + kap) / (4 * b.lamR)) * S_iso c * u_star) * u :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_le_star (by positivity)) hu_pos.le
      _ = (1 / 2) * Real.sqrt (b.muR / b.lamR) * x * u := by rw [hustar_id]
  have hrml_pos : 0 < Real.sqrt (b.muR / b.lamR) :=
    Real.sqrt_pos.mpr (div_pos hb.mu_pos hlam_pos)
  have hlin_pos : 0 < (1 / 2) * Real.sqrt (b.muR / b.lamR) * x * u := by positivity
  linarith only [hphi_ge, hquad_le, hlin_pos]

end YuHalf.Profile
