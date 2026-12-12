/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Duality.Coefficients
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Eval
public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import LeanPool.YuHalfStability.YuHalf.Profile.YTableSound
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `YuHalf.Duality.Check4Helpers`: Analytic & Ball-Soundness Helpers for `Check4`

Private support module imported only by `YuHalf.Duality.Check4`:
1. Analytic regularity of `S_iso`, `S_iso_deriv`, and `S_iso_deriv2` on `[0, 1]`.
2. General base-point `C^{1,1}` quadratic Taylor lower bound `c11_taylor_lower_at`.
3. Exact dyadic ball invariants (`ExactBall`, `C4Cover_sound_exact`) and soundness of
   `quadMinSym`, `evalHLinePairPos`, `checkC4Leaf`, `C4StripHolds`, and `C4StripListHolds`.
-/

@[expose] public section

namespace YuHalf.Duality.Check4Helpers

open Filter Topology
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable
open YuHalf.Cert.Check4Eval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality

/-! ## 1. Analytic Regularity of `S_iso`, `S_iso_deriv`, and `S_iso_deriv2` -/

theorem S_iso_hasDerivWithinAt_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt S_iso (S_iso_deriv u) (Set.Icc 0 1) u := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · have hd0 : S_iso_deriv 0 = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left a1_iso; norm_num
    rw [hd0]
    have hlin : HasDerivWithinAt (fun x : ℝ => kap0_iso_real * x) kap0_iso_real (Set.Icc 0 1) 0 :=
      by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul kap0_iso_real).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_zero]; ring)
    have hnhds : Set.Iio a1_iso ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by unfold a1_iso; norm_num)
    refine Filter.eventually_inf_principal.mpr ((Filter.eventually_of_mem hnhds) fun x hx hxI => ?_)
    exact S_iso_linear_collar hxI.1 (le_of_lt hx)
  · rcases hu.2.eq_or_lt with rfl | hu1
    · have hd1 : S_iso_deriv 1 = -kap0_iso_real := by
        unfold S_iso_deriv S_iso_deriv_left a1_iso; norm_num
      rw [hd1]
      have hlin : HasDerivWithinAt (fun x : ℝ => kap0_iso_real * (1 - x))
          (-kap0_iso_real) (Set.Icc 0 1) 1 := by
        have h := (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).const_mul
          kap0_iso_real).hasDerivWithinAt (s := Set.Icc 0 1)
        exact h.congr_deriv (by ring)
      refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_one]; ring)
      have hnhds : Set.Ioi (1 - a1_iso) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by unfold a1_iso; norm_num)
      refine Filter.eventually_inf_principal.mpr ((Filter.eventually_of_mem hnhds) fun x hx hxI =>
        ?_)
      have h1mx0 : 0 ≤ 1 - x := by linarith [hxI.2]
      have h1mx1 : 1 - x ≤ a1_iso := by change 1 - a1_iso < x at hx; linarith
      rw [← S_iso_symm x, S_iso_linear_collar h1mx0 h1mx1]
    · exact (S_iso_hasDerivAt hu0 hu1).hasDerivWithinAt

private theorem erfInt_real_hasDerivAt (e : ℝ) :
    HasDerivAt erfInt_real (Real.exp (-(e ^ 2))) e := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) :=
    Real.continuous_exp.comp (continuous_pow 2).neg
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem e_iso_half : e_iso (1 / 2) = 0 := by
  have hS := S_iso_half
  unfold S_iso S_iso_left a1_iso a2_iso at hS
  norm_num at hS
  unfold Y_iso at hS
  have hexp : -(e_iso (1 / 2)) ^ 2 = 0 := Real.exp_injective (by rw [hS, Real.exp_zero])
  nlinarith [sq_nonneg (e_iso (1 / 2))]

private theorem Y_iso_deriv_half : Y_iso_deriv (1 / 2) = 0 := by
  unfold Y_iso_deriv
  rw [e_iso_half]
  ring

private theorem e_iso_continuousOn : ContinuousOn e_iso (Set.Icc a1_iso (1 / 2)) := by
  have hY : ContinuousOn Y_iso (Set.Icc a1_iso (1 / 2)) :=
    fun x hx => (Y_iso_hasDerivAt hx.1 hx.2).continuousWithinAt
  have hcomp : ContinuousOn (fun x => Real.sqrt (-Real.log (Y_iso x))) (Set.Icc a1_iso (1 / 2)) :=
    Real.continuous_sqrt.comp_continuousOn ((hY.log fun _ _ => (Real.exp_pos _).ne').neg)
  refine hcomp.congr fun x hx => ?_
  dsimp only
  unfold Y_iso
  rw [Real.log_exp, neg_neg, Real.sqrt_sq (e_iso_spec hx.1 hx.2).1.1]

private theorem e_iso_hasDerivWithinAt {c : ℝ} (hc : c ∈ Set.Icc a1_iso (1 / 2)) :
    HasDerivWithinAt e_iso (-Real.sqrt Real.pi / Y_iso c) (Set.Icc a1_iso (1 / 2)) c := by
  set I := Set.Icc a1_iso (1 / 2)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have he_ne : ∀ y ∈ I \ {c}, e_iso y ≠ e_iso c := by
    intro y hy heq
    have hyI : y ∈ I := hy.1
    have hne : y ≠ c := hy.2
    have h1 := (e_iso_spec hyI.1 hyI.2).2
    have h2 := (e_iso_spec hc.1 hc.2).2
    rw [heq] at h1
    have : (Real.sqrt Real.pi / 2) * (1 - 2 * y) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
      h1.symm.trans h2
    have hmul : Real.sqrt Real.pi * (y - c) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0)
  have he_tendsto : Tendsto e_iso (𝓝[I \ {c}] c) (𝓝[≠] (e_iso c)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (e_iso_continuousOn c hc).mono Set.sdiff_subset
    · exact eventually_nhdsWithin_of_forall fun y hy => he_ne y hy
  have herf_slope : Tendsto (fun y => slope erfInt_real (e_iso c) (e_iso y))
      (𝓝[I \ {c}] c) (𝓝 (Y_iso c)) := by
    have hd : HasDerivAt erfInt_real (Y_iso c) (e_iso c) := erfInt_real_hasDerivAt (e_iso c)
    exact hd.tendsto_slope.comp he_tendsto
  have hquot : Tendsto (fun y => -Real.sqrt Real.pi / slope erfInt_real (e_iso c) (e_iso y))
      (𝓝[I \ {c}] c) (𝓝 (-Real.sqrt Real.pi / Y_iso c)) :=
    tendsto_const_nhds.div herf_slope (Real.exp_pos _).ne'
  refine hquot.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
  have hyI : y ∈ I := hy.1
  have hne : y - c ≠ 0 := sub_ne_zero.mpr hy.2
  have hene : e_iso y - e_iso c ≠ 0 := sub_ne_zero.mpr (he_ne y hy)
  have herf_diff : erfInt_real (e_iso y) - erfInt_real (e_iso c) = -Real.sqrt Real.pi * (y - c) :=
    by
    rw [(e_iso_spec hyI.1 hyI.2).2, (e_iso_spec hc.1 hc.2).2]; ring
  have hnum_ne : -Real.sqrt Real.pi * (y - c) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hspi.ne') hne
  rw [slope_def_field, slope_def_field, herf_diff]
  field_simp [hne, hene, hnum_ne]

private theorem Y_iso_deriv_hasDerivWithinAt {c : ℝ} (hc : c ∈ Set.Icc a1_iso (1 / 2)) :
    HasDerivWithinAt Y_iso_deriv (-(2 * Real.pi) / Y_iso c) (Set.Icc a1_iso (1 / 2)) c := by
  unfold Y_iso_deriv
  have h := (e_iso_hasDerivWithinAt hc).const_mul (2 * Real.sqrt Real.pi)
  refine h.congr_deriv ?_
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc 2 * Real.sqrt Real.pi * (-Real.sqrt Real.pi / Y_iso c)
      = -(2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) / Y_iso c := by ring
    _ = -(2 * Real.pi) / Y_iso c := by rw [hsq]

theorem S_iso_deriv_continuous : Continuous S_iso_deriv := by
  have hYd_cont : ContinuousOn Y_iso_deriv (Set.Icc a1_iso (1 / 2)) :=
    e_iso_continuousOn.const_mul (2 * Real.sqrt Real.pi)
  set Y_ext : ℝ → ℝ := fun c => Y_iso_deriv (min (1 / 2) (max a1_iso c))
  have hclamp_cont : Continuous (fun c : ℝ => min (1 / 2) (max a1_iso c)) :=
    continuous_const.min (continuous_const.max continuous_id)
  have hclamp_mem : ∀ c : ℝ, min (1 / 2) (max a1_iso c) ∈ Set.Icc a1_iso (1 / 2) := by
    intro c
    have ha1 : a1_iso ≤ 1 / 2 := by unfold a1_iso; norm_num
    exact ⟨le_min ha1 (le_max_left _ _), min_le_left _ _⟩
  have hYext_cont : Continuous Y_ext := hYd_cont.comp_continuous hclamp_cont hclamp_mem
  set f_mid : ℝ → ℝ := fun c =>
    if c ≤ a2_iso then kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_ext c) else Y_ext c
  have hf_mid_cont : Continuous f_mid := by
    refine Continuous.if_le ?_ hYext_cont continuous_id continuous_const fun x hx => ?_
    · exact continuous_const.sub (continuous_const.mul (continuous_const.sub hYext_cont))
    · subst hx
      have hcl : Y_ext a2_iso = Y_iso_deriv a2_iso := by
        dsimp [Y_ext]; unfold a1_iso a2_iso; norm_num
      rw [hcl]; unfold kap0_iso_real; ring
  set f_left : ℝ → ℝ := fun c => if c ≤ a1_iso then kap0_iso_real else f_mid c
  have hf_left_cont : Continuous f_left := by
    refine Continuous.if_le continuous_const hf_mid_cont continuous_id continuous_const fun x hx =>
      ?_
    subst hx
    dsimp [f_mid, Y_ext]
    have ha12 : a1_iso ≤ a2_iso := by unfold a1_iso a2_iso; norm_num
    have ha1h : a1_iso ≤ 1 / 2 := by unfold a1_iso; norm_num
    rw [ite_eq_left ha12, max_self, min_eq_right ha1h]
    ring
  have hleft_eq : Set.EqOn S_iso_deriv_left f_left (Set.Iic (1 / 2)) := by
    intro c hc
    change c ≤ 1 / 2 at hc
    unfold S_iso_deriv_left
    dsimp [f_left, f_mid, Y_ext]
    split_ifs with h1 h2
    · rfl
    · have ha1c : a1_iso ≤ c := le_of_not_ge h1
      rw [max_eq_right ha1c, min_eq_right hc]
    · have ha1c : a1_iso ≤ c := le_of_not_ge h1
      rw [max_eq_right ha1c, min_eq_right hc]
  have hleft_contOn : ContinuousOn S_iso_deriv_left (Set.Iic (1 / 2)) :=
    hf_left_cont.continuousOn.congr hleft_eq
  have hright_contOn : ContinuousOn (fun c => -S_iso_deriv_left (1 - c))
      {c : ℝ | (1 / 2 : ℝ) ≤ c} := by
    refine (hleft_contOn.comp (continuous_const.sub continuous_id).continuousOn ?_).neg
    intro c hc
    change 1 / 2 ≤ c at hc
    change 1 - c ≤ 1 / 2
    linarith
  unfold S_iso_deriv
  refine continuous_if_le continuous_id continuous_const hleft_contOn hright_contOn fun x hx => ?_
  subst hx
  have hhalf : S_iso_deriv_left (1 / 2) = 0 := by
    unfold S_iso_deriv_left a1_iso a2_iso
    norm_num
    exact Y_iso_deriv_half
  norm_num [hhalf]

private theorem S_iso_deriv_symm (c : ℝ) : S_iso_deriv (1 - c) = -S_iso_deriv c := by
  unfold S_iso_deriv
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · have h1 : ¬ (1 - c ≤ 1 / 2) := by linarith
    rw [ite_eq_right h1, ite_eq_left hlt.le, sub_sub_cancel]
  · have hhalf : S_iso_deriv_left (1 / 2) = 0 := by
      unfold S_iso_deriv_left a1_iso a2_iso; norm_num; exact Y_iso_deriv_half
    norm_num [hhalf]
  · have h1 : 1 - c ≤ 1 / 2 := by linarith
    have h2 : ¬ (c ≤ 1 / 2) := by linarith
    rw [ite_eq_left h1, ite_eq_right h2, neg_neg]

private theorem S_iso_hasDeriv2_left_lt_half {u : ℝ}
    (hu0 : 0 < u) (huh : u < 1 / 2) (hknot : ¬IsIsoKnot u) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 u) u := by
  let _ := hu0
  have hnot1 : u ≠ a1_iso := fun h => hknot (Or.inl h)
  have hnot2 : u ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  rcases lt_trichotomy u a1_iso with hlt1 | rfl | hgt1
  · have hd2 : S_iso_deriv2 u = 0 := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [ite_eq_left huh.le, ite_eq_left hlt1]
    rw [hd2]
    have hconst : HasDerivAt (fun _ : ℝ => kap0_iso_real) 0 u := hasDerivAt_const u kap0_iso_real
    refine hconst.congr_of_eventuallyEq ?_
    have hnhds : Set.Iio a1_iso ∈ 𝓝 u := Iio_mem_nhds hlt1
    refine (Filter.eventually_of_mem hnhds) fun x hx => ?_
    change x < a1_iso at hx
    have hxh : x ≤ 1 / 2 := hx.le.trans (by unfold a1_iso; norm_num)
    unfold S_iso_deriv S_iso_deriv_left
    rw [ite_eq_left hxh, ite_eq_left hx.le]
  · exact absurd rfl hnot1
  · rcases lt_trichotomy u a2_iso with hlt2 | rfl | hgt2
    · have hd2 : S_iso_deriv2 u = -(2 * Real.pi * rho_iso_real) / Y_iso u := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        rw [ite_eq_left huh.le, ite_eq_right (not_lt.mpr hgt1.le), ite_eq_left hlt2]
      rw [hd2]
      have huI : u ∈ Set.Icc a1_iso (1 / 2) := ⟨hgt1.le, huh.le⟩
      have hI_nhds : Set.Icc a1_iso (1 / 2) ∈ 𝓝 u := Icc_mem_nhds hgt1 huh
      have hYd : HasDerivAt Y_iso_deriv (-(2 * Real.pi) / Y_iso u) u :=
        (Y_iso_deriv_hasDerivWithinAt huI).hasDerivAt hI_nhds
      have hfn : HasDerivAt
          (fun x => kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv x))
          (-(2 * Real.pi * rho_iso_real) / Y_iso u) u := by
        have h1 := ((hasDerivAt_const u (Y_iso_deriv a1_iso)).sub hYd).const_mul rho_iso_real
        have h2 := (hasDerivAt_const u kap0_iso_real).sub h1
        exact h2.congr_deriv (by ring)
      refine hfn.congr_of_eventuallyEq ?_
      have hnhds : Set.Ioo a1_iso a2_iso ∈ 𝓝 u := Ioo_mem_nhds hgt1 hlt2
      refine (Filter.eventually_of_mem hnhds) fun x hx => ?_
      have hxh : x ≤ 1 / 2 := hx.2.le.trans (by unfold a2_iso; norm_num)
      unfold S_iso_deriv S_iso_deriv_left
      rw [ite_eq_left hxh, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le]
    · exact absurd rfl hnot2
    · have hd2 : S_iso_deriv2 u = -(2 * Real.pi) / Y_iso u := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        rw [ite_eq_left huh.le, ite_eq_right (not_lt.mpr hgt1.le),
          ite_eq_right (not_lt.mpr hgt2.le)]
      rw [hd2]
      have huI : u ∈ Set.Icc a1_iso (1 / 2) := ⟨hgt1.le, huh.le⟩
      have hI_nhds : Set.Icc a1_iso (1 / 2) ∈ 𝓝 u := Icc_mem_nhds hgt1 huh
      have hYd : HasDerivAt Y_iso_deriv (-(2 * Real.pi) / Y_iso u) u :=
        (Y_iso_deriv_hasDerivWithinAt huI).hasDerivAt hI_nhds
      refine hYd.congr_of_eventuallyEq ?_
      have hnhds : Set.Ioo a2_iso (1 / 2) ∈ 𝓝 u := Ioo_mem_nhds hgt2 huh
      refine (Filter.eventually_of_mem hnhds) fun x hx => ?_
      have hx1 : ¬ (x ≤ a1_iso) := not_le.mpr (lt_trans (by unfold a1_iso a2_iso; norm_num) hx.1)
      unfold S_iso_deriv S_iso_deriv_left
      rw [ite_eq_left hx.2.le, ite_eq_right hx1, ite_eq_right (not_le.mpr hx.1)]

theorem S_iso_hasDeriv2_off_knots {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hknot : ¬IsIsoKnot u) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 u) u := by
  rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
  · exact S_iso_hasDeriv2_left_lt_half hu0 hlt hknot
  · have hd2 : S_iso_deriv2 (1 / 2) = -(2 * Real.pi) / Y_iso (1 / 2) := by
      unfold S_iso_deriv2 S_iso_deriv2_left a1_iso a2_iso; norm_num
    rw [hd2]
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc a1_iso (1 / 2) :=
      ⟨by unfold a1_iso; norm_num, le_rfl⟩
    have hYd : HasDerivWithinAt Y_iso_deriv (-(2 * Real.pi) / Y_iso (1 / 2))
        (Set.Icc a1_iso (1 / 2)) (1 / 2) :=
      Y_iso_deriv_hasDerivWithinAt hhalf_mem
    have hLeft : HasDerivWithinAt S_iso_deriv (-(2 * Real.pi) / Y_iso (1 / 2))
        (Set.Iic (1 / 2)) (1 / 2) := by
      have hsub : HasDerivWithinAt Y_iso_deriv (-(2 * Real.pi) / Y_iso (1 / 2))
          (Set.Iic (1 / 2)) (1 / 2) :=
        hYd.mono_of_mem_nhdsWithin (by
          rw [mem_nhdsWithin]
          exact ⟨Set.Ioi a1_iso, isOpen_Ioi, by unfold a1_iso; norm_num,
            fun x hx => ⟨hx.1.le, hx.2⟩⟩)
      refine hsub.congr_of_eventuallyEq ?_ (by
        unfold S_iso_deriv S_iso_deriv_left a1_iso a2_iso; norm_num)
      have hnhds : Set.Ioi a2_iso ∈ 𝓝 (1 / 2 : ℝ) := Ioi_mem_nhds (by unfold a2_iso; norm_num)
      refine Filter.eventually_inf_principal.mpr ((Filter.eventually_of_mem hnhds) fun x hx hxle =>
        ?_)
      change a2_iso < x at hx
      change x ≤ 1 / 2 at hxle
      have hx1 : ¬ (x ≤ a1_iso) := not_le.mpr (lt_trans (by unfold a1_iso a2_iso; norm_num) hx)
      unfold S_iso_deriv S_iso_deriv_left
      rw [ite_eq_left hxle, ite_eq_right hx1, ite_eq_right (not_le.mpr hx)]
    have hRight : HasDerivWithinAt S_iso_deriv (-(2 * Real.pi) / Y_iso (1 / 2))
        (Set.Ici (1 / 2)) (1 / 2) := by
      have hrefl : HasDerivWithinAt (fun x : ℝ => 1 - x) (-1) (Set.Ici (1 / 2)) (1 / 2) :=
        ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).hasDerivWithinAt
      have hLeft' : HasDerivWithinAt S_iso_deriv (-(2 * Real.pi) / Y_iso (1 / 2))
          (Set.Iic (1 / 2)) (1 - (1 / 2 : ℝ)) := by norm_num; exact hLeft
      have hcomp := (hLeft'.comp (1 / 2) hrefl (fun x hx => by
        change 1 / 2 ≤ x at hx; change 1 - x ≤ 1 / 2; linarith)).neg
      have hcomp' := hcomp.congr_deriv (show -((-(2 * Real.pi) / Y_iso (1 / 2)) * (-1)) =
        -(2 * Real.pi) / Y_iso (1 / 2) by ring)
      exact hcomp'.congr (fun x _ => by dsimp; rw [S_iso_deriv_symm, neg_neg])
        (by dsimp; rw [S_iso_deriv_symm, neg_neg])
    have hunion := hLeft.union hRight
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have h1mu0 : 0 < 1 - u := by linarith
    have h1muh : 1 - u < 1 / 2 := by linarith
    have hknot' : ¬IsIsoKnot (1 - u) := by
      intro hk
      rcases hk with h | h | h | h
      · exact hknot (Or.inr (Or.inr (Or.inr (by linarith))))
      · exact hknot (Or.inr (Or.inr (Or.inl (by linarith))))
      · exact hknot (Or.inr (Or.inl (by linarith)))
      · exact hknot (Or.inl (by linarith))
    have hd_mirror := S_iso_hasDeriv2_left_lt_half h1mu0 h1muh hknot'
    have hrefl : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    have hcomp := (hd_mirror.comp u hrefl).neg
    have hd2_eq : -((S_iso_deriv2 (1 - u)) * (-1)) = S_iso_deriv2 u := by
      have hring : -((S_iso_deriv2 (1 - u)) * (-1)) = S_iso_deriv2 (1 - u) := by ring
      rw [hring]
      unfold S_iso_deriv2
      rw [ite_eq_left h1muh.le, ite_eq_right (not_le.mpr hgt)]
    exact (hcomp.congr_deriv hd2_eq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp; rw [S_iso_deriv_symm, neg_neg])

/-! ## 2. General Base-Point `C^{1,1}` Quadratic Taylor Lower Bound (`c11_taylor_lower_at`) -/

private theorem monotoneOn_of_deriv_nonneg_off_finset (f f' : ℝ → ℝ) :
    ∀ (n : ℕ) (K : Finset ℝ), K.card = n → ∀ {a b : ℝ},
      ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ K → HasDerivAt f (f' x) x ∧ 0 ≤ f' x) →
      MonotoneOn f (Set.Icc a b) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hcard a b hf_cont hderiv
    by_cases hex : ∃ k ∈ K, k ∈ Set.Ioo a b
    · obtain ⟨k, hkK, hk_oo⟩ := hex
      set K' := K.erase k
      have hlt : K'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hkK
      have hmL : MonotoneOn f (Set.Icc a k) := by
        refine ih K'.card hlt K' rfl
          (hf_cont.mono (Set.Icc_subset_Icc_right hk_oo.2.le)) (fun x hx hxK' => ?_)
        have hxk : x ≠ k := ne_of_lt hx.2
        have hxK : x ∉ K := fun hm => hxK' (Finset.mem_erase.mpr ⟨hxk, hm⟩)
        exact hderiv x ⟨hx.1, lt_trans hx.2 hk_oo.2⟩ hxK
      have hmR : MonotoneOn f (Set.Icc k b) := by
        refine ih K'.card hlt K' rfl
          (hf_cont.mono (Set.Icc_subset_Icc_left hk_oo.1.le)) (fun x hx hxK' => ?_)
        have hxk : x ≠ k := ne_of_gt hx.1
        have hxK : x ∉ K := fun hm => hxK' (Finset.mem_erase.mpr ⟨hxk, hm⟩)
        exact hderiv x ⟨lt_trans hk_oo.1 hx.1, hx.2⟩ hxK
      intro x hx y hy hxy
      rcases le_total y k with hyk | hky
      · exact hmL ⟨hx.1, hxy.trans hyk⟩ ⟨hy.1, hyk⟩ hxy
      · rcases le_total k x with hkx | hxk
        · exact hmR ⟨hkx, hx.2⟩ ⟨hky, hy.2⟩ hxy
        · exact (hmL ⟨hx.1, hxk⟩ ⟨hk_oo.1.le, le_rfl⟩ hxk).trans
            (hmR ⟨le_rfl, hk_oo.2.le⟩ ⟨hky, hy.2⟩ hky)
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b) hf_cont ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hxK : x ∉ K := fun hm => hex ⟨x, hm, hx⟩
        exact (hderiv x hx hxK).1.hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxK : x ∉ K := fun hm => hex ⟨x, hm, hx⟩
        exact (hderiv x hx hxK).2

theorem c11_taylor_lower_at {H H' H'' : ℝ → ℝ} {K : Finset ℝ} {cA cB c0 L2 : ℝ}
    (hc0 : c0 ∈ Set.Icc cA cB)
    (hC1 : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt H (H' x) (Set.Icc cA cB) x)
    (hH'_cont : ContinuousOn H' (Set.Icc cA cB))
    (hC2 : ∀ x ∈ Set.Ioo cA cB, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x) :
    ∀ c ∈ Set.Icc cA cB,
      H c0 + H' c0 * (c - c0) + (L2 / 2) * (c - c0) ^ 2 ≤ H c := by
  set φ : ℝ → ℝ := fun x => H' x - L2 * x
  have hφ_cont : ContinuousOn φ (Set.Icc cA cB) :=
    hH'_cont.sub (continuous_const.mul continuous_id).continuousOn
  have hφ_mono : MonotoneOn φ (Set.Icc cA cB) := by
    refine monotoneOn_of_deriv_nonneg_off_finset φ (fun x => H'' x - L2) K.card K rfl hφ_cont
      fun x hx hxK => ?_
    obtain ⟨hd, hle⟩ := hC2 x hx hxK
    refine ⟨(hd.sub ((hasDerivAt_id x).const_mul L2)).congr_deriv (by ring), by linarith⟩
  set R : ℝ → ℝ := fun x => H x - (H c0 + H' c0 * (x - c0) + (L2 / 2) * (x - c0) ^ 2)
  set R' : ℝ → ℝ := fun x => H' x - H' c0 - L2 * (x - c0)
  have hR_deriv : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt R (R' x) (Set.Icc cA cB) x := by
    intro x hx
    have hsub : HasDerivAt (fun y : ℝ => y - c0) 1 x :=
      ((hasDerivAt_id x).sub_const c0)
    have hlin : HasDerivAt (fun y : ℝ => H' c0 * (y - c0)) (H' c0) x :=
      (hsub.const_mul (H' c0)).congr_deriv (by ring)
    have hquad : HasDerivAt (fun y : ℝ => (L2 / 2) * (y - c0) ^ 2) (L2 * (x - c0)) x := by
      have hpow : HasDerivAt (fun y : ℝ => (y - c0) ^ 2) (2 * (x - c0)) x := by
        convert hsub.fun_pow 2 using 1
        norm_num
      exact (hpow.const_mul (L2 / 2)).congr_deriv (by ring)
    have hpoly : HasDerivWithinAt
        (fun y : ℝ => H c0 + H' c0 * (y - c0) + (L2 / 2) * (y - c0) ^ 2)
        (H' c0 + L2 * (x - c0)) (Set.Icc cA cB) x :=
      (((hasDerivAt_const x (H c0)).add hlin).add hquad).hasDerivWithinAt.congr_deriv (by ring)
    exact ((hC1 x hx).sub hpoly).congr_deriv (by dsimp [R']; ring)
  have hR_cont : ContinuousOn R (Set.Icc cA cB) :=
    fun x hx => (hR_deriv x hx).continuousWithinAt
  have hR_c0 : R c0 = 0 := by dsimp [R]; ring
  intro c hc
  suffices h0 : 0 ≤ R c by dsimp [R] at h0; linarith
  rcases le_total c0 c with hc0c | hcc0
  · have hmonoR : MonotoneOn R (Set.Icc c0 cB) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := R') (convex_Icc c0 cB)
        (hR_cont.mono (Set.Icc_subset_Icc_left hc0.1)) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Icc cA cB := ⟨hc0.1.trans hx.1.le, hx.2.le⟩
        exact (hR_deriv x hxI).mono (by rw [interior_Icc]; exact fun y hy =>
          ⟨hc0.1.trans hy.1.le, hy.2.le⟩)
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Icc cA cB := ⟨hc0.1.trans hx.1.le, hx.2.le⟩
        have hle := hφ_mono hc0 hxI hx.1.le
        dsimp [φ, R'] at hle ⊢
        linarith
    rw [← hR_c0]
    exact hmonoR ⟨le_rfl, hc0.2⟩ ⟨hc0c, hc.2⟩ hc0c
  · have hmonoNegR : MonotoneOn (fun x => -R x) (Set.Icc cA c0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => -R' x) (convex_Icc cA c0)
        (hR_cont.mono (Set.Icc_subset_Icc_right hc0.2)).neg ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Icc cA cB := ⟨hx.1.le, hx.2.le.trans hc0.2⟩
        exact ((hR_deriv x hxI).mono (by rw [interior_Icc]; exact fun y hy =>
          ⟨hy.1.le, hy.2.le.trans hc0.2⟩)).neg
      · intro x hx
        rw [interior_Icc] at hx
        have hxI : x ∈ Set.Icc cA cB := ⟨hx.1.le, hx.2.le.trans hc0.2⟩
        have hle := hφ_mono hxI hc0 hx.2.le
        dsimp [φ, R'] at hle ⊢
        linarith
    have hle := hmonoNegR ⟨hc.1, hcc0⟩ ⟨hc0.1, le_rfl⟩ hcc0
    dsimp only at hle
    linarith [hR_c0]

/-! ## 3. Exact Dyadic Balls, `C4Cover_sound_exact`, and `quadMinSym_sound` -/

def ExactBall (a : B) : Prop := a.ok = true ∧ a.R = 0

theorem ExactBall.rad_zero {a : B} (ha : ExactBall a) : a.rad = 0 := by
  unfold B.rad; rw [ha.2]; simp

theorem ExactBall.lbOf_eq {a : B} (ha : ExactBall a) : a.lbOf = a.mid := by
  unfold B.lbOf; rw [ha.rad_zero]; ring

theorem ExactBall.ubOf_eq {a : B} (ha : ExactBall a) : a.ubOf = a.mid := by
  unfold B.ubOf; rw [ha.rad_zero]; ring

theorem ExactBall.bmem_mid {a : B} (ha : ExactBall a) : Bmem a a.mid := by
  rw [Bmem_iff_Icc, ha.lbOf_eq, ha.ubOf_eq]
  exact fun _ => ⟨le_rfl, le_rfl⟩

theorem ExactBall.eq_mid {a : B} {v : ℝ} (ha : ExactBall a) (hv : Bmem a v) : v = a.mid := by
  have h := (Bmem_iff_Icc a v).mp hv ha.1
  rw [ha.lbOf_eq, ha.ubOf_eq] at h
  linarith

theorem ExactBall.midPt {a b : B} (ha : ExactBall a) (hb : ExactBall b) :
    ExactBall (B.midPt a b) := by
  refine ⟨?_, rfl⟩
  rw [(B.midPt_spec a b).1, ha.1, hb.1]
  rfl

theorem midPt_mid_bounds {a b : B} (hab : a.mid ≤ b.mid) :
    a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM_le_R : (a.M : ℝ) ≤ (b.M : ℝ) := by
    unfold B.mid at hab
    have := (div_le_div_iff_of_pos_right hS).mp hab
    linarith
  have hM_le : a.M ≤ b.M := by exact_mod_cast hM_le_R
  have hmidM : (B.midPt a b).M = (a.M + b.M) / 2 := by
    change Nat.shiftRight (a.M + b.M) 1 = (a.M + b.M) / 2
    rw [show Nat.shiftRight (a.M + b.M) 1 = (a.M + b.M) / 2 ^ 1 from
      Nat.shiftRight_eq_div_pow (a.M + b.M) 1]
    rfl
  have hnat : a.M ≤ (a.M + b.M) / 2 ∧ (a.M + b.M) / 2 ≤ b.M := by omega
  have hR1 : (a.M : ℝ) ≤ ((B.midPt a b).M : ℝ) := by rw [hmidM]; exact_mod_cast hnat.1
  have hR2 : ((B.midPt a b).M : ℝ) ≤ (b.M : ℝ) := by rw [hmidM]; exact_mod_cast hnat.2
  unfold B.mid
  exact ⟨div_le_div_of_nonneg_right (by linarith) hS.le,
         div_le_div_of_nonneg_right (by linarith) hS.le⟩

theorem evalC4Tree_sound_exact {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cLo cHi thLo thHi cA cB thA thB : B} {t : C4Tree}
    (hcA : ExactBall cA) (hcB : ExactBall cB)
    (hthA : ExactBall thA) (hthB : ExactBall thB)
    (hcOrd : cLo.mid ≤ cA.mid ∧ cA.mid ≤ cB.mid ∧ cB.mid ≤ cHi.mid)
    (hthOrd : thLo.mid ≤ thA.mid ∧ thA.mid ≤ thB.mid ∧ thB.mid ≤ thHi.mid)
    (hEval : evalC4Tree leafFn cA cB thA thB t = true)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      ExactBall xA → ExactBall xB → ExactBall tA → ExactBall tB →
      (cLo.mid ≤ xA.mid ∧ xA.mid ≤ xB.mid ∧ xB.mid ≤ cHi.mid) →
      (thLo.mid ≤ tA.mid ∧ tA.mid ≤ tB.mid ∧ tB.mid ≤ thHi.mid) →
      leafFn xA xB tA tB u1N u2N = true →
      (xA.mid ≤ c ∧ c ≤ xB.mid) → (tA.mid ≤ th ∧ th ≤ tB.mid) → P c th) :
    ∀ c th, (cA.mid ≤ c ∧ c ≤ cB.mid) → (thA.mid ≤ th ∧ th ≤ thB.mid) → P c th := by
  induction t generalizing cA cB thA thB with
  | lf u1N u2N =>
    intro c th hc hth
    exact hLeaf cA cB thA thB u1N u2N c th hcA hcB hthA hthB hcOrd hthOrd hEval hc hth
  | spC l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    have hcM := hcA.midPt hcB
    obtain ⟨hm1, hm2⟩ := midPt_mid_bounds hcOrd.2.1
    intro c th hc hth
    rcases le_total c (B.midPt cA cB).mid with hle | hge
    · exact ihL hcA hcM hthA hthB ⟨hcOrd.1, hm1, hm2.trans hcOrd.2.2⟩ hthOrd hEval.1
        c th ⟨hc.1, hle⟩ hth
    · exact ihR hcM hcB hthA hthB ⟨hcOrd.1.trans hm1, hm2, hcOrd.2.2⟩ hthOrd hEval.2
        c th ⟨hge, hc.2⟩ hth
  | spT l r ihL ihR =>
    simp only [evalC4Tree, band_eq_true_iff] at hEval
    have hthM := hthA.midPt hthB
    obtain ⟨hm1, hm2⟩ := midPt_mid_bounds hthOrd.2.1
    intro c th hc hth
    rcases le_total th (B.midPt thA thB).mid with hle | hge
    · exact ihL hcA hcB hthA hthM hcOrd ⟨hthOrd.1, hm1, hm2.trans hthOrd.2.2⟩ hEval.1
        c th hc ⟨hth.1, hle⟩
    · exact ihR hcA hcB hthM hthB hcOrd ⟨hthOrd.1.trans hm1, hm2, hthOrd.2.2⟩ hEval.2
        c th hc ⟨hge, hth.2⟩

theorem C4Cover_sound_exact {leafFn : B → B → B → B → Nat → Nat → Bool}
    {P : ℝ → ℝ → Prop}
    {cLo cHi thLo thHi cA cB thA thB : B}
    (hCov : C4Cover leafFn cA cB thA thB)
    (hcA : ExactBall cA) (hcB : ExactBall cB)
    (hthA : ExactBall thA) (hthB : ExactBall thB)
    (hcOrd : cLo.mid ≤ cA.mid ∧ cA.mid ≤ cB.mid ∧ cB.mid ≤ cHi.mid)
    (hthOrd : thLo.mid ≤ thA.mid ∧ thA.mid ≤ thB.mid ∧ thB.mid ≤ thHi.mid)
    (hLeaf : ∀ xA xB tA tB u1N u2N c th,
      ExactBall xA → ExactBall xB → ExactBall tA → ExactBall tB →
      (cLo.mid ≤ xA.mid ∧ xA.mid ≤ xB.mid ∧ xB.mid ≤ cHi.mid) →
      (thLo.mid ≤ tA.mid ∧ tA.mid ≤ tB.mid ∧ tB.mid ≤ thHi.mid) →
      leafFn xA xB tA tB u1N u2N = true →
      (xA.mid ≤ c ∧ c ≤ xB.mid) → (tA.mid ≤ th ∧ th ≤ tB.mid) → P c th) :
    ∀ c th, (cA.mid ≤ c ∧ c ≤ cB.mid) → (thA.mid ≤ th ∧ th ≤ thB.mid) → P c th := by
  induction hCov with
  | tree t hEval =>
    exact evalC4Tree_sound_exact hcA hcB hthA hthB hcOrd hthOrd hEval hLeaf
  | spC _ _ ihL ihR =>
    have hcM := hcA.midPt hcB
    obtain ⟨hm1, hm2⟩ := midPt_mid_bounds hcOrd.2.1
    intro c th hc hth
    rcases le_total c (B.midPt _ _).mid with hle | hge
    · exact ihL hcA hcM hthA hthB ⟨hcOrd.1, hm1, hm2.trans hcOrd.2.2⟩ hthOrd c th ⟨hc.1, hle⟩ hth
    · exact ihR hcM hcB hthA hthB ⟨hcOrd.1.trans hm1, hm2, hcOrd.2.2⟩ hthOrd c th ⟨hge, hc.2⟩ hth
  | spT _ _ ihL ihR =>
    have hthM := hthA.midPt hthB
    obtain ⟨hm1, hm2⟩ := midPt_mid_bounds hthOrd.2.1
    intro c th hc hth
    rcases le_total th (B.midPt _ _).mid with hle | hge
    · exact ihL hcA hcB hthA hthM hcOrd ⟨hthOrd.1, hm1, hm2.trans hthOrd.2.2⟩ c th hc ⟨hth.1, hle⟩
    · exact ihR hcA hcB hthM hthB hcOrd ⟨hthOrd.1.trans hm1, hm2, hthOrd.2.2⟩ c th hc ⟨hge, hth.2⟩

private theorem mk_ok (m r : Nat) (k : Bool) : (B.mk m r k).ok = k := rfl
private theorem mulR_ok (a b : B) (k : Bool) : (B.mulR a b k).ok = k := rfl

private theorem fromNonnegBounds_eq (lo hi : Nat) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : Nat) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k (mk_ok _ _ _) (fromNonnegBounds_ok _ _ k))

private theorem mul_eq (a b : B) :
    B.mul a b =
      bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
        (B.mulNonnegR a b (band a.ok b.ok))
        (B.mulR a b (band a.ok b.ok)) := rfl

private theorem B_mul_ok_iff (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq a b)).trans
    (bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok a b _) (mulR_ok a b _))

private theorem B_min_ok_iff (a b : B) : (B.min a b).ok = band a.ok b.ok := rfl
private theorem B_add_ok_iff (a b : B) : (B.add a b).ok = band a.ok b.ok := rfl
private theorem B_pos_ok {a : B} (h : B.pos a = true) : a.ok = true := (band_eq_true_iff.mp h).1

private theorem quadMinSym_l2_ok {h0 h1 l2 h : B}
    (hpos : B.pos (quadMinSym h0 h1 l2 h) = true) : l2.ok = true := by
  have hok : (quadMinSym h0 h1 l2 h).ok = true := B_pos_ok hpos
  unfold quadMinSym at hok
  dsimp only [] at hok
  have hbest_ok : (B.min (B.add (B.sub h0 (B.mul h1 h)) (B.mul (B.div l2 B.two) (B.sq h)))
                         (B.add (B.add h0 (B.mul h1 h)) (B.mul (B.div l2 B.two) (B.sq h)))).ok =
                           true := by
    rcases hp : B.pos (B.div l2 B.two) with _ | _ <;> rw [hp] at hok
    · rw [bsel_false] at hok
      rcases hnp : B.nonpos (B.div l2 B.two) with _ | _ <;> rw [hnp] at hok
      · rw [bsel_false, B_min_ok_iff] at hok
        exact (band_eq_true_iff.mp hok).1
      · rw [bsel_true] at hok; exact hok
    · rw [bsel_true] at hok
      rcases hb : bor (B.lt (B.div (B.neg h1) l2) (B.neg h)) (B.lt h (B.div (B.neg h1) l2)) with _
        | _ <;>
        rw [hb] at hok
      · rw [bsel_false, B_min_ok_iff] at hok
        exact (band_eq_true_iff.mp hok).1
      · rw [bsel_true] at hok; exact hok
  rw [B_min_ok_iff] at hbest_ok
  have hvL_ok := (band_eq_true_iff.mp hbest_ok).1
  rw [B_add_ok_iff] at hvL_ok
  have hq2h2_ok := (band_eq_true_iff.mp hvL_ok).2
  rw [B_mul_ok_iff] at hq2h2_ok
  have hq2_ok : (B.div l2 B.two).ok = true := (band_eq_true_iff.mp hq2h2_ok).1
  unfold B.div at hq2_ok
  rw [B_mul_ok_iff] at hq2_ok
  exact (band_eq_true_iff.mp hq2_ok).1

theorem quadMinSym_sound {h0B h1B l2B hB : B} {h0 h1 l2 h t : ℝ}
    (hh0 : Bmem h0B h0) (hh1 : Bmem h1B h1) (hl2 : Bmem l2B l2) (hh : Bmem hB h)
    (hh_nn : 0 ≤ h) (ht : -h ≤ t ∧ t ≤ h) :
    ∃ y : ℝ, Bmem (quadMinSym h0B h1B l2B hB) y ∧
      y ≤ h0 + h1 * t + (l2 / 2) * t ^ 2 := by
  unfold quadMinSym
  dsimp only []
  let P : ℝ → ℝ := fun u => h0 + h1 * u + (l2 / 2) * u ^ 2
  have hq2 : Bmem (B.div l2B B.two) (l2 / 2) := Bmem_div hl2 Bmem_two
  have hq2h2 : Bmem (B.mul (B.div l2B B.two) (B.sq hB)) ((l2 / 2) * h ^ 2) :=
    Bmem_mul hq2 (Bmem_sq hh)
  have hvL_eq : (h0 - h1 * h) + (l2 / 2) * h ^ 2 = P (-h) := by dsimp only [P]; ring
  have hvL : Bmem (B.add (B.sub h0B (B.mul h1B hB)) (B.mul (B.div l2B B.two) (B.sq hB))) (P (-h))
    := by
    rw [← hvL_eq]; exact Bmem_add (Bmem_sub hh0 (Bmem_mul hh1 hh)) hq2h2
  have hvR : Bmem (B.add (B.add h0B (B.mul h1B hB)) (B.mul (B.div l2B B.two) (B.sq hB))) (P h) :=
    Bmem_add (Bmem_add hh0 (Bmem_mul hh1 hh)) hq2h2
  let bestB := B.min (B.add (B.sub h0B (B.mul h1B hB)) (B.mul (B.div l2B B.two) (B.sq hB)))
                     (B.add (B.add h0B (B.mul h1B hB)) (B.mul (B.div l2B B.two) (B.sq hB)))
  have hbest : Bmem bestB (min (P (-h)) (P h)) := Bmem_min hvL hvR
  rcases hpos : B.pos (B.div l2B B.two) with _ | _
  · rw [bsel_false]
    rcases hnp : B.nonpos (B.div l2B B.two) with _ | _
    · rw [bsel_false]
      have htIv : Bmem (B.hull (B.neg hB) hB) t :=
        Bmem_hull (Bmem_neg hh) hh
          ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_right _ _)⟩
      have hPt_eq : h0 + t * (h1 + (l2 / 2) * t) = P t := by dsimp only [P]; ring
      have hPt : Bmem (B.add h0B (B.mul (B.hull (B.neg hB) hB)
          (B.add h1B (B.mul (B.div l2B B.two) (B.hull (B.neg hB) hB))))) (P t) := by
        rw [← hPt_eq]
        exact Bmem_add hh0 (Bmem_mul htIv (Bmem_add hh1 (Bmem_mul hq2 htIv)))
      exact ⟨min (min (P (-h)) (P h)) (P t), Bmem_min hbest hPt, min_le_right _ _⟩
    · rw [bsel_true]
      have hq2_np : l2 / 2 ≤ 0 := B.nonpos_sound hnp hq2
      refine ⟨min (P (-h)) (P h), hbest, ?_⟩
      change min (P (-h)) (P h) ≤ P t
      rcases ht.1.eq_or_lt with rfl | hlt_lo
      · exact min_le_left _ _
      · rcases ht.2.eq_or_lt with rfl | hlt_hi
        · exact min_le_right _ _
        · by_contra hlt
          rw [not_le] at hlt
          have h1 : P t < P (-h) := lt_of_lt_of_le hlt (min_le_left _ _)
          have h2 : P t < P h := lt_of_lt_of_le hlt (min_le_right _ _)
          have hid : (P t - P (-h)) * (h - t) + (P t - P h) * (t + h) =
              (-(l2 / 2)) * (t + h) * (h - t) * (2 * h) := by
            dsimp only [P]; ring
          have hrhs : 0 ≤ (-(l2 / 2)) * (t + h) * (h - t) * (2 * h) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hq2_np]) (by linarith only
              [hlt_lo]))
              (by linarith only [hlt_hi])) (by linarith only [hh_nn])
          have hn1 : (P t - P (-h)) * (h - t) < 0 :=
            mul_neg_of_neg_of_pos (by linarith only [h1]) (by linarith only [hlt_hi])
          have hn2 : (P t - P h) * (t + h) < 0 :=
            mul_neg_of_neg_of_pos (by linarith only [h2]) (by linarith only [hlt_lo])
          linarith only [hid, hrhs, hn1, hn2]
  · rw [bsel_true]
    have hq2_pos : 0 < l2 / 2 := B.pos_sound hpos hq2
    have hl2_pos : 0 < l2 := by linarith only [hq2_pos]
    let tvB := B.div (B.neg h1B) l2B
    let tv := -h1 / l2
    have htv : Bmem tvB tv := Bmem_div (Bmem_neg hh1) hl2
    have hvert : ∀ u : ℝ, P u = (h0 - h1 ^ 2 / (2 * l2)) + (l2 / 2) * (u - tv) ^ 2 := by
      intro u
      have hl2_ne : l2 ≠ 0 := hl2_pos.ne'
      have h2l2_ne : (2 : ℝ) * l2 ≠ 0 := mul_ne_zero two_ne_zero hl2_ne
      apply mul_right_cancel₀ h2l2_ne
      have hsub : (u - tv) * l2 = u * l2 + h1 := by
        dsimp only [tv]
        calc (u - -h1 / l2) * l2 = u * l2 - (-h1 / l2 * l2) := by ring
          _ = u * l2 - -h1 := by rw [div_mul_cancel₀ _ hl2_ne]
          _ = u * l2 + h1 := by ring
      have hsq_term : (l2 / 2) * (u - tv) ^ 2 * (2 * l2) = (u * l2 + h1) ^ 2 := by
        calc (l2 / 2) * (u - tv) ^ 2 * (2 * l2)
            = ((u - tv) * l2) ^ 2 := by ring
          _ = (u * l2 + h1) ^ 2 := by rw [hsub]
      have hdiv_term : (h1 ^ 2 / (2 * l2)) * (2 * l2) = h1 ^ 2 :=
        div_mul_cancel₀ _ h2l2_ne
      dsimp only [P]
      calc (h0 + h1 * u + l2 / 2 * u ^ 2) * (2 * l2)
          = h0 * (2 * l2) - h1 ^ 2 + (u * l2 + h1) ^ 2 := by ring
        _ = h0 * (2 * l2) - (h1 ^ 2 / (2 * l2)) * (2 * l2) +
            (l2 / 2) * (u - tv) ^ 2 * (2 * l2) := by rw [hdiv_term, hsq_term]
        _ = (h0 - h1 ^ 2 / (2 * l2) + l2 / 2 * (u - tv) ^ 2) * (2 * l2) := by ring
    rcases hbor : bor (B.lt (B.div (B.neg h1B) l2B) (B.neg hB))
                      (B.lt hB (B.div (B.neg h1B) l2B)) with _ | _
    · rw [bsel_false]
      have hvtx : Bmem (B.sub h0B (B.div (B.sq h1B) (B.mul B.two l2B)))
          (h0 - h1 ^ 2 / (2 * l2)) :=
        Bmem_sub hh0 (Bmem_div (Bmem_sq hh1) (Bmem_mul Bmem_two hl2))
      refine ⟨min (min (P (-h)) (P h)) (h0 - h1 ^ 2 / (2 * l2)), Bmem_min hbest hvtx, ?_⟩
      have hle : h0 - h1 ^ 2 / (2 * l2) ≤ P t := by
        rw [hvert t]
        have hmul : 0 ≤ (l2 / 2) * (t - tv) ^ 2 := mul_nonneg hq2_pos.le (sq_nonneg (t - tv))
        linarith only [hmul]
      exact (min_le_right _ _).trans hle
    · rw [bsel_true]
      refine ⟨min (P (-h)) (P h), hbest, ?_⟩
      rcases bor_eq_true_iff.mp hbor with hlt1 | hlt2
      · have htv_lt : tv < -h := B.lt_sound hlt1 htv (Bmem_neg hh)
        have hsq_le : (-h - tv) ^ 2 ≤ (t - tv) ^ 2 := by nlinarith only [htv_lt, ht.1]
        have hPle : P (-h) ≤ P t := by
          rw [hvert (-h), hvert t]
          nlinarith only [hq2_pos, hsq_le]
        exact (min_le_left _ _).trans hPle
      · have htv_gt : h < tv := B.lt_sound hlt2 hh htv
        have hsq_le : (h - tv) ^ 2 ≤ (t - tv) ^ 2 := by nlinarith only [htv_gt, ht.2]
        have hPle : P h ≤ P t := by
          rw [hvert h, hvert t]
          nlinarith only [hq2_pos, hsq_le]
        exact (min_le_right _ _).trans hPle

/-! ## 4. Soundness of `evalHLinePairPos`, `checkC4Leaf`, `C4StripHolds`, and `C4BandHolds` -/

open Classical in
private theorem certifiedLineCurvature (cA cB d2C alphaX aB bB d2PB d2MB : B)
    (alXR beXR aR bR c0R : ℝ) (haB : Bmem aB aR) (hbB : Bmem bB bR)
    (halX_deg : alXR = 2 → beXR = 0)
    (hd2C_fn : ∀ u ∈ Set.Icc cA.mid cB.mid, ¬IsIsoKnot u → Bmem d2C (S_iso_deriv2 u))
    (hd2PB_fn : ∀
      u ∈
        Set.Icc (cA.mid + (alXR * cA.mid + beXR) / 2)
          (cB.mid + (alXR * cB.mid + beXR) / 2),
      ¬IsIsoKnot u → Bmem d2PB (S_iso_deriv2 u))
    (hd2MB_fn : ∀
      u ∈
        Set.Icc (cA.mid - (alXR * cA.mid + beXR) / 2)
          (cB.mid - (alXR * cB.mid + beXR) / 2),
      ¬IsIsoKnot u → Bmem d2MB (S_iso_deriv2 u)) :
    let cAR : ℝ := cA.mid;
    let cBR : ℝ := cB.mid;
    let xLine : ℝ → ℝ := fun c => alXR * c + beXR;
    let uPlus : ℝ → ℝ := fun c => c + xLine c / 2;
    let uMinus : ℝ → ℝ := fun c => c - xLine c / 2;
    let spR : ℝ := 1 + alXR / 2;
    let smR : ℝ := 1 - alXR / 2;
    ∀ (_hal2 : alXR ≤ 2),
    ∀ (_hsp_pos : 0 < spR),
    ∀ (_hcDom1 : 1 / 512 ≤ cAR),
    ∀ (_hcDom2 : cBR ≤ 1 / 2),
    ∀ (_huP_bounds : ∀ c ∈ Set.Icc cAR cBR,
      0 < uPlus c ∧ uPlus c < 1 ∧ uPlus cAR ≤ uPlus c ∧ uPlus c ≤ uPlus cBR),
    ∀ (_huM_bounds : ∀ c ∈ Set.Icc cAR cBR,
      0 ≤ uMinus c ∧
        uMinus c < 1 ∧ uMinus cAR ≤ uMinus c ∧ uMinus c ≤ uMinus cBR),
    ∀ (_hcA_mem : cAR ∈ Set.Icc cAR cBR),
    let H' : ℝ → ℝ := fun c =>
      aR * (spR * S_iso_deriv (uPlus c)) +
            bR * (smR * S_iso_deriv (uMinus c)) +
          c0R * alXR -
        S_iso_deriv c;
    ∀ (_hBM_sp : Bmem (B.one.add (alphaX.div B.two)) spR),
    ∀ (_hBM_sm : Bmem (B.one.sub (alphaX.div B.two)) smR),
    let rawL2B : B := ((aB.mul ((B.one.add (alphaX.div B.two)).sq.mul d2PB)).add
          (bB.mul ((B.one.sub (alphaX.div B.two)).sq.mul d2MB))).sub
      d2C;
    ∀ (_hraw_ok : rawL2B.ok = true),
    let L2 : ℝ := rawL2B.lbOf;
    let knots4 : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso};
    ∀ (_hmem_knots4 : ∀ (u : ℝ), IsIsoKnot u ↔ u ∈ knots4),
    let K : Finset ℝ := knots4 ∪ Finset.image (fun k => (k - beXR / 2) / spR) knots4 ∪
      Finset.image (fun k => (k + beXR / 2) / smR) knots4;
    let H'' : ℝ → ℝ := fun c =>
      aR * (spR ^ 2 * S_iso_deriv2 (uPlus c)) +
          bR *
            (smR ^ 2 *
              if alXR = 2 then S_iso_deriv2 0 else S_iso_deriv2 (uMinus c)) -
        S_iso_deriv2 c;
    ∀ x ∈ Set.Ioo cAR cBR, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x := by
  intro cAR cBR xLine uPlus uMinus spR smR hal2 hsp_pos hcDom1 hcDom2 huP_bounds huM_bounds
    hcA_mem H' hBM_sp hBM_sm rawL2B hraw_ok L2 knots4 hmem_knots4 K H'' x ⟨hx1, hx2⟩ hxK
  have hx_cc : x ∈ Set.Icc cAR cBR := ⟨hx1.le, hx2.le⟩
  have hx_nk : ¬IsIsoKnot x := fun hk => hxK (Finset.mem_union_left _
    (Finset.mem_union_left _ ((hmem_knots4 x).mp hk)))
  have hx0 : 0 < x := by linarith only [hcDom1, hx1]
  have hx1' : x < 1 := by linarith only [hx2, hcDom2]
  have hd2_Sc : HasDerivAt S_iso_deriv (S_iso_deriv2 x) x :=
    S_iso_hasDeriv2_off_knots hx0 hx1' hx_nk
  have hBM_d2Cx : Bmem d2C (S_iso_deriv2 x) := hd2C_fn x hx_cc hx_nk
  have huP_nk : ¬IsIsoKnot (uPlus x) := by
    intro hk
    have hmk := (hmem_knots4 (uPlus x)).mp hk
    have hx_eq : (uPlus x - beXR / 2) / spR = x := by
      rw [div_eq_iff hsp_pos.ne']
      dsimp only [uPlus, xLine, spR]; ring
    exact hxK (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨uPlus x, hmk, hx_eq⟩)))
  have hd_uPx : HasDerivAt uPlus spR x := by
    have hd_xL : HasDerivAt xLine alXR x := by
      simpa [xLine] using ((hasDerivAt_id x).const_mul alXR).add_const beXR
    exact (hasDerivAt_id x).add (hd_xL.div_const 2)
  have hd2_SP : HasDerivAt (fun c => aR * (spR * S_iso_deriv (uPlus c)))
      (aR * (spR ^ 2 * S_iso_deriv2 (uPlus x))) x := by
    have hc1 := (S_iso_hasDeriv2_off_knots (huP_bounds x hx_cc).1
      (huP_bounds x hx_cc).2.1 huP_nk).comp x hd_uPx
    exact ((hc1.const_mul spR).const_mul aR).congr_deriv (by ring)
  have hBM_d2Px : Bmem d2PB (S_iso_deriv2 (uPlus x)) :=
    hd2PB_fn (uPlus x) ⟨(huP_bounds x hx_cc).2.2.1, (huP_bounds x hx_cc).2.2.2⟩ huP_nk
  have hM_term : HasDerivAt (fun c => bR * (smR * S_iso_deriv (uMinus c)))
        (bR * (smR ^ 2 * (if alXR = 2 then S_iso_deriv2 0 else S_iso_deriv2 (uMinus x)))) x ∧
      Bmem d2MB (if alXR = 2 then S_iso_deriv2 0 else S_iso_deriv2 (uMinus x)) := by
    rcases hal2.eq_or_lt with hal_eq2 | hal_lt2
    · rw [ite_eq_left hal_eq2]
      have hbe0 : beXR = 0 := halX_deg hal_eq2
      have hsm0 : smR = 0 := by dsimp only [smR]; rw [hal_eq2]; ring
      have huMA0 : uMinus cAR = 0 := by dsimp only [uMinus, xLine]; rw [hal_eq2, hbe0]; ring
      have huMB0 : uMinus cBR = 0 := by dsimp only [uMinus, xLine]; rw [hal_eq2, hbe0]; ring
      have hfn0 : (fun c => bR * (smR * S_iso_deriv (uMinus c))) = fun _ => 0 := by
        funext c; rw [hsm0]; ring
      have hval0 : bR * (smR ^ 2 * S_iso_deriv2 0) = 0 := by rw [hsm0]; ring
      have hnk0 : ¬IsIsoKnot 0 := by
        unfold IsIsoKnot a1_iso a2_iso; norm_num
      refine ⟨by rw [hfn0, hval0]; exact hasDerivAt_const x 0, ?_⟩
      exact hd2MB_fn 0 ⟨le_of_eq huMA0, le_of_eq huMB0.symm⟩ hnk0
    · rw [ite_eq_right hal_lt2.ne]
      have hsm_pos : 0 < smR := by change 0 < 1 - alXR / 2; linarith only [hal_lt2]
      have huM_pos : 0 < uMinus x := by
        have h0 : 0 ≤ uMinus cAR := (huM_bounds cAR hcA_mem).1
        have hdiff : uMinus x - uMinus cAR = smR * (x - cAR) := by
          dsimp only [uMinus, xLine, smR]; ring
        nlinarith only [h0, hdiff, hsm_pos, hx1]
      have huM_nk : ¬IsIsoKnot (uMinus x) := by
        intro hk
        have hmk := (hmem_knots4 (uMinus x)).mp hk
        have hx_eq : (uMinus x + beXR / 2) / smR = x := by
          rw [div_eq_iff hsm_pos.ne']
          dsimp only [uMinus, xLine, smR]; ring
        exact hxK (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨uMinus x, hmk, hx_eq⟩))
      have hd_uMx : HasDerivAt uMinus smR x := by
        have hd_xL : HasDerivAt xLine alXR x := by
          simpa [xLine] using ((hasDerivAt_id x).const_mul alXR).add_const beXR
        exact (hasDerivAt_id x).sub (hd_xL.div_const 2)
      have hd2_SM : HasDerivAt (fun c => bR * (smR * S_iso_deriv (uMinus c)))
          (bR * (smR ^ 2 * S_iso_deriv2 (uMinus x))) x := by
        have hc1 := (S_iso_hasDeriv2_off_knots huM_pos
          (huM_bounds x hx_cc).2.1 huM_nk).comp x hd_uMx
        exact ((hc1.const_mul smR).const_mul bR).congr_deriv (by ring)
      exact ⟨hd2_SM, hd2MB_fn (uMinus x) ⟨(huM_bounds x hx_cc).2.2.1, (huM_bounds x hx_cc).2.2.2⟩
        huM_nk⟩
  have hd_H' : HasDerivAt H' (H'' x) x := by
    have h1 := ((hd2_SP.add hM_term.1).add (hasDerivAt_const x (c0R * alXR))).sub hd2_Sc
    exact h1.congr_deriv (by dsimp only [H'']; ring)
  have hBM_raw : Bmem rawL2B (H'' x) :=
    Bmem_sub (Bmem_add (Bmem_mul haB (Bmem_mul (Bmem_sq hBM_sp) hBM_d2Px))
                       (Bmem_mul hbB (Bmem_mul (Bmem_sq hBM_sm) hM_term.2))) hBM_d2Cx
  have hL2_le : L2 ≤ H'' x := ((Bmem_iff_Icc rawL2B (H'' x)).mp hBM_raw hraw_ok).1
  exact ⟨hd_H', hL2_le⟩

private theorem evalHLineSingle_sound
    {cA cB cM hC scM sdcM d2C alphaX betaX aB bB c0B supMB sdupMB sumMB sdumMB d2PB d2MB : B}
    {alXR beXR aR bR c0R : ℝ}
    (hcM : ExactBall cM)
    (hcAB : cA.mid ≤ cM.mid ∧ cM.mid ≤ cB.mid)
    (hcDom : 1 / 512 ≤ cA.mid ∧ cB.mid ≤ 1 / 2)
    (hhC : Bmem hC (max (cB.mid - cM.mid) (cM.mid - cA.mid)))
    (hscM : Bmem scM (S_iso cM.mid))
    (hsdcM : Bmem sdcM (S_iso_deriv cM.mid))
    (halX : Bmem alphaX alXR) (hbeX : Bmem betaX beXR)
    (haB : Bmem aB aR) (hbB : Bmem bB bR) (hc0B : Bmem c0B c0R)
    (hsupM : Bmem supMB (S_iso (cM.mid + (alXR * cM.mid + beXR) / 2)))
    (hsdupM : Bmem sdupMB (S_iso_deriv (cM.mid + (alXR * cM.mid + beXR) / 2)))
    (hsumM : Bmem sumMB (S_iso (cM.mid - (alXR * cM.mid + beXR) / 2)))
    (hsdumM : Bmem sdumMB (S_iso_deriv (cM.mid - (alXR * cM.mid + beXR) / 2)))
    (halX_rng : 0 ≤ alXR ∧ alXR ≤ 2)
    (halX_deg : alXR = 2 → beXR = 0)
    (hx_rng : ∀ c ∈ Set.Icc cA.mid cB.mid,
      0 < alXR * c + beXR ∧ alXR * c + beXR ≤ min (2 * c) (3 / 8))
    (hd2C_fn : ∀ u ∈ Set.Icc cA.mid cB.mid, ¬IsIsoKnot u → Bmem d2C (S_iso_deriv2 u))
    (hd2PB_fn : ∀ u ∈ Set.Icc (cA.mid + (alXR * cA.mid + beXR) / 2)
                              (cB.mid + (alXR * cB.mid + beXR) / 2),
      ¬IsIsoKnot u → Bmem d2PB (S_iso_deriv2 u))
    (hd2MB_fn : ∀ u ∈ Set.Icc (cA.mid - (alXR * cA.mid + beXR) / 2)
                              (cB.mid - (alXR * cB.mid + beXR) / 2),
      ¬IsIsoKnot u → Bmem d2MB (S_iso_deriv2 u))
    (hQPos : B.pos (quadMinSym
      (B.sub (B.add (B.add (B.mul aB supMB) (B.mul bB sumMB))
                    (B.mul c0B (B.add (B.mul alphaX cM) betaX))) scM)
      (B.sub (B.add (B.add (B.mul aB (B.mul (B.add B.one (B.div alphaX B.two)) sdupMB))
                           (B.mul bB (B.mul (B.sub B.one (B.div alphaX B.two)) sdumMB)))
                    (B.mul c0B alphaX)) sdcM)
      (B.sub (B.add (B.mul aB (B.mul (B.sq (B.add B.one (B.div alphaX B.two))) d2PB))
                    (B.mul bB (B.mul (B.sq (B.sub B.one (B.div alphaX B.two))) d2MB)))
             d2C).lowerBall
      hC) = true) :
    ∀ c ∈ Set.Icc cA.mid cB.mid,
      S_iso c < aR * S_iso (c + (alXR * c + beXR) / 2) +
                bR * S_iso (c - (alXR * c + beXR) / 2) +
                c0R * (alXR * c + beXR) := by
  classical
  let cAR := cA.mid
  let cBR := cB.mid
  let cMR := cM.mid
  let xLine : ℝ → ℝ := fun c => alXR * c + beXR
  let uPlus : ℝ → ℝ := fun c => c + xLine c / 2
  let uMinus : ℝ → ℝ := fun c => c - xLine c / 2
  let spR := 1 + alXR / 2
  let smR := 1 - alXR / 2
  have hal0 : 0 ≤ alXR := halX_rng.1
  have hal2 : alXR ≤ 2 := halX_rng.2
  have hsp_pos : 0 < spR := by change 0 < 1 + alXR / 2; linarith only [hal0]
  have hsm_nn : 0 ≤ smR := by change 0 ≤ 1 - alXR / 2; linarith only [hal2]
  have hcDom1 : 1 / 512 ≤ cAR := hcDom.1
  have hcDom2 : cBR ≤ 1 / 2 := hcDom.2
  have huP_bounds : ∀ c ∈ Set.Icc cAR cBR,
      0 < uPlus c ∧ uPlus c < 1 ∧ uPlus cAR ≤ uPlus c ∧ uPlus c ≤ uPlus cBR := by
    intro c ⟨hc1, hc2⟩
    obtain ⟨hx_pos, hx_hi⟩ := hx_rng c ⟨hc1, hc2⟩
    have hx_38 : xLine c ≤ 3 / 8 := hx_hi.trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < c + xLine c / 2; linarith only [hcDom1, hc1, hx_pos]
    · change c + xLine c / 2 < 1; linarith only [hcDom2, hc2, hx_38]
    · have hdiff : uPlus c - uPlus cAR = spR * (c - cAR) := by dsimp only [uPlus, xLine, spR]; ring
      nlinarith only [hdiff, hsp_pos, hc1]
    · have hdiff : uPlus cBR - uPlus c = spR * (cBR - c) := by dsimp only [uPlus, xLine, spR]; ring
      nlinarith only [hdiff, hsp_pos, hc2]
  have huM_bounds : ∀ c ∈ Set.Icc cAR cBR,
      0 ≤ uMinus c ∧ uMinus c < 1 ∧ uMinus cAR ≤ uMinus c ∧ uMinus c ≤ uMinus cBR := by
    intro c ⟨hc1, hc2⟩
    obtain ⟨hx_pos, hx_hi⟩ := hx_rng c ⟨hc1, hc2⟩
    have hx_2c : xLine c ≤ 2 * c := hx_hi.trans (min_le_left _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 ≤ c - xLine c / 2; linarith only [hx_2c]
    · change c - xLine c / 2 < 1; linarith only [hcDom2, hc2, hx_pos]
    · have hdiff : uMinus c - uMinus cAR = smR * (c - cAR) := by
        dsimp only [uMinus, xLine, smR]
        ring
      nlinarith only [hdiff, hsm_nn, hc1]
    · have hdiff : uMinus cBR - uMinus c = smR * (cBR - c) := by
        dsimp only [uMinus, xLine, smR]
        ring
      nlinarith only [hdiff, hsm_nn, hc2]
  have hcM_mem : cMR ∈ Set.Icc cAR cBR := hcAB
  have hcA_mem : cAR ∈ Set.Icc cAR cBR := ⟨le_rfl, hcAB.1.trans hcAB.2⟩
  have hBM_cM : Bmem cM cMR := hcM.bmem_mid
  have hBM_xM : Bmem (B.add (B.mul alphaX cM) betaX) (xLine cMR) :=
    Bmem_add (Bmem_mul halX hBM_cM) hbeX
  let H : ℝ → ℝ := fun c =>
    aR * S_iso (uPlus c) + bR * S_iso (uMinus c) + c0R * xLine c - S_iso c
  let H' : ℝ → ℝ := fun c =>
    aR * (spR * S_iso_deriv (uPlus c)) + bR * (smR * S_iso_deriv (uMinus c)) +
      c0R * alXR - S_iso_deriv c
  have hBM_hM : Bmem
      (B.sub (B.add (B.add (B.mul aB supMB) (B.mul bB sumMB))
                    (B.mul c0B (B.add (B.mul alphaX cM) betaX))) scM)
      (H cMR) :=
    Bmem_sub (Bmem_add (Bmem_add (Bmem_mul haB hsupM) (Bmem_mul hbB hsumM))
      (Bmem_mul hc0B hBM_xM)) hscM
  have hBM_sp : Bmem (B.add B.one (B.div alphaX B.two)) spR :=
    Bmem_add Bmem_one (Bmem_div halX Bmem_two)
  have hBM_sm : Bmem (B.sub B.one (B.div alphaX B.two)) smR :=
    Bmem_sub Bmem_one (Bmem_div halX Bmem_two)
  have hBM_hpM : Bmem
      (B.sub (B.add (B.add (B.mul aB (B.mul (B.add B.one (B.div alphaX B.two)) sdupMB))
                           (B.mul bB (B.mul (B.sub B.one (B.div alphaX B.two)) sdumMB)))
                    (B.mul c0B alphaX)) sdcM)
      (H' cMR) :=
    Bmem_sub (Bmem_add (Bmem_add (Bmem_mul haB (Bmem_mul hBM_sp hsdupM))
                                 (Bmem_mul hbB (Bmem_mul hBM_sm hsdumM)))
                       (Bmem_mul hc0B halX)) hsdcM
  let rawL2B := B.sub (B.add (B.mul aB (B.mul (B.sq (B.add B.one (B.div alphaX B.two))) d2PB))
                             (B.mul bB (B.mul (B.sq (B.sub B.one (B.div alphaX B.two))) d2MB))) d2C
  have hl2_ok : rawL2B.lowerBall.ok = true := quadMinSym_l2_ok hQPos
  have hraw_ok : rawL2B.ok = true := by rwa [(B.lowerBall_spec rawL2B).1] at hl2_ok
  let L2 := rawL2B.lbOf
  have hBM_l2 : Bmem rawL2B.lowerBall L2 := Bmem_lowerBall_lbOf rawL2B
  -- C^1 regularity on [cAR, cBR]
  have hC1 : ∀ x ∈ Set.Icc cAR cBR, HasDerivWithinAt H (H' x) (Set.Icc cAR cBR) x := by
    intro x hx
    have hx1 : cAR ≤ x := hx.1
    have hx2 : x ≤ cBR := hx.2
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hcDom1, hx1], by linarith only [hx2, hcDom2]⟩
    have huPx01 : uPlus x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(huP_bounds x hx).1.le, (huP_bounds x hx).2.1.le⟩
    have huMx01 : uMinus x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(huM_bounds x hx).1, (huM_bounds x hx).2.1.le⟩
    have hd_xLine : HasDerivAt xLine alXR x := by
      simpa [xLine] using ((hasDerivAt_id x).const_mul alXR).add_const beXR
    have hd_uP : HasDerivWithinAt uPlus spR (Set.Icc cAR cBR) x :=
      ((hasDerivAt_id x).add (hd_xLine.div_const 2)).hasDerivWithinAt
    have hd_uM : HasDerivWithinAt uMinus smR (Set.Icc cAR cBR) x :=
      ((hasDerivAt_id x).sub (hd_xLine.div_const 2)).hasDerivWithinAt
    have hd_SP : HasDerivWithinAt (fun y => S_iso (uPlus y)) (S_iso_deriv (uPlus x) * spR)
        (Set.Icc cAR cBR) x :=
      (S_iso_hasDerivWithinAt_Icc huPx01).comp x hd_uP fun y hy =>
        ⟨(huP_bounds y hy).1.le, (huP_bounds y hy).2.1.le⟩
    have hd_SM : HasDerivWithinAt (fun y => S_iso (uMinus y)) (S_iso_deriv (uMinus x) * smR)
        (Set.Icc cAR cBR) x :=
      (S_iso_hasDerivWithinAt_Icc huMx01).comp x hd_uM fun y hy =>
        ⟨(huM_bounds y hy).1, (huM_bounds y hy).2.1.le⟩
    have hd_Sc : HasDerivWithinAt S_iso (S_iso_deriv x) (Set.Icc cAR cBR) x :=
      (S_iso_hasDerivWithinAt_Icc hx01).mono fun y ⟨hy1, hy2⟩ =>
        ⟨by linarith only [hcDom1, hy1], by linarith only [hy2, hcDom2]⟩
    have hd_lin : HasDerivWithinAt (fun y => c0R * xLine y) (c0R * alXR) (Set.Icc cAR cBR) x :=
      (hd_xLine.const_mul c0R).hasDerivWithinAt
    exact ((((hd_SP.const_mul aR).add (hd_SM.const_mul bR)).add hd_lin).sub hd_Sc).congr_deriv
      (by dsimp only [H']; ring)
  have hH'_cont : ContinuousOn H' (Set.Icc cAR cBR) := by
    have hcont : Continuous H' := by
      dsimp only [H', uPlus, uMinus, xLine]
      have hcP : Continuous (fun c => S_iso_deriv (c + (alXR * c + beXR) / 2)) :=
        S_iso_deriv_continuous.comp (continuous_id.add
          (((continuous_const.mul continuous_id).add continuous_const).div_const 2))
      have hcM' : Continuous (fun c => S_iso_deriv (c - (alXR * c + beXR) / 2)) :=
        S_iso_deriv_continuous.comp (continuous_id.sub
          (((continuous_const.mul continuous_id).add continuous_const).div_const 2))
      exact (((continuous_const.mul (continuous_const.mul hcP)).add
              (continuous_const.mul (continuous_const.mul hcM'))).add
              continuous_const).sub S_iso_deriv_continuous
    exact hcont.continuousOn
  let knots4 : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso}
  have hmem_knots4 : ∀ u : ℝ, IsIsoKnot u ↔ u ∈ knots4 := by
    intro u; unfold IsIsoKnot; simp [knots4]
  let K : Finset ℝ :=
    knots4 ∪ knots4.image (fun k => (k - beXR / 2) / spR) ∪
    knots4.image (fun k => (k + beXR / 2) / smR)
  let H'' : ℝ → ℝ := fun c =>
    aR * (spR ^ 2 * S_iso_deriv2 (uPlus c)) +
    bR * (smR ^ 2 * (if alXR = 2 then S_iso_deriv2 0 else S_iso_deriv2 (uMinus c))) -
    S_iso_deriv2 c
  have hC2 : ∀ x ∈ Set.Ioo cAR cBR, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x := by
    exact certifiedLineCurvature cA cB d2C alphaX aB bB d2PB d2MB alXR beXR aR bR c0R haB hbB
      halX_deg hd2C_fn hd2PB_fn hd2MB_fn hal2 hsp_pos hcDom1 hcDom2 huP_bounds huM_bounds hcA_mem
      hBM_sp hBM_sm hraw_ok hmem_knots4
  have htaylor := c11_taylor_lower_at hcM_mem hC1 hH'_cont hC2
  let hCR := max (cBR - cMR) (cMR - cAR)
  have hhCR_nn : 0 ≤ hCR := (sub_nonneg.mpr hcAB.2).trans (le_max_left _ _)
  intro c hc
  have ht_rng : -hCR ≤ c - cMR ∧ c - cMR ≤ hCR := by
    refine ⟨?_, ?_⟩
    · have h1 : cMR - c ≤ hCR := (sub_le_sub_left hc.1 cMR).trans (le_max_right _ _)
      linarith only [h1]
    · exact (sub_le_sub_right hc.2 cMR).trans (le_max_left _ _)
  obtain ⟨y, hy_mem, hy_le⟩ := quadMinSym_sound hBM_hM hBM_hpM hBM_l2 hhC hhCR_nn ht_rng
  have hy_pos : 0 < y := B.pos_sound hQPos hy_mem
  have hHc_ge := htaylor c hc
  have hHc_pos : 0 < H c := lt_of_lt_of_le hy_pos (hy_le.trans hHc_ge)
  dsimp only [H, uPlus, uMinus, xLine] at hHc_pos
  linarith only [hHc_pos]

private theorem evalHLinePairPos_sound
    {cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B}
    {alXR beXR aLoR bLoR aHiR bHiR c0R : ℝ}
    (hcA : ExactBall cA) (hcB : ExactBall cB) (hcM : ExactBall cM)
    (hcAB : cA.mid ≤ cM.mid ∧ cM.mid ≤ cB.mid)
    (hcDom : 1 / 512 ≤ cA.mid ∧ cB.mid ≤ 1 / 2)
    (hhC : Bmem hC (max (cB.mid - cM.mid) (cM.mid - cA.mid)))
    (hscM : Bmem scM (S_iso cM.mid))
    (hsdcM : Bmem sdcM (S_iso_deriv cM.mid))
    (halX : Bmem alphaX alXR) (hbeX : Bmem betaX beXR)
    (haLo : Bmem aLo aLoR) (hbLo : Bmem bLo bLoR)
    (haHi : Bmem aHi aHiR) (hbHi : Bmem bHi bHiR) (hc0 : Bmem c0 c0R)
    (halX_rng : 0 ≤ alXR ∧ alXR ≤ 2)
    (halX_deg : alXR = 2 → beXR = 0)
    (hx_rng : ∀ c ∈ Set.Icc cA.mid cB.mid,
      0 < alXR * c + beXR ∧ alXR * c + beXR ≤ min (2 * c) (3 / 8))
    (hd2C_fn : ∀ u ∈ Set.Icc cA.mid cB.mid, ¬IsIsoKnot u → Bmem d2C (S_iso_deriv2 u))
    (hEval : evalHLinePairPos cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 = true) :
    ∀ c ∈ Set.Icc cA.mid cB.mid,
      S_iso c < aLoR * S_iso (c + (alXR * c + beXR) / 2) +
                bLoR * S_iso (c - (alXR * c + beXR) / 2) +
                c0R * (alXR * c + beXR) ∧
      S_iso c < aHiR * S_iso (c + (alXR * c + beXR) / 2) +
                bHiR * S_iso (c - (alXR * c + beXR) / 2) +
                c0R * (alXR * c + beXR) := by
  let xLine : ℝ → ℝ := fun c => alXR * c + beXR
  let uPlus : ℝ → ℝ := fun c => c + xLine c / 2
  let uMinus : ℝ → ℝ := fun c => c - xLine c / 2
  have hcDom1 : 1 / 512 ≤ cA.mid := hcDom.1
  have hcDom2 : cB.mid ≤ 1 / 2 := hcDom.2
  have hal2 : alXR ≤ 2 := halX_rng.2
  have hcA_mem : cA.mid ∈ Set.Icc cA.mid cB.mid := ⟨le_rfl, hcAB.1.trans hcAB.2⟩
  have hcB_mem : cB.mid ∈ Set.Icc cA.mid cB.mid := ⟨hcAB.1.trans hcAB.2, le_rfl⟩
  have hcM_mem : cM.mid ∈ Set.Icc cA.mid cB.mid := hcAB
  have huP_01 : ∀ c ∈ Set.Icc cA.mid cB.mid, 0 ≤ uPlus c ∧ uPlus c ≤ 1 := by
    intro c ⟨hc1, hc2⟩
    obtain ⟨hx_pos, hx_hi⟩ := hx_rng c ⟨hc1, hc2⟩
    have hx_38 : xLine c ≤ 3 / 8 := hx_hi.trans (min_le_right _ _)
    exact ⟨by change 0 ≤ c + xLine c / 2; linarith only [hcDom1, hc1, hx_pos],
           by change c + xLine c / 2 ≤ 1; linarith only [hcDom2, hc2, hx_38]⟩
  have huM_01 : ∀ c ∈ Set.Icc cA.mid cB.mid, 0 ≤ uMinus c ∧ uMinus c ≤ 1 := by
    intro c ⟨hc1, hc2⟩
    obtain ⟨hx_pos, hx_hi⟩ := hx_rng c ⟨hc1, hc2⟩
    have hx_2c : xLine c ≤ 2 * c := hx_hi.trans (min_le_left _ _)
    exact ⟨by change 0 ≤ c - xLine c / 2; linarith only [hx_2c],
           by change c - xLine c / 2 ≤ 1; linarith only [hcDom2, hc2, hx_pos]⟩
  have hum_le : uMinus cA.mid ≤ uMinus cB.mid := by
    have hsm_nn : 0 ≤ 1 - alXR / 2 := by linarith only [hal2]
    have hcb : cA.mid ≤ cB.mid := hcAB.1.trans hcAB.2
    have hdiff : uMinus cB.mid - uMinus cA.mid = (1 - alXR / 2) * (cB.mid - cA.mid) := by
      dsimp only [uMinus, xLine]; ring
    nlinarith only [hdiff, hsm_nn, hcb]
  have hBM_uPM : Bmem (B.add cM (B.div (B.add (B.mul alphaX cM) betaX) B.two)) (uPlus cM.mid) :=
    Bmem_add hcM.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcM.bmem_mid) hbeX) Bmem_two)
  have hBM_uMM : Bmem (B.sub cM (B.div (B.add (B.mul alphaX cM) betaX) B.two)) (uMinus cM.mid) :=
    Bmem_sub hcM.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcM.bmem_mid) hbeX) Bmem_two)
  have hsupPair := SValDerivPtTab_sound hBM_uPM (huP_01 cM.mid hcM_mem).1 (huP_01 cM.mid hcM_mem).2
  have hsumPair := SValDerivPtTab_sound hBM_uMM (huM_01 cM.mid hcM_mem).1 (huM_01 cM.mid hcM_mem).2
  have hBM_upA : Bmem (B.add cA (B.div (B.add (B.mul alphaX cA) betaX) B.two)) (uPlus cA.mid) :=
    Bmem_add hcA.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcA.bmem_mid) hbeX) Bmem_two)
  have hBM_upB : Bmem (B.add cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)) (uPlus cB.mid) :=
    Bmem_add hcB.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcB.bmem_mid) hbeX) Bmem_two)
  have hBM_umA : Bmem (B.sub cA (B.div (B.add (B.mul alphaX cA) betaX) B.two)) (uMinus cA.mid) :=
    Bmem_sub hcA.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcA.bmem_mid) hbeX) Bmem_two)
  have hBM_umB : Bmem (B.sub cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)) (uMinus cB.mid) :=
    Bmem_sub hcB.bmem_mid (Bmem_div (Bmem_add (Bmem_mul halX hcB.bmem_mid) hbeX) Bmem_two)
  have hBM_umMin : Bmem (B.min (B.sub cA (B.div (B.add (B.mul alphaX cA) betaX) B.two))
                               (B.sub cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)))
                        (uMinus cA.mid) := by
    have h := Bmem_min hBM_umA hBM_umB
    rwa [min_eq_left hum_le] at h
  have hBM_umMax : Bmem (B.max (B.sub cA (B.div (B.add (B.mul alphaX cA) betaX) B.two))
                               (B.sub cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)))
                        (uMinus cB.mid) := by
    have h := Bmem_max hBM_umA hBM_umB
    rwa [max_eq_right hum_le] at h
  have hd2PB_fn : ∀ u ∈ Set.Icc (uPlus cA.mid) (uPlus cB.mid), ¬IsIsoKnot u →
      Bmem (SD2EnclTab (B.add cA (B.div (B.add (B.mul alphaX cA) betaX) B.two))
                       (B.add cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)))
           (S_iso_deriv2 u) :=
    fun u hu hnk => SD2EnclTab_sound hBM_upA hBM_upB
      ⟨(huP_01 cA.mid hcA_mem).1, (huP_01 cB.mid hcB_mem).2⟩ hu hnk
  have hd2MB_fn : ∀ u ∈ Set.Icc (uMinus cA.mid) (uMinus cB.mid), ¬IsIsoKnot u →
      Bmem (SD2EnclTab (B.min (B.sub cA (B.div (B.add (B.mul alphaX cA) betaX) B.two))
                              (B.sub cB (B.div (B.add (B.mul alphaX cB) betaX) B.two)))
                       (B.max (B.sub cA (B.div (B.add (B.mul alphaX cA) betaX) B.two))
                              (B.sub cB (B.div (B.add (B.mul alphaX cB) betaX) B.two))))
           (S_iso_deriv2 u) :=
    fun u hu hnk => SD2EnclTab_sound hBM_umMin hBM_umMax
      ⟨(huM_01 cA.mid hcA_mem).1, (huM_01 cB.mid hcB_mem).2⟩ hu hnk
  unfold evalHLinePairPos at hEval
  dsimp only [] at hEval
  obtain ⟨_, hQuad⟩ := band_eq_true_iff.mp hEval
  obtain ⟨hQLo, hQHi⟩ := band_eq_true_iff.mp hQuad
  have hLo := evalHLineSingle_sound hcM hcAB hcDom hhC hscM hsdcM halX hbeX
    haLo hbLo hc0 hsupPair.1 hsupPair.2 hsumPair.1 hsumPair.2
    halX_rng halX_deg hx_rng hd2C_fn hd2PB_fn hd2MB_fn hQLo
  have hHi := evalHLineSingle_sound hcM hcAB hcDom hhC hscM hsdcM halX hbeX
    haHi hbHi hc0 hsupPair.1 hsupPair.2 hsumPair.1 hsumPair.2
    halX_rng halX_deg hx_rng hd2C_fn hd2PB_fn hd2MB_fn hQHi
  exact fun c hc => ⟨hLo c hc, hHi c hc⟩

private theorem theta_concave_interp {aR bR c0R c xA xB lam : ℝ}
    (ha : 0 ≤ aR) (hb : 0 ≤ bR)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (huPA : c + xA / 2 ∈ Set.Icc (0 : ℝ) 1) (huPB : c + xB / 2 ∈ Set.Icc (0 : ℝ) 1)
    (huMA : c - xA / 2 ∈ Set.Icc (0 : ℝ) 1) (huMB : c - xB / 2 ∈ Set.Icc (0 : ℝ) 1)
    (hPosA : S_iso c < aR * S_iso (c + xA / 2) + bR * S_iso (c - xA / 2) + c0R * xA)
    (hPosB : S_iso c < aR * S_iso (c + xB / 2) + bR * S_iso (c - xB / 2) + c0R * xB) :
    let x := (1 - lam) * xA + lam * xB
    S_iso c < aR * S_iso (c + x / 2) + bR * S_iso (c - x / 2) + c0R * x := by
  intro x
  have h1ml : 0 ≤ 1 - lam := by linarith only [hlam1]
  have hsum1 : (1 - lam) + lam = 1 := by ring
  have hconcP : (1 - lam) * S_iso (c + xA / 2) + lam * S_iso (c + xB / 2) ≤ S_iso (c + x / 2) := by
    have h := S_iso_concaveOn.2 huPA huPB h1ml hlam0 hsum1
    simp only [smul_eq_mul] at h
    have harg : (1 - lam) * (c + xA / 2) + lam * (c + xB / 2) = c + x / 2 := by
      dsimp only [x]; ring
    rwa [harg] at h
  have hconcM : (1 - lam) * S_iso (c - xA / 2) + lam * S_iso (c - xB / 2) ≤ S_iso (c - x / 2) := by
    have h := S_iso_concaveOn.2 huMA huMB h1ml hlam0 hsum1
    simp only [smul_eq_mul] at h
    have harg : (1 - lam) * (c - xA / 2) + lam * (c - xB / 2) = c - x / 2 := by
      dsimp only [x]; ring
    rwa [harg] at h
  have hmA := mul_le_mul_of_nonneg_left hconcP ha
  have hmB := mul_le_mul_of_nonneg_left hconcM hb
  let FA := aR * S_iso (c + xA / 2) + bR * S_iso (c - xA / 2) + c0R * xA
  let FB := aR * S_iso (c + xB / 2) + bR * S_iso (c - xB / 2) + c0R * xB
  have hmin : S_iso c < min FA FB := lt_min hPosA hPosB
  have hcomb : min FA FB ≤ (1 - lam) * FA + lam * FB := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left FA FB) h1ml
    have h2 := mul_le_mul_of_nonneg_left (min_le_right FA FB) hlam0
    linarith only [h1, h2]
  dsimp only [FA, FB, x] at hmA hmB hmin hcomb ⊢
  linarith only [hmA, hmB, hmin, hcomb]

private theorem certifiedIntermediateLineProperties (atSlope btInt cLo cHi cA cB : B)
    (xBotR : ℝ) (hxBot_pos : 0 < xBotR) (hxBot_lt : xBotR < atSlope.mid * cLo.mid + btInt.mid)
    (hat_deg : atSlope.mid = 2 → btInt.mid = 0)
    (htop_rng : ∀ c ∈ Set.Icc cLo.mid cHi.mid,
      atSlope.mid * c + btInt.mid ≤ min (2 * c) (3 / 8))
    (hcOrd : cLo.mid ≤ cA.mid ∧ cA.mid ≤ cB.mid ∧ cB.mid ≤ cHi.mid) (hat1 : 0 ≤ atSlope.mid)
    (hat2 : atSlope.mid ≤ 2) :
    ∀ (thR : ℝ),
      0 ≤ thR →
        thR ≤ 1 →
          (0 ≤ thR * atSlope.mid ∧ thR * atSlope.mid ≤ 2) ∧
            (thR * atSlope.mid = 2 →
                xBotR * (1 - thR) + thR * btInt.mid = 0) ∧
              ∀ c ∈ Set.Icc cA.mid cB.mid,
                0 <
                    thR * atSlope.mid * c +
                      (xBotR * (1 - thR) + thR * btInt.mid) ∧
                  thR * atSlope.mid * c +
                      (xBotR * (1 - thR) + thR * btInt.mid) ≤
                    min (2 * c) (3 / 8) := by
  intro thR hth0 hth1
  refine ⟨⟨mul_nonneg hth0 hat1, ?_⟩, ?_, ?_⟩
  · calc thR * atSlope.mid ≤ 1 * 2 := mul_le_mul hth1 hat2 hat1 zero_le_one
      _ = 2 := one_mul 2
  · intro h2
    have hth_eq1 : thR = 1 := by nlinarith only [hth0, hth1, hat1, hat2, h2]
    have hat_eq2 : atSlope.mid = 2 := by nlinarith only [hth_eq1, h2]
    rw [hth_eq1, hat_deg hat_eq2]; ring
  · intro c hc
    have hc_strip : c ∈ Set.Icc cLo.mid cHi.mid :=
      ⟨hcOrd.1.trans hc.1, hc.2.trans hcOrd.2.2⟩
    have hx_top_gt : xBotR < atSlope.mid * c + btInt.mid := by
      have hmono : atSlope.mid * cLo.mid ≤ atSlope.mid * c :=
        mul_le_mul_of_nonneg_left hc_strip.1 hat1
      linarith only [hxBot_lt, hmono]
    have hx_eq : (thR * atSlope.mid) * c + (xBotR * (1 - thR) + thR * btInt.mid) =
        (1 - thR) * xBotR + thR * (atSlope.mid * c + btInt.mid) := by ring
    rw [hx_eq]
    have h1mt : 0 ≤ 1 - thR := by linarith only [hth1]
    refine ⟨by nlinarith only [h1mt, hth0, hxBot_pos, hx_top_gt], ?_⟩
    have htop_le := htop_rng c hc_strip
    have hbot_le : xBotR ≤ min (2 * c) (3 / 8) := le_of_lt (lt_of_lt_of_le hx_top_gt htop_le)
    have h1 := mul_le_mul_of_nonneg_left hbot_le h1mt
    have h2 := mul_le_mul_of_nonneg_left htop_le hth0
    linarith only [h1, h2]

private theorem certifiedLeafInterpolation
    (b : BandSpec)
    (atSlope : B)
    (btInt : B)
    (cA : B)
    (cB : B)
    (thA : B)
    (thB : B)
    (xBotR : ℝ)
    (u1N : ℕ)
    (u2N : ℕ)
    (hthOrd : 0 ≤ thA.mid ∧ thA.mid ≤ thB.mid ∧ thB.mid ≤ 1)
    (ht1_mem :
      let u1 : B := uOfNat32 u1N;
      let u1R : ℝ := u1.mid;
      let t1R : ℝ := √(1 - u1R ^ 2);
      t1R ∈ Set.Ico 0 1)
    (ht2_mem :
      let u2 : B := uOfNat32 u2N;
      let u2R : ℝ := u2.mid;
      let t2R : ℝ := √(1 - u2R ^ 2);
      t2R ∈ Set.Ico 0 1)
    (hc1_1 :
      let u1 : B := uOfNat32 u1N;
      let u1R : ℝ := u1.mid;
      let t1R : ℝ := √(1 - u1R ^ 2);
      let sHiR : ℝ := s_real b.dHiR;
      0 < cs_c1 b.alR b.muR b.lamR t1R sHiR)
    (hc1_2 :
      let u2 : B := uOfNat32 u2N;
      let u2R : ℝ := u2.mid;
      let t2R : ℝ := √(1 - u2R ^ 2);
      let sHiR : ℝ := s_real b.dHiR;
      0 < cs_c1 b.alR b.muR b.lamR t2R sHiR)
    (hc2_1 :
      let u1 : B := uOfNat32 u1N;
      let u1R : ℝ := u1.mid;
      let t1R : ℝ := √(1 - u1R ^ 2);
      let sLoR : ℝ := s_real b.dLoR;
      0 < cs_c2 b.alR b.muR b.lamR t1R sLoR)
    (hc2_2 :
      let u2 : B := uOfNat32 u2N;
      let u2R : ℝ := u2.mid;
      let t2R : ℝ := √(1 - u2R ^ 2);
      let sLoR : ℝ := s_real b.dLoR;
      0 < cs_c2 b.alR b.muR b.lamR t2R sLoR)
    (hcDom_leaf : 1 / 512 ≤ cA.mid ∧ cB.mid ≤ 1 / 2)
    (hprA : (0 ≤ thA.mid * atSlope.mid ∧ thA.mid * atSlope.mid ≤ 2) ∧
      (thA.mid * atSlope.mid = 2 →
          xBotR * (1 - thA.mid) + thA.mid * btInt.mid = 0) ∧
        ∀ c ∈ Set.Icc cA.mid cB.mid,
          0 <
              thA.mid * atSlope.mid * c +
                (xBotR * (1 - thA.mid) + thA.mid * btInt.mid) ∧
            thA.mid * atSlope.mid * c +
                (xBotR * (1 - thA.mid) + thA.mid * btInt.mid) ≤
              min (2 * c) (3 / 8))
    (hprB : (0 ≤ thB.mid * atSlope.mid ∧ thB.mid * atSlope.mid ≤ 2) ∧
      (thB.mid * atSlope.mid = 2 →
          xBotR * (1 - thB.mid) + thB.mid * btInt.mid = 0) ∧
        ∀ c ∈ Set.Icc cA.mid cB.mid,
          0 <
              thB.mid * atSlope.mid * c +
                (xBotR * (1 - thB.mid) + thB.mid * btInt.mid) ∧
            thB.mid * atSlope.mid * c +
                (xBotR * (1 - thB.mid) + thB.mid * btInt.mid) ≤
              min (2 * c) (3 / 8))
    (hPosA :
      let u1 : B := uOfNat32 u1N;
      let u2 : B := uOfNat32 u2N;
      let u1R : ℝ := u1.mid;
      let u2R : ℝ := u2.mid;
      let t1R : ℝ := √(1 - u1R ^ 2);
      let t2R : ℝ := √(1 - u2R ^ 2);
      let sLoR : ℝ := s_real b.dLoR;
      let sHiR : ℝ := s_real b.dHiR;
      ∀ c ∈ Set.Icc cA.mid cB.mid,
        S_iso c <
            √(cs_c1 b.alR b.muR b.lamR t1R sLoR *
                      cs_c2 b.alR b.muR b.lamR t2R sLoR) *
                  S_iso
                    (c +
                      (thA.mid * atSlope.mid * c +
                          (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                        2) +
                √(cs_c2 b.alR b.muR b.lamR t1R sLoR *
                      cs_c1 b.alR b.muR b.lamR t2R sLoR) *
                  S_iso
                    (c -
                      (thA.mid * atSlope.mid * c +
                          (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                        2) +
              √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
                (thA.mid * atSlope.mid * c +
                  (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) ∧
          S_iso c <
            √(cs_c1 b.alR b.muR b.lamR t1R sHiR *
                      cs_c2 b.alR b.muR b.lamR t2R sHiR) *
                  S_iso
                    (c +
                      (thA.mid * atSlope.mid * c +
                          (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                        2) +
                √(cs_c2 b.alR b.muR b.lamR t1R sHiR *
                      cs_c1 b.alR b.muR b.lamR t2R sHiR) *
                  S_iso
                    (c -
                      (thA.mid * atSlope.mid * c +
                          (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                        2) +
              √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
                (thA.mid * atSlope.mid * c +
                  (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)))
    (hPosB :
      let u1 : B := uOfNat32 u1N;
      let u2 : B := uOfNat32 u2N;
      let u1R : ℝ := u1.mid;
      let u2R : ℝ := u2.mid;
      let t1R : ℝ := √(1 - u1R ^ 2);
      let t2R : ℝ := √(1 - u2R ^ 2);
      let sLoR : ℝ := s_real b.dLoR;
      let sHiR : ℝ := s_real b.dHiR;
      ∀ c ∈ Set.Icc cA.mid cB.mid,
        S_iso c <
            √(cs_c1 b.alR b.muR b.lamR t1R sLoR *
                      cs_c2 b.alR b.muR b.lamR t2R sLoR) *
                  S_iso
                    (c +
                      (thB.mid * atSlope.mid * c +
                          (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                        2) +
                √(cs_c2 b.alR b.muR b.lamR t1R sLoR *
                      cs_c1 b.alR b.muR b.lamR t2R sLoR) *
                  S_iso
                    (c -
                      (thB.mid * atSlope.mid * c +
                          (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                        2) +
              √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
                (thB.mid * atSlope.mid * c +
                  (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) ∧
          S_iso c <
            √(cs_c1 b.alR b.muR b.lamR t1R sHiR *
                      cs_c2 b.alR b.muR b.lamR t2R sHiR) *
                  S_iso
                    (c +
                      (thB.mid * atSlope.mid * c +
                          (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                        2) +
                √(cs_c2 b.alR b.muR b.lamR t1R sHiR *
                      cs_c1 b.alR b.muR b.lamR t2R sHiR) *
                  S_iso
                    (c -
                      (thB.mid * atSlope.mid * c +
                          (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                        2) +
              √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
                (thB.mid * atSlope.mid * c +
                  (xBotR * (1 - thB.mid) + thB.mid * btInt.mid))) :
    ∀ (c th : ℝ),
      cA.mid ≤ c ∧ c ≤ cB.mid →
        thA.mid ≤ th ∧ th ≤ thB.mid →
          let x := xBotR * (1 - th) + th * (atSlope.mid * c + btInt.mid);
          let sLo := s_real b.dLoR;
          let sHi := s_real b.dHiR;
          ∃ t1 ∈ Set.Ico 0 1,
            ∃ t2 ∈ Set.Ico 0 1,
              0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
                0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
                  0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
                    0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
                      S_iso c <
                          cs_A b t1 t2 sLo * S_iso (c + x / 2) +
                              cs_B b t1 t2 sLo * S_iso (c - x / 2) +
                            cs_C0 b t1 t2 * x ∧
                        S_iso c <
                          cs_A b t1 t2 sHi * S_iso (c + x / 2) +
                              cs_B b t1 t2 sHi * S_iso (c - x / 2) +
                            cs_C0 b t1 t2 * x := by
  let u1 : B := uOfNat32 u1N
  let u2 : B := uOfNat32 u2N
  let u1R : ℝ := u1.mid
  let u2R : ℝ := u2.mid
  let t1R : ℝ := √(1 - u1R ^ 2)
  let t2R : ℝ := √(1 - u2R ^ 2)
  let sLoR : ℝ := s_real b.dLoR
  let sHiR : ℝ := s_real b.dHiR
  change t1R ∈ Set.Ico 0 1 at ht1_mem
  change t2R ∈ Set.Ico 0 1 at ht2_mem
  change 0 < cs_c1 b.alR b.muR b.lamR t1R sHiR at hc1_1
  change 0 < cs_c1 b.alR b.muR b.lamR t2R sHiR at hc1_2
  change 0 < cs_c2 b.alR b.muR b.lamR t1R sLoR at hc2_1
  change 0 < cs_c2 b.alR b.muR b.lamR t2R sLoR at hc2_2
  change ∀ c ∈ Set.Icc cA.mid cB.mid,
    S_iso c <
        √(cs_c1 b.alR b.muR b.lamR t1R sLoR *
                  cs_c2 b.alR b.muR b.lamR t2R sLoR) *
              S_iso
                (c +
                  (thA.mid * atSlope.mid * c +
                      (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                    2) +
            √(cs_c2 b.alR b.muR b.lamR t1R sLoR *
                  cs_c1 b.alR b.muR b.lamR t2R sLoR) *
              S_iso
                (c -
                  (thA.mid * atSlope.mid * c +
                      (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                    2) +
          √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
            (thA.mid * atSlope.mid * c +
              (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) ∧
      S_iso c <
        √(cs_c1 b.alR b.muR b.lamR t1R sHiR *
                  cs_c2 b.alR b.muR b.lamR t2R sHiR) *
              S_iso
                (c +
                  (thA.mid * atSlope.mid * c +
                      (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                    2) +
            √(cs_c2 b.alR b.muR b.lamR t1R sHiR *
                  cs_c1 b.alR b.muR b.lamR t2R sHiR) *
              S_iso
                (c -
                  (thA.mid * atSlope.mid * c +
                      (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) /
                    2) +
          √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
            (thA.mid * atSlope.mid * c +
              (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)) at hPosA
  change ∀ c ∈ Set.Icc cA.mid cB.mid,
    S_iso c <
        √(cs_c1 b.alR b.muR b.lamR t1R sLoR *
                  cs_c2 b.alR b.muR b.lamR t2R sLoR) *
              S_iso
                (c +
                  (thB.mid * atSlope.mid * c +
                      (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                    2) +
            √(cs_c2 b.alR b.muR b.lamR t1R sLoR *
                  cs_c1 b.alR b.muR b.lamR t2R sLoR) *
              S_iso
                (c -
                  (thB.mid * atSlope.mid * c +
                      (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                    2) +
          √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
            (thB.mid * atSlope.mid * c +
              (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) ∧
      S_iso c <
        √(cs_c1 b.alR b.muR b.lamR t1R sHiR *
                  cs_c2 b.alR b.muR b.lamR t2R sHiR) *
              S_iso
                (c +
                  (thB.mid * atSlope.mid * c +
                      (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                    2) +
            √(cs_c2 b.alR b.muR b.lamR t1R sHiR *
                  cs_c1 b.alR b.muR b.lamR t2R sHiR) *
              S_iso
                (c -
                  (thB.mid * atSlope.mid * c +
                      (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) /
                    2) +
          √(cs_c0 b.muR b.lamR t1R * cs_c0 b.muR b.lamR t2R) *
            (thB.mid * atSlope.mid * c +
              (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)) at hPosB
  intro c th hc hth
  have hlam : ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ th = (1 - lam) * thA.mid + lam * thB.mid := by
    have hth1 : thA.mid ≤ th := hth.1
    have hth2 : th ≤ thB.mid := hth.2
    rcases hthOrd.2.1.eq_or_lt with heq | hlt
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have hth_eq : th = thA.mid := by linarith only [hth1, hth2, heq]
      rw [hth_eq]; ring
    · let lam := (th - thA.mid) / (thB.mid - thA.mid)
      have hden : 0 < thB.mid - thA.mid := sub_pos.mpr hlt
      refine ⟨lam, div_nonneg (sub_nonneg.mpr hth1) hden.le,
        (div_le_one hden).mpr (by linarith only [hth2]), ?_⟩
      have h1 : (1 - lam) * thA.mid + lam * thB.mid =
          thA.mid + (th - thA.mid) / (thB.mid - thA.mid) * (thB.mid - thA.mid) := by
        dsimp only [lam]; ring
      rw [h1, div_mul_cancel₀ _ hden.ne']
      ring
  obtain ⟨lam, hlam0, hlam1, hth_comb⟩ := hlam
  let xA := (thA.mid * atSlope.mid) * c + (xBotR * (1 - thA.mid) + thA.mid * btInt.mid)
  let xB := (thB.mid * atSlope.mid) * c + (xBotR * (1 - thB.mid) + thB.mid * btInt.mid)
  have hx_comb : xBotR * (1 - th) + th * (atSlope.mid * c + btInt.mid) =
      (1 - lam) * xA + lam * xB := by
    rw [hth_comb]; dsimp only [xA, xB]; ring
  have hc_hi : c ≤ 1 / 2 := hc.2.trans hcDom_leaf.2
  have hc_lo : 1 / 512 ≤ c := hcDom_leaf.1.trans hc.1
  have huPA : c + xA / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp, hle⟩ := hprA.2.2 c hc
    have h38 : xA ≤ 3 / 8 := hle.trans (min_le_right _ _)
    exact ⟨by linarith only [hc_lo, hp], by linarith only [hc_hi, h38]⟩
  have huPB : c + xB / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp, hle⟩ := hprB.2.2 c hc
    have h38 : xB ≤ 3 / 8 := hle.trans (min_le_right _ _)
    exact ⟨by linarith only [hc_lo, hp], by linarith only [hc_hi, h38]⟩
  have huMA : c - xA / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp, hle⟩ := hprA.2.2 c hc
    have h2c : xA ≤ 2 * c := hle.trans (min_le_left _ _)
    exact ⟨by linarith only [h2c], by linarith only [hc_hi, hp]⟩
  have huMB : c - xB / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp, hle⟩ := hprB.2.2 c hc
    have h2c : xB ≤ 2 * c := hle.trans (min_le_left _ _)
    exact ⟨by linarith only [h2c], by linarith only [hc_hi, hp]⟩
  obtain ⟨hALo, hAHi⟩ := hPosA c hc
  obtain ⟨hBLo, hBHi⟩ := hPosB c hc
  refine ⟨t1R, ht1_mem, t2R, ht2_mem, hc1_1, hc1_2, hc2_1, hc2_2, ?_, ?_⟩
  · rw [hx_comb]
    exact theta_concave_interp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hlam0 hlam1
      huPA huPB huMA huMB hALo hBLo
  · rw [hx_comb]
    exact theta_concave_interp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hlam0 hlam1
      huPA huPB huMA huMB hAHi hBHi

private theorem checkC4Leaf_sound_aux {b : BandSpec}
    {sLoB sHiB alB muB lamB atSlope btInt xBot cLo cHi cA cB thA thB : B}
    {xBotR : ℝ} {u1N u2N : Nat}
    (hsLo : Bmem sLoB (s_real b.dLoR))
    (hsHi : Bmem sHiB (s_real b.dHiR))
    (hal : Bmem alB b.alR) (hmu : Bmem muB b.muR) (hlam_b : Bmem lamB b.lamR)
    (hat : ExactBall atSlope) (hbt : ExactBall btInt)
    (hxBot : Bmem xBot xBotR) (hxBot_pos : 0 < xBotR)
    (hxBot_lt : xBotR < atSlope.mid * cLo.mid + btInt.mid)
    (hcDom : 1 / 512 ≤ cLo.mid ∧ cHi.mid ≤ 1 / 2)
    (hat_rng : 0 ≤ atSlope.mid ∧ atSlope.mid ≤ 2 ∧ 0 ≤ btInt.mid)
    (hat_deg : atSlope.mid = 2 → btInt.mid = 0)
    (htop_rng : ∀ c ∈ Set.Icc cLo.mid cHi.mid,
      atSlope.mid * c + btInt.mid ≤ min (2 * c) (3 / 8))
    (hcA : ExactBall cA) (hcB : ExactBall cB)
    (hthA : ExactBall thA) (hthB : ExactBall thB)
    (hcOrd : cLo.mid ≤ cA.mid ∧ cA.mid ≤ cB.mid ∧ cB.mid ≤ cHi.mid)
    (hthOrd : (0 : ℝ) ≤ thA.mid ∧ thA.mid ≤ thB.mid ∧ thB.mid ≤ 1)
    (hLeaf : checkC4Leaf sLoB sHiB alB muB lamB
      atSlope btInt xBot cA cB thA thB u1N u2N = true) :
    ∀ c th, (cA.mid ≤ c ∧ c ≤ cB.mid) → (thA.mid ≤ th ∧ th ≤ thB.mid) →
      let x := xBotR * (1 - th) + th * (atSlope.mid * c + btInt.mid)
      let sLo := s_real b.dLoR
      let sHi := s_real b.dHiR
      ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
        0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
        0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
        0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
        0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
        S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) +
          cs_C0 b t1 t2 * x ∧
        S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) +
          cs_C0 b t1 t2 * x := by
  unfold checkC4Leaf at hLeaf
  dsimp only [] at hLeaf
  obtain ⟨hokU, hrest1⟩ := band_eq_true_iff.mp hLeaf
  obtain ⟨hokPos, hBothLines⟩ := band_eq_true_iff.mp hrest1
  obtain ⟨hLineA, hLineB⟩ := band_eq_true_iff.mp hBothLines
  let u1 := uOfNat32 u1N
  let u2 := uOfNat32 u2N
  have hu1_ex : ExactBall u1 := ⟨rfl, rfl⟩
  have hu2_ex : ExactBall u2 := ⟨rfl, rfl⟩
  let u1R := u1.mid
  let u2R := u2.mid
  have hBM_u1 : Bmem u1 u1R := hu1_ex.bmem_mid
  have hBM_u2 : Bmem u2 u2R := hu2_ex.bmem_mid
  obtain ⟨⟨hu1_posB, hu1_lt1B⟩, ⟨hu2_posB, hu2_lt1B⟩⟩ :=
    (band_eq_true_iff.mp hokU).imp band_eq_true_iff.mp band_eq_true_iff.mp
  have hu1_pos : 0 < u1R := B.pos_sound hu1_posB hBM_u1
  have hu1_lt1 : u1R < 1 := B.lt_sound hu1_lt1B hBM_u1 Bmem_one
  have hu2_pos : 0 < u2R := B.pos_sound hu2_posB hBM_u2
  have hu2_lt1 : u2R < 1 := B.lt_sound hu2_lt1B hBM_u2 Bmem_one
  have hu1_sq_lt1 : u1R ^ 2 < 1 := by nlinarith only [hu1_pos, hu1_lt1]
  have hu2_sq_lt1 : u2R ^ 2 < 1 := by nlinarith only [hu2_pos, hu2_lt1]
  let t1R := Real.sqrt (1 - u1R ^ 2)
  let t2R := Real.sqrt (1 - u2R ^ 2)
  have ht1_mem : t1R ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc t1R < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith only [hu1_sq_lt1])
          (by nlinarith only [hu1_pos])
      _ = 1 := Real.sqrt_one
  have ht2_mem : t2R ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc t2R < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith only [hu2_sq_lt1])
          (by nlinarith only [hu2_pos])
      _ = 1 := Real.sqrt_one
  have hc0_eq1 : Real.sqrt (b.muR / b.lamR) * u1R = cs_c0 b.muR b.lamR t1R := by
    unfold cs_c0
    have h1 : 1 - t1R ^ 2 = u1R ^ 2 := by
      dsimp only [t1R]; rw [Real.sq_sqrt (by linarith only [hu1_sq_lt1])]; ring
    rw [h1, Real.sqrt_sq hu1_pos.le]
  have hc0_eq2 : Real.sqrt (b.muR / b.lamR) * u2R = cs_c0 b.muR b.lamR t2R := by
    unfold cs_c0
    have h1 : 1 - t2R ^ 2 = u2R ^ 2 := by
      dsimp only [t2R]; rw [Real.sq_sqrt (by linarith only [hu2_sq_lt1])]; ring
    rw [h1, Real.sqrt_sq hu2_pos.le]
  let sLoR := s_real b.dLoR
  let sHiR := s_real b.dHiR
  have hBM_t1 : Bmem (B.sqrt (B.sub B.one (B.sq u1))) t1R :=
    Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hBM_u1))
  have hBM_t2 : Bmem (B.sqrt (B.sub B.one (B.sq u2))) t2R :=
    Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hBM_u2))
  have hBM_rml : Bmem (B.sqrt (B.div muB lamB)) (Real.sqrt (b.muR / b.lamR)) :=
    Bmem_sqrt (Bmem_div hmu hlam_b)
  have hBM_c01 : Bmem (B.mul (B.sqrt (B.div muB lamB)) u1) (cs_c0 b.muR b.lamR t1R) := by
    rw [← hc0_eq1]; exact Bmem_mul hBM_rml hBM_u1
  have hBM_c02 : Bmem (B.mul (B.sqrt (B.div muB lamB)) u2) (cs_c0 b.muR b.lamR t2R) := by
    rw [← hc0_eq2]; exact Bmem_mul hBM_rml hBM_u2
  have hBM_fourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  have hBM_shLo : Bmem (B.div sLoB fourL) (sLoR / (4 * cL_real)) :=
    Bmem_div hsLo hBM_fourL
  have hBM_shHi : Bmem (B.div sHiB fourL) (sHiR / (4 * cL_real)) :=
    Bmem_div hsHi hBM_fourL
  have hBM_twoLam : Bmem (B.mul B.two lamB) (2 * b.lamR) := Bmem_mul Bmem_two hlam_b
  have hBM_omAl : Bmem (B.sub B.one alB) (1 - b.alR) := Bmem_sub Bmem_one hal
  have hBM_d1 : Bmem (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u1)))) (B.mul B.two lamB))
      ((1 - t1R) / (2 * b.lamR)) :=
    Bmem_div (Bmem_sub Bmem_one hBM_t1) hBM_twoLam
  have hBM_d2 : Bmem (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u2)))) (B.mul B.two lamB))
      ((1 - t2R) / (2 * b.lamR)) :=
    Bmem_div (Bmem_sub Bmem_one hBM_t2) hBM_twoLam
  have hc1_eq : ∀ t s : ℝ,
      1 / 2 - b.alR * ((1 - t) / (2 * b.lamR)) - (s / (4 * cL_real)) * cs_c0 b.muR b.lamR t =
      cs_c1 b.alR b.muR b.lamR t s := fun t s => by unfold cs_c1; ring
  have hc2_eq : ∀ t s : ℝ,
      1 / 2 - (1 - b.alR) * ((1 - t) / (2 * b.lamR)) + (s / (4 * cL_real)) * cs_c0 b.muR b.lamR t =
      cs_c2 b.alR b.muR b.lamR t s := fun t s => by unfold cs_c2; ring
  have hBM_c1Hi1 : Bmem
      (B.sub (B.sub B.half (B.mul alB (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u1)))) (B.mul
        B.two lamB))))
             (B.mul (B.div sHiB fourL) (B.mul (B.sqrt (B.div muB lamB)) u1)))
      (cs_c1 b.alR b.muR b.lamR t1R sHiR) := by
    rw [← hc1_eq]; exact Bmem_sub (Bmem_sub Bmem_half (Bmem_mul hal hBM_d1)) (Bmem_mul hBM_shHi
      hBM_c01)
  have hBM_c1Hi2 : Bmem
      (B.sub (B.sub B.half (B.mul alB (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u2)))) (B.mul
        B.two lamB))))
             (B.mul (B.div sHiB fourL) (B.mul (B.sqrt (B.div muB lamB)) u2)))
      (cs_c1 b.alR b.muR b.lamR t2R sHiR) := by
    rw [← hc1_eq]; exact Bmem_sub (Bmem_sub Bmem_half (Bmem_mul hal hBM_d2)) (Bmem_mul hBM_shHi
      hBM_c02)
  have hBM_c2Lo1 : Bmem
      (B.add (B.sub B.half (B.mul (B.sub B.one alB) (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq
        u1)))) (B.mul B.two lamB))))
             (B.mul (B.div sLoB fourL) (B.mul (B.sqrt (B.div muB lamB)) u1)))
      (cs_c2 b.alR b.muR b.lamR t1R sLoR) := by
    rw [← hc2_eq]; exact Bmem_add (Bmem_sub Bmem_half (Bmem_mul hBM_omAl hBM_d1)) (Bmem_mul
      hBM_shLo hBM_c01)
  have hBM_c2Lo2 : Bmem
      (B.add (B.sub B.half (B.mul (B.sub B.one alB) (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq
        u2)))) (B.mul B.two lamB))))
             (B.mul (B.div sLoB fourL) (B.mul (B.sqrt (B.div muB lamB)) u2)))
      (cs_c2 b.alR b.muR b.lamR t2R sLoR) := by
    rw [← hc2_eq]; exact Bmem_add (Bmem_sub Bmem_half (Bmem_mul hBM_omAl hBM_d2)) (Bmem_mul
      hBM_shLo hBM_c02)
  have hBM_c1Lo1 : Bmem
      (B.sub (B.sub B.half (B.mul alB (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u1)))) (B.mul
        B.two lamB))))
             (B.mul (B.div sLoB fourL) (B.mul (B.sqrt (B.div muB lamB)) u1)))
      (cs_c1 b.alR b.muR b.lamR t1R sLoR) := by
    rw [← hc1_eq]; exact Bmem_sub (Bmem_sub Bmem_half (Bmem_mul hal hBM_d1)) (Bmem_mul hBM_shLo
      hBM_c01)
  have hBM_c1Lo2 : Bmem
      (B.sub (B.sub B.half (B.mul alB (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq u2)))) (B.mul
        B.two lamB))))
             (B.mul (B.div sLoB fourL) (B.mul (B.sqrt (B.div muB lamB)) u2)))
      (cs_c1 b.alR b.muR b.lamR t2R sLoR) := by
    rw [← hc1_eq]; exact Bmem_sub (Bmem_sub Bmem_half (Bmem_mul hal hBM_d2)) (Bmem_mul hBM_shLo
      hBM_c02)
  have hBM_c2Hi1 : Bmem
      (B.add (B.sub B.half (B.mul (B.sub B.one alB) (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq
        u1)))) (B.mul B.two lamB))))
             (B.mul (B.div sHiB fourL) (B.mul (B.sqrt (B.div muB lamB)) u1)))
      (cs_c2 b.alR b.muR b.lamR t1R sHiR) := by
    rw [← hc2_eq]; exact Bmem_add (Bmem_sub Bmem_half (Bmem_mul hBM_omAl hBM_d1)) (Bmem_mul
      hBM_shHi hBM_c01)
  have hBM_c2Hi2 : Bmem
      (B.add (B.sub B.half (B.mul (B.sub B.one alB) (B.div (B.sub B.one (B.sqrt (B.sub B.one (B.sq
        u2)))) (B.mul B.two lamB))))
             (B.mul (B.div sHiB fourL) (B.mul (B.sqrt (B.div muB lamB)) u2)))
      (cs_c2 b.alR b.muR b.lamR t2R sHiR) := by
    rw [← hc2_eq]; exact Bmem_add (Bmem_sub Bmem_half (Bmem_mul hBM_omAl hBM_d2)) (Bmem_mul
      hBM_shHi hBM_c02)
  obtain ⟨⟨hc1Hi1B, hc1Hi2B⟩, ⟨hc2Lo1B, hc2Lo2B⟩⟩ :=
    (band_eq_true_iff.mp hokPos).imp band_eq_true_iff.mp band_eq_true_iff.mp
  have hc1_1 : 0 < cs_c1 b.alR b.muR b.lamR t1R sHiR := B.pos_sound hc1Hi1B hBM_c1Hi1
  have hc1_2 : 0 < cs_c1 b.alR b.muR b.lamR t2R sHiR := B.pos_sound hc1Hi2B hBM_c1Hi2
  have hc2_1 : 0 < cs_c2 b.alR b.muR b.lamR t1R sLoR := B.pos_sound hc2Lo1B hBM_c2Lo1
  have hc2_2 : 0 < cs_c2 b.alR b.muR b.lamR t2R sLoR := B.pos_sound hc2Lo2B hBM_c2Lo2
  have hBM_aLo := Bmem_sqrt (Bmem_mul hBM_c1Lo1 hBM_c2Lo2)
  have hBM_bLo := Bmem_sqrt (Bmem_mul hBM_c2Lo1 hBM_c1Lo2)
  have hBM_aHi := Bmem_sqrt (Bmem_mul hBM_c1Hi1 hBM_c2Hi2)
  have hBM_bHi := Bmem_sqrt (Bmem_mul hBM_c2Hi1 hBM_c1Hi2)
  have hBM_c0 := Bmem_sqrt (Bmem_mul hBM_c01 hBM_c02)
  let cM := B.midPt cA cB
  have hcM : ExactBall cM := hcA.midPt hcB
  have hcAB : cA.mid ≤ cM.mid ∧ cM.mid ≤ cB.mid := midPt_mid_bounds hcOrd.2.1
  have hcDom_leaf : 1 / 512 ≤ cA.mid ∧ cB.mid ≤ 1 / 2 :=
    ⟨hcDom.1.trans hcOrd.1, hcOrd.2.2.trans hcDom.2⟩
  have hcDom_l1 : 1 / 512 ≤ cA.mid := hcDom_leaf.1
  have hcDom_l2 : cB.mid ≤ 1 / 2 := hcDom_leaf.2
  have hcAB1 : cA.mid ≤ cM.mid := hcAB.1
  have hcAB2 : cM.mid ≤ cB.mid := hcAB.2
  have hBM_hC : Bmem (B.max (B.sub cB cM) (B.sub cM cA))
      (max (cB.mid - cM.mid) (cM.mid - cA.mid)) :=
    Bmem_max (Bmem_sub hcB.bmem_mid hcM.bmem_mid) (Bmem_sub hcM.bmem_mid hcA.bmem_mid)
  have hcM_01 : 0 ≤ cM.mid ∧ cM.mid ≤ 1 :=
    ⟨by linarith only [hcDom_l1, hcAB1], by linarith only [hcAB2, hcDom_l2]⟩
  have hscPair := SValDerivPtTab_sound hcM.bmem_mid hcM_01.1 hcM_01.2
  have hd2C_fn : ∀ u ∈ Set.Icc cA.mid cB.mid, ¬IsIsoKnot u →
      Bmem (SD2EnclTab cA cB) (S_iso_deriv2 u) :=
    fun u hu hnk => SD2EnclTab_sound hcA.bmem_mid hcB.bmem_mid
      ⟨by linarith only [hcDom_l1], by linarith only [hcDom_l2]⟩ hu hnk
  have hat1 : 0 ≤ atSlope.mid := hat_rng.1
  have hat2 : atSlope.mid ≤ 2 := hat_rng.2.1
  have hLine_props : ∀ thR : ℝ, 0 ≤ thR → thR ≤ 1 →
      (0 ≤ thR * atSlope.mid ∧ thR * atSlope.mid ≤ 2) ∧
      (thR * atSlope.mid = 2 → xBotR * (1 - thR) + thR * btInt.mid = 0) ∧
      (∀ c ∈ Set.Icc cA.mid cB.mid,
        0 < (thR * atSlope.mid) * c + (xBotR * (1 - thR) + thR * btInt.mid) ∧
        (thR * atSlope.mid) * c + (xBotR * (1 - thR) + thR * btInt.mid) ≤ min (2 * c) (3 / 8)) := by
    exact certifiedIntermediateLineProperties atSlope btInt cLo cHi cA cB xBotR hxBot_pos hxBot_lt
      hat_deg htop_rng hcOrd hat1 hat2
  have hprA := hLine_props thA.mid hthOrd.1 (hthOrd.2.1.trans hthOrd.2.2)
  have hprB := hLine_props thB.mid (hthOrd.1.trans hthOrd.2.1) hthOrd.2.2
  have hPosA := evalHLinePairPos_sound hcA hcB hcM hcAB hcDom_leaf hBM_hC
    hscPair.1 hscPair.2
    (Bmem_mul hthA.bmem_mid hat.bmem_mid)
    (Bmem_add (Bmem_mul hxBot (Bmem_sub Bmem_one hthA.bmem_mid))
              (Bmem_mul hthA.bmem_mid hbt.bmem_mid))
    hBM_aLo hBM_bLo hBM_aHi hBM_bHi hBM_c0
    hprA.1 hprA.2.1 hprA.2.2 hd2C_fn hLineA
  have hPosB := evalHLinePairPos_sound hcA hcB hcM hcAB hcDom_leaf hBM_hC
    hscPair.1 hscPair.2
    (Bmem_mul hthB.bmem_mid hat.bmem_mid)
    (Bmem_add (Bmem_mul hxBot (Bmem_sub Bmem_one hthB.bmem_mid))
              (Bmem_mul hthB.bmem_mid hbt.bmem_mid))
    hBM_aLo hBM_bLo hBM_aHi hBM_bHi hBM_c0
    hprB.1 hprB.2.1 hprB.2.2 hd2C_fn hLineB
  exact certifiedLeafInterpolation b atSlope btInt cA cB thA thB xBotR u1N u2N hthOrd ht1_mem
    ht2_mem hc1_1 hc1_2 hc2_1 hc2_2 hcDom_leaf hprA hprB hPosA hPosB

theorem checkC4Leaf_sound {b : BandSpec} (hb : b.Valid)
    {atSlope btInt xBot cLo cHi cA cB thA thB : B} {xBotR : ℝ} {u1N u2N : Nat}
    (hat : ExactBall atSlope) (hbt : ExactBall btInt)
    (hxBot : Bmem xBot xBotR) (hxBot_pos : 0 < xBotR)
    (hxBot_lt : xBotR < atSlope.mid * cLo.mid + btInt.mid)
    (hcDom : 1 / 512 ≤ cLo.mid ∧ cHi.mid ≤ 1 / 2)
    (hat_rng : 0 ≤ atSlope.mid ∧ atSlope.mid ≤ 2 ∧ 0 ≤ btInt.mid)
    (hat_deg : atSlope.mid = 2 → btInt.mid = 0)
    (htop_rng : ∀ c ∈ Set.Icc cLo.mid cHi.mid,
      atSlope.mid * c + btInt.mid ≤ min (2 * c) (3 / 8))
    (hcA : ExactBall cA) (hcB : ExactBall cB)
    (hthA : ExactBall thA) (hthB : ExactBall thB)
    (hcOrd : cLo.mid ≤ cA.mid ∧ cA.mid ≤ cB.mid ∧ cB.mid ≤ cHi.mid)
    (hthOrd : (0 : ℝ) ≤ thA.mid ∧ thA.mid ≤ thB.mid ∧ thB.mid ≤ 1)
    (hLeaf : checkC4Leaf (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB
      atSlope btInt xBot cA cB thA thB u1N u2N = true) :
    ∀ c th, (cA.mid ≤ c ∧ c ≤ cB.mid) → (thA.mid ≤ th ∧ th ≤ thB.mid) →
      let x := xBotR * (1 - th) + th * (atSlope.mid * c + btInt.mid)
      let sLo := s_real b.dLoR
      let sHi := s_real b.dHiR
      ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
        0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
        0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
        0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
        0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
        S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) +
          cs_C0 b t1 t2 * x ∧
        S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) +
          cs_C0 b t1 t2 * x := by
  have hd0 := hb.dLo_nonneg
  have hdlt := hb.dLo_lt_dHi
  have hdmax := hb.dHi_le_max
  exact checkC4Leaf_sound_aux
    (Bmem_sArb (Bmem_RatPair_toB b.dLo) hd0 (by linarith only [hdlt, hdmax]))
    (Bmem_sArb (Bmem_RatPair_toB b.dHi) (by linarith only [hd0, hdlt]) (by linarith only [hdmax]))
    (Bmem_RatPair_toB b.al) (Bmem_RatPair_toB b.mu) (Bmem_RatPair_toB b.lam)
    hat hbt hxBot hxBot_pos hxBot_lt hcDom hat_rng hat_deg htop_rng
    hcA hcB hthA hthB hcOrd hthOrd hLeaf

theorem C4StripHolds_sound {b : BandSpec} (hb : b.Valid)
    {atSlope btInt cLo cHi : B}
    (hat : ExactBall atSlope) (hbt : ExactBall btInt)
    (hcLo : ExactBall cLo) (hcHi : ExactBall cHi)
    (hcDom : 1 / 512 ≤ cLo.mid ∧ cLo.mid ≤ cHi.mid ∧ cHi.mid ≤ 1 / 2)
    (hat_rng : 0 ≤ atSlope.mid ∧ atSlope.mid ≤ 2 ∧ 0 ≤ btInt.mid)
    (hat_deg : atSlope.mid = 2 → btInt.mid = 0)
    (htop_rng : ∀ c ∈ Set.Icc cLo.mid cHi.mid,
      atSlope.mid * c + btInt.mid ≤ min (2 * c) (3 / 8))
    (hStrip : C4StripHolds (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB
      atSlope btInt cLo cHi)
    {c x : ℝ} (hc : c ∈ Set.Icc cLo.mid cHi.mid)
    (hxLo : S_iso c / 500 ≤ x) (hxHi : x ≤ atSlope.mid * c + btInt.mid) :
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x := by
  obtain ⟨hGates, hCov⟩ := hStrip
  obtain ⟨hPosBot, hLtBot⟩ := band_eq_true_iff.mp hGates
  let rawXBot := B.mul (SValPt cLo).lowerBall xSmallRatio
  let xBot := rawXBot.lowerBall
  have hxBot_ok : xBot.ok = true := B_pos_ok hPosBot
  have hraw_ok : rawXBot.ok = true := by rwa [(B.lowerBall_spec rawXBot).1] at hxBot_ok
  have hsv_lb_ok : (SValPt cLo).lowerBall.ok = true := by
    have h := hraw_ok; change (B.mul _ _).ok = true at h; rw [B_mul_ok_iff] at h
    exact (band_eq_true_iff.mp h).1
  have hsv_ok : (SValPt cLo).ok = true := by rwa [(B.lowerBall_spec (SValPt cLo)).1] at hsv_lb_ok
  let xBotR := rawXBot.lbOf
  have hBM_xBot : Bmem xBot xBotR := Bmem_lowerBall_lbOf rawXBot
  have hxBot_pos : 0 < xBotR := B.pos_sound hPosBot hBM_xBot
  have hxBot_lt : xBotR < atSlope.mid * cLo.mid + btInt.mid :=
    B.lt_sound hLtBot hBM_xBot (Bmem_add (Bmem_mul hat.bmem_mid hcLo.bmem_mid) hbt.bmem_mid)
  have hcDom1 : 1 / 512 ≤ cLo.mid := hcDom.1
  have hcDom2 : cLo.mid ≤ cHi.mid := hcDom.2.1
  have hcDom3 : cHi.mid ≤ 1 / 2 := hcDom.2.2
  have hc1 : cLo.mid ≤ c := hc.1
  have hBM_sv : Bmem (SValPt cLo) (S_iso cLo.mid) :=
    Bmem_SValPt hcLo.bmem_mid (by linarith only [hcDom1]) (by linarith only [hcDom2, hcDom3])
  have hsv_le : (SValPt cLo).lbOf ≤ S_iso cLo.mid :=
    ((Bmem_iff_Icc (SValPt cLo) (S_iso cLo.mid)).mp hBM_sv hsv_ok).1
  have hBM_xSmall : Bmem xSmallRatio ((1 : ℝ) / 500) := by
    unfold xSmallRatio; simpa using Bmem_ofRat 1 500
  have hBM_raw : Bmem rawXBot ((SValPt cLo).lbOf * ((1 : ℝ) / 500)) :=
    Bmem_mul (Bmem_lowerBall_lbOf (SValPt cLo)) hBM_xSmall
  have hxBot_le_lo : xBotR ≤ S_iso cLo.mid / 500 := by
    have h1 : xBotR ≤ (SValPt cLo).lbOf * ((1 : ℝ) / 500) :=
      ((Bmem_iff_Icc rawXBot _).mp hBM_raw hraw_ok).1
    linarith only [h1, hsv_le]
  have hS_mono : S_iso cLo.mid ≤ S_iso c :=
    S_iso_strictMonoOn_left.monotoneOn
      ⟨by linarith only [hcDom1], hcDom2.trans hcDom3⟩
      ⟨by linarith only [hcDom1, hc1], hc.2.trans hcDom3⟩ hc1
  have hxBot_le_x : xBotR ≤ x := by linarith only [hxBot_le_lo, hS_mono, hxLo]
  let xTop := atSlope.mid * c + btInt.mid
  have hxBot_lt_top : xBotR < xTop := by
    have hmono : atSlope.mid * cLo.mid ≤ atSlope.mid * c :=
      mul_le_mul_of_nonneg_left hc1 hat_rng.1
    change xBotR < atSlope.mid * c + btInt.mid
    linarith only [hxBot_lt, hmono]
  let th := (x - xBotR) / (xTop - xBotR)
  have hden : 0 < xTop - xBotR := sub_pos.mpr hxBot_lt_top
  have hth0 : 0 ≤ th := div_nonneg (sub_nonneg.mpr hxBot_le_x) hden.le
  have hth1 : th ≤ 1 := (div_le_one hden).mpr (by change x - xBotR ≤ xTop - xBotR; linarith only
    [hxHi])
  have hx_eq : xBotR * (1 - th) + th * (atSlope.mid * c + btInt.mid) = x := by
    have h1 : xBotR * (1 - th) + th * xTop =
        xBotR + (x - xBotR) / (xTop - xBotR) * (xTop - xBotR) := by
      dsimp only [th]; ring
    change xBotR * (1 - th) + th * xTop = x
    rw [h1, div_mul_cancel₀ _ hden.ne']
    ring
  have hB0 : ExactBall B.zero := ⟨rfl, rfl⟩
  have hB1 : ExactBall B.one := ⟨rfl, rfl⟩
  have hmid0 : B.zero.mid = 0 := (hB0.eq_mid Bmem_zero).symm
  have hmid1 : B.one.mid = 1 := (hB1.eq_mid Bmem_one).symm
  have hCover := C4Cover_sound_exact
    (P := fun c' th' =>
      let x' := xBotR * (1 - th') + th' * (atSlope.mid * c' + btInt.mid)
      let sLo := s_real b.dLoR
      let sHi := s_real b.dHiR
      ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
        0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
        0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
        0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
        0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
        S_iso c' < cs_A b t1 t2 sLo * S_iso (c' + x' / 2) + cs_B b t1 t2 sLo * S_iso (c' - x' / 2)
          + cs_C0 b t1 t2 * x' ∧
        S_iso c' < cs_A b t1 t2 sHi * S_iso (c' + x' / 2) + cs_B b t1 t2 sHi * S_iso (c' - x' / 2)
          + cs_C0 b t1 t2 * x')
    (cLo := cLo) (cHi := cHi) (thLo := B.zero) (thHi := B.one)
    hCov hcLo hcHi hB0 hB1
    ⟨le_rfl, hcDom.2.1, le_rfl⟩
    ⟨le_rfl, by rw [hmid0, hmid1]; exact zero_le_one, le_rfl⟩
    (fun xA xB tA tB u1N u2N c' th' hxA hxB htA htB hcOrd hthOrd hLf hc' hth' => by
      rw [hmid0, hmid1] at hthOrd
      exact checkC4Leaf_sound hb hat hbt hBM_xBot hxBot_pos hxBot_lt
        ⟨hcDom.1, hcDom.2.2⟩ hat_rng hat_deg htop_rng hxA hxB htA htB hcOrd hthOrd hLf c' th' hc'
          hth')
  have hRes := hCover c th hc ⟨by rw [hmid0]; exact hth0, by rw [hmid1]; exact hth1⟩
  dsimp only at hRes
  rwa [hx_eq] at hRes

private theorem exact_ofRat (n : Int) (d : Nat)
    (hok : (B.ofRat n d).ok = true := by decide +kernel)
    (hR : (B.ofRat n d).R = 0 := by decide +kernel) :
    ExactBall (B.ofRat n d) ∧ (B.ofRat n d).mid = (n : ℝ) / (d : ℝ) := by
  have hex : ExactBall (B.ofRat n d) := ⟨hok, hR⟩
  exact ⟨hex, (hex.eq_mid (Bmem_ofRat n d)).symm⟩

private theorem C4StripHolds_at {b : BandSpec} (hb : b.Valid)
    {atSlope btInt cLo cHi : B} {a β lo hi : ℝ}
    (hat : ExactBall atSlope) (hat_m : atSlope.mid = a)
    (hbt : ExactBall btInt) (hbt_m : btInt.mid = β)
    (hcLo : ExactBall cLo) (hcLo_m : cLo.mid = lo)
    (hcHi : ExactBall cHi) (hcHi_m : cHi.mid = hi)
    (hcDom : 1 / 512 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 1 / 2)
    (hat_rng : 0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ β)
    (hat_deg : a = 2 → β = 0)
    (htop_rng : ∀ c ∈ Set.Icc lo hi, a * c + β ≤ min (2 * c) (3 / 8))
    (hStrip : C4StripHolds (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB
      atSlope btInt cLo cHi)
    {c x : ℝ} (hc : c ∈ Set.Icc lo hi)
    (hxLo : S_iso c / 500 ≤ x) (hxHi : x ≤ a * c + β) :
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x := by
  apply C4StripHolds_sound hb hat hbt hcLo hcHi
  · rwa [hcLo_m, hcHi_m]
  · rwa [hat_m, hbt_m]
  · rwa [hat_m, hbt_m]
  · rwa [hcLo_m, hcHi_m, hat_m, hbt_m]
  · exact hStrip
  · rwa [hcLo_m, hcHi_m]
  · exact hxLo
  · rwa [hat_m, hbt_m]

theorem C4BandHolds_sound {b : BandSpec} (hb : b.Valid) (hBand : C4BandHolds b)
    {c x : ℝ} (hc0 : 1 / 512 ≤ c) (hc1 : c ≤ 1 / 2)
    (hxLo : S_iso c / 500 ≤ x)
    (hxHi : x ≤ if c ≤ 1 / 16 then 2 * c else if c ≤ 5 / 16 then c + 1 / 16 else 3 / 8) :
    let sLo := s_real b.dLoR
    let sHi := s_real b.dHiR
    ∃ t1 ∈ Set.Ico (0 : ℝ) 1, ∃ t2 ∈ Set.Ico (0 : ℝ) 1,
      0 < cs_c1 b.alR b.muR b.lamR t1 sHi ∧
      0 < cs_c1 b.alR b.muR b.lamR t2 sHi ∧
      0 < cs_c2 b.alR b.muR b.lamR t1 sLo ∧
      0 < cs_c2 b.alR b.muR b.lamR t2 sLo ∧
      S_iso c < cs_A b t1 t2 sLo * S_iso (c + x / 2) + cs_B b t1 t2 sLo * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x ∧
      S_iso c < cs_A b t1 t2 sHi * S_iso (c + x / 2) + cs_B b t1 t2 sHi * S_iso (c - x / 2) + cs_C0
        b t1 t2 * x := by
  have hB0 : ExactBall B.zero := ⟨rfl, rfl⟩
  have hB1 : ExactBall B.one := ⟨rfl, rfl⟩
  have hB2 : ExactBall B.two := ⟨rfl, rfl⟩
  have hm0 : B.zero.mid = 0 := (hB0.eq_mid Bmem_zero).symm
  have hm1 : B.one.mid = 1 := (hB1.eq_mid Bmem_one).symm
  have hm2 : B.two.mid = 2 := (hB2.eq_mid Bmem_two).symm
  have hr1_512 := exact_ofRat 1 512
  have hr1_256 := exact_ofRat 1 256
  have hr1_128 := exact_ofRat 1 128
  have hr1_64 := exact_ofRat 1 64
  have hr1_32 := exact_ofRat 1 32
  have hr1_16 := exact_ofRat 1 16
  have hr1_8 := exact_ofRat 1 8
  have hr3_16 := exact_ofRat 3 16
  have hr1_4 := exact_ofRat 1 4
  have hr5_16 := exact_ofRat 5 16
  have hr3_8 := exact_ofRat 3 8
  have hr1_2 := exact_ofRat 1 2
  by_cases hc_s0 : c ≤ 1 / 16
  · rw [ite_eq_left hc_s0] at hxHi
    have hxHi' : x ≤ 2 * c + 0 := by linarith only [hxHi]
    have htop0 : ∀ lo hi : ℝ, hi ≤ 1 / 16 → ∀ u ∈ Set.Icc lo hi, 2 * u + 0 ≤ min (2 * u) (3 / 8) :=
      by
      intro lo hi hhi u ⟨_, hu2⟩
      exact le_min (by linarith only [hu2]) (by linarith only [hu2, hhi])
    obtain ⟨hs0, hs1, hs2, hs3, hs4, -⟩ := hBand.seg0
    rcases le_total c (1 / 256) with h1 | h1
    · exact C4StripHolds_at hb hB2 hm2 hB0 hm0
        hr1_512.1 (by rw [hr1_512.2]; norm_num) hr1_256.1 (by rw [hr1_256.2]; norm_num)
        (by norm_num) (by norm_num) (fun _ => rfl) (htop0 _ _ (by norm_num))
        hs0 ⟨hc0, h1⟩ hxLo hxHi'
    rcases le_total c (1 / 128) with h2 | h2
    · exact C4StripHolds_at hb hB2 hm2 hB0 hm0
        hr1_256.1 (by rw [hr1_256.2]; norm_num) hr1_128.1 (by rw [hr1_128.2]; norm_num)
        (by norm_num) (by norm_num) (fun _ => rfl) (htop0 _ _ (by norm_num))
        hs1 ⟨h1, h2⟩ hxLo hxHi'
    rcases le_total c (1 / 64) with h3 | h3
    · exact C4StripHolds_at hb hB2 hm2 hB0 hm0
        hr1_128.1 (by rw [hr1_128.2]; norm_num) hr1_64.1 (by rw [hr1_64.2]; norm_num)
        (by norm_num) (by norm_num) (fun _ => rfl) (htop0 _ _ (by norm_num))
        hs2 ⟨h2, h3⟩ hxLo hxHi'
    rcases le_total c (1 / 32) with h4 | h4
    · exact C4StripHolds_at hb hB2 hm2 hB0 hm0
        hr1_64.1 (by rw [hr1_64.2]; norm_num) hr1_32.1 (by rw [hr1_32.2]; norm_num)
        (by norm_num) (by norm_num) (fun _ => rfl) (htop0 _ _ (by norm_num))
        hs3 ⟨h3, h4⟩ hxLo hxHi'
    · exact C4StripHolds_at hb hB2 hm2 hB0 hm0
        hr1_32.1 (by rw [hr1_32.2]; norm_num) hr1_16.1 (by rw [hr1_16.2]; norm_num)
        (by norm_num) (by norm_num) (fun _ => rfl) (htop0 _ _ (by norm_num))
        hs4 ⟨h4, hc_s0⟩ hxLo hxHi'
  · rw [ite_eq_right hc_s0] at hxHi
    have hc_gt0 : 1 / 16 ≤ c := le_of_not_ge hc_s0
    by_cases hc_s1 : c ≤ 5 / 16
    · rw [ite_eq_left hc_s1] at hxHi
      have hxHi' : x ≤ 1 * c + 1 / 16 := by linarith only [hxHi]
      have htop1 : ∀ lo hi : ℝ, 1 / 16 ≤ lo → hi ≤ 5 / 16 →
          ∀ u ∈ Set.Icc lo hi, 1 * u + 1 / 16 ≤ min (2 * u) (3 / 8) := by
        intro lo hi hlo hhi u ⟨hu1, hu2⟩
        exact le_min (by linarith only [hlo, hu1]) (by linarith only [hu2, hhi])
      obtain ⟨hs0, hs1, hs2, hs3, -⟩ := hBand.seg1
      rcases le_total c (1 / 8) with h1 | h1
      · exact C4StripHolds_at hb hB1 hm1 hr1_16.1 (by rw [hr1_16.2]; norm_num)
          hr1_16.1 (by rw [hr1_16.2]; norm_num) hr1_8.1 (by rw [hr1_8.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop1 _ _ (by norm_num) (by norm_num))
          hs0 ⟨hc_gt0, h1⟩ hxLo hxHi'
      rcases le_total c (3 / 16) with h2 | h2
      · exact C4StripHolds_at hb hB1 hm1 hr1_16.1 (by rw [hr1_16.2]; norm_num)
          hr1_8.1 (by rw [hr1_8.2]; norm_num) hr3_16.1 (by rw [hr3_16.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop1 _ _ (by norm_num) (by norm_num))
          hs1 ⟨h1, h2⟩ hxLo hxHi'
      rcases le_total c (1 / 4) with h3 | h3
      · exact C4StripHolds_at hb hB1 hm1 hr1_16.1 (by rw [hr1_16.2]; norm_num)
          hr3_16.1 (by rw [hr3_16.2]; norm_num) hr1_4.1 (by rw [hr1_4.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop1 _ _ (by norm_num) (by norm_num))
          hs2 ⟨h2, h3⟩ hxLo hxHi'
      · exact C4StripHolds_at hb hB1 hm1 hr1_16.1 (by rw [hr1_16.2]; norm_num)
          hr1_4.1 (by rw [hr1_4.2]; norm_num) hr5_16.1 (by rw [hr5_16.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop1 _ _ (by norm_num) (by norm_num))
          hs3 ⟨h3, hc_s1⟩ hxLo hxHi'
    · rw [ite_eq_right hc_s1] at hxHi
      have hc_gt1 : 5 / 16 ≤ c := le_of_not_ge hc_s1
      have hxHi' : x ≤ 0 * c + 3 / 8 := by linarith only [hxHi]
      have htop2 : ∀ lo hi : ℝ, 5 / 16 ≤ lo →
          ∀ u ∈ Set.Icc lo hi, 0 * u + 3 / 8 ≤ min (2 * u) (3 / 8) := by
        intro lo hi hlo u ⟨hu1, _⟩
        exact le_min (by linarith only [hlo, hu1]) (by linarith only [hu1])
      obtain ⟨hs0, hs1, -⟩ := hBand.seg2
      rcases le_total c (3 / 8) with h1 | h1
      · exact C4StripHolds_at hb hB0 hm0 hr3_8.1 (by rw [hr3_8.2]; norm_num)
          hr5_16.1 (by rw [hr5_16.2]; norm_num) hr3_8.1 (by rw [hr3_8.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop2 _ _ (by norm_num))
          hs0 ⟨hc_gt1, h1⟩ hxLo hxHi'
      · exact C4StripHolds_at hb hB0 hm0 hr3_8.1 (by rw [hr3_8.2]; norm_num)
          hr3_8.1 (by rw [hr3_8.2]; norm_num) hr1_2.1 (by rw [hr1_2.2]; norm_num)
          (by norm_num) (by norm_num) (by norm_num) (htop2 _ _ (by norm_num))
          hs1 ⟨h1, hc1⟩ hxLo hxHi'

end YuHalf.Duality.Check4Helpers
