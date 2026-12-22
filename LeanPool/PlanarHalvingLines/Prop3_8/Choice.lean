/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_8.ChoiceInst
public import LeanPool.PlanarHalvingLines.Prop3_8.Depth
public import LeanPool.PlanarHalvingLines.Flags.Lemma5_2Eq5_2

/-! # Incompatible bounds for the choice of parameters -/

@[expose] public section

noncomputable section

open Filter

namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput Packing

open Classical in
private theorem eventually_flag_probability_bound (F : HorizontalSlopeFamily) (hp : 1 < 1 / dExp) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ (I : Set ℝ), I.OrdConnected →
        ∀ (U : Finset (Fin (F.models m).N)) (E : Finset (ℕ × Fin (F.models m).N)),
        (∀ f ∈ E, f ∈ (F.models m).F.flags → (F.models m).F.flagSlope f ∈ I ∧ f.2 ∈ U) →
        0 < (F.models m).F.prob E →
        -Real.logb 2 ((F.models m).F.r I U) ≤ dExp * (-Real.logb 2 ((F.models m).F.prob E)) +
          (1 - dExp) * max (-Real.logb 2 ((F.models m).F.prob E) - (F.models m).L2) 0 +
            ε * (F.models m).L2 := by
  intro ε hε
  obtain ⟨δ52, hδ52, m052, hu52⟩ := Flags.lemma5_2_eq5_2_unif hp prop_eq2_1_dExp ε hε
  simp only [one_div_one_div] at hu52
  filter_upwards [F.activity δ52 hδ52,
    F.increasing.tendsto_atTop.eventually (eventually_ge_atTop m052)] with m hbm hm0
  exact hu52 (F.models m).F.m hm0 (F.models m).F rfl hbm

open Classical in
private theorem eventually_flag_tree_bound (F : HorizontalSlopeFamily) (hp : 1 < 1 / dExp) :
    ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      (F.models m).flagTree.E (fun f => ∑ i ∈ range ((F.models m).stop f),
          (F.models m).flagTree.J i f) ≤
        (F.models m).Θ + η * (F.models m).L2 := by
  have hφ := F.increasing.tendsto_atTop
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  have hlogev : ∀ L0 : ℝ, ∀ᶠ m : ℕ in atTop, L0 ≤ Real.log ((F.models m).F.m : ℝ) := fun L0 =>
    hφ.eventually
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L0)
  intro η hη
  obtain ⟨δJ, hδJ, L0J, hbndJ⟩ := Forks.cor4_3_geom (1 / dExp) hp CA CI CL hCL hη
  simp only [one_div_one_div] at hbndJ
  filter_upwards [F.activity δJ hδJ, hlogev L0J,
    hφ.eventually (eventually_ge_atTop (2 : ℕ))] with m hbm hLm hm2
  have hNm : (F.models m).N ≤ 2 * (F.models m).F.m ^ 10 := by have := F.size m; omega
  exact ((F.models m).cor4_3_bound hbndJ
    (hG _ (F.models m).F (F.models m).hm (F.models m).θ (F.models m).hθ
      (F.models m).gen (F.models m).hx (F.models m).hσ)
    ((F.models m).log_inv_b_le hbm) ((F.models m).log_card_le hNm hm2) hLm).2.1

open Classical in
private theorem eventually_model_log_bound (F : HorizontalSlopeFamily) :
    ∀ c : ℝ, ∀ᶠ m in atTop, c ≤ (F.models m).L2 := by
  intro c
  obtain ⟨N0, hN0⟩ := exists_nat_gt c
  filter_upwards [F.increasing.tendsto_atTop.eventually (eventually_ge_atTop (2 ^ N0))] with m hm
  have h2m : (2 : ℝ) ^ N0 ≤ ((F.models m).F.m : ℝ) := by exact_mod_cast hm
  unfold TreeModel.L2
  rw [Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) h2m)]
  calc (2 : ℝ) ^ c ≤ 2 ^ (N0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hN0.le
    _ = 2 ^ N0 := Real.rpow_natCast 2 N0
    _ ≤ _ := h2m

open Classical in
private theorem choose_error_tolerance {ν Cs C ct c2 τ αE c3 Cv' ζ : ℝ}
    (hν : 0 < ν) (hCs0 : 0 < Cs) (hCc0 : 0 < C) (hct0 : 0 < ct)
    (hc2 : 0 < c2) (hτ0 : 0 < τ) (hαE : 0 < αE) (hc3 : 0 < c3)
    (hCv'0 : 0 < Cv') (hζ0 : 0 < ζ) (hβ0 : 0 < 1 - dExp) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ν ∧ δ ≤ ct / (4 * c2 * C) ∧
      δ ≤ τ * αE * ct / (12 * c3 * C * Cv') ∧ δ ≤ ζ * ν / (18 * C * Cv') ∧
      Cs * C * δ ≤ (1 - dExp) ^ 2 / 48 := by
  let δ : ℝ := min (min 1 ν) (min ((1 - dExp) ^ 2 / (48 * (1 + Cs) * C)) (min (ct / (4 * c2 * C))
    (min (τ * αE * ct / (12 * c3 * C * Cv')) (ζ * ν / (18 * C * Cv')))))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδν : δ ≤ ν := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : δ ≤ (1 - dExp) ^ 2 / (48 * (1 + Cs) * C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ ct / (4 * c2 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ τ * αE * ct / (12 * c3 * C * Cv') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδd : δ ≤ ζ * ν / (18 * C * Cv') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hCsCcδ : Cs * C * δ ≤ (1 - dExp) ^ 2 / 48 := by
    have := mul_le_mul_of_nonneg_left hδa (show 0 ≤ Cs * C by positivity)
    have e : Cs * C * ((1 - dExp) ^ 2 / (48 * (1 + Cs) * C)) =
        (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) := by
      field_simp
    have h1 : Cs / (1 + Cs) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only []
    have h2 : (1 - dExp) ^ 2 / 48 * (Cs / (1 + Cs)) ≤ (1 - dExp) ^ 2 / 48 :=
      mul_le_of_le_one_right (by positivity) h1
    linarith only [this, e, h2]
  exact ⟨δ, hδ0, hδ1, hδν, hδb, hδc, hδd, hCsCcδ⟩

open Classical in
private theorem choose_covering_scale {C CB Cs ζ δ : ℝ} (hζ0 : 0 < ζ) (hδ0 : 0 < δ) :
    ∃ (R : ℕ) (ρD : ℝ), 1 ≤ R ∧ 2 * C * CB * Cs / R ≤ ζ / 6 ∧
      ρD = R * δ / (2 ^ R - 1) ∧ 0 < ρD ∧ ρD ≤ δ := by
  obtain ⟨R, hR1, hR⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 * C * CB * Cs / ζ))).exists
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hu5 : 2 * C * CB * Cs / R ≤ ζ / 6 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hζ0] at hR
    linarith only [hR]
  have h2R : (1 : ℝ) < 2 ^ R := one_lt_pow₀ (by norm_num) (by omega)
  set! ρD := R * δ / (2 ^ R - 1) with hρD
  have hρD0 : 0 < ρD := div_pos (by positivity) (by linarith only [h2R])
  have hρDδ : ρD ≤ δ := by
    rw [hρD, div_le_iff₀ (by linarith only [h2R])]
    have : (R : ℝ) + 1 ≤ 2 ^ R := by
      have := Nat.lt_two_pow_self (n := R)
      exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_left this hδ0.le
    linarith only [h3]
  exact ⟨R, ρD, hR1, hu5, hρD, hρD0, hρDδ⟩

open Classical in
private theorem choose_nearby_exponent {η1 ρD : ℝ} (hη10 : 0 < η1) (hρD0 : 0 < ρD)
    (hβ0 : 0 < 1 - dExp) :
    ∃ (q ϑ : ℝ), 1 / dExp < q ∧ q ≤ 1 / dExp + 1 ∧ 0 < ϑ ∧
      ϑ ≤ (1 - dExp) ^ 2 / 48 ∧ ϑ ≤ η1 * ρD / 2 ∧ 1 / q = dExp - ϑ := by
  have hd12 : 1 / 2 ≤ dExp := half_le_dExp
  have hd0 : 0 < dExp := by linarith only [hd12]
  let ϑ₀ := min ((1 - dExp) ^ 2 / 48) (min (η1 * ρD / 2) (1 / 8))
  have hϑ₀ : 0 < ϑ₀ := by unfold ϑ₀; positivity
  have hϑ₀8 : ϑ₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hdϑ₀ : 0 < dExp - ϑ₀ := by linarith only [hϑ₀8, hd12]
  let q := min (1 / (dExp - ϑ₀)) (1 / dExp + 1)
  have hq1 : 1 / dExp < q := lt_min
    (one_div_lt_one_div_of_lt hdϑ₀ (sub_lt_self _ hϑ₀)) (lt_add_one _)
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  have hq2 : q ≤ 1 / dExp + 1 := min_le_right _ _
  let ϑ := dExp - 1 / q
  have hϑ0 : 0 < ϑ := by
    have h := one_div_lt_one_div_of_lt (by positivity) hq1
    rw [one_div_one_div] at h
    exact sub_pos.mpr h
  have hϑ : ϑ ≤ ϑ₀ := by
    have h := one_div_le_one_div_of_le hq0 (min_le_left _ _)
    rw [one_div_one_div] at h
    exact sub_le_comm.mp h
  have hϑ1 : ϑ ≤ (1 - dExp) ^ 2 / 48 := hϑ.trans (min_le_left _ _)
  have hϑ2 : ϑ ≤ η1 * ρD / 2 := hϑ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq1q : 1 / q = dExp - ϑ := (sub_sub_cancel _ _).symm
  exact ⟨q, ϑ, hq1, hq2, hϑ0, hϑ1, hϑ2, hq1q⟩

open Classical in
theorem incompatible_bounds (hd : dExp < 1) (hgood : HGood)
    (hdepth : DepthStmt) (hnextS : NextSegStmt) (hrposS : RposStmt) (hpathsS : PathsStmt)
    (hl62S : L62Stmt) (hnearS : NearStmt)
    (F : HorizontalSlopeFamily)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < (1 - dExp) * F.g0 / 10) :
    False := by
  have hd12 : 1 / 2 ≤ dExp := half_le_dExp
  have hd0 : 0 < dExp := by linarith only [hd12]
  have hβ0 : 0 < (1 - dExp) := by linarith only [hd]
  have hβ1 : (1 - dExp) ≤ 1 / 2 := by linarith only [hd12]
  have hβ2 : (1 - dExp) ^ 2 ≤ (1 - dExp) / 2 := by nlinarith only [hβ0, hβ1]
  have hp : 1 < 1 / dExp := by rw [lt_div_iff₀ hd0]; linarith only [hd]
  have hp1 : (1 : ℝ) ≤ 1 / dExp := hp.le

  have hg0 := F.g0_pos
  have hφ := F.increasing.tendsto_atTop
  have hlam0 := F.lam_pos
  have hlam01 := F.lam_lt
  have hα := F.alpha_pos
  have hα12 := F.alpha_le
  have hγ := F.gamma_pos
  have hγ1 := F.gamma_lt
  have hg1 := F.g_pos
  have hg11 := F.g_lt
  have hΛ₀1 := F.lambda_le

  have h52ev := eventually_flag_probability_bound F hp

  have hJev := eventually_flag_tree_bound F hp

  have hLev := eventually_model_log_bound F

  set! ct := -Real.logb 2 (1 - F.lam0) with hct
  have hct0 : 0 < ct :=
    neg_pos.2 (Real.logb_neg one_lt_two (by linarith only [hlam01]) (by linarith only [hlam0]))
  set! Cs := 1 / ct + 3 with hCs
  have hCs0 : 0 < Cs := by positivity
  obtain ⟨c2, hc2, hl62α⟩ := hl62S hd
  obtain ⟨αE, γE, hαE, hαE1, hγE, hGP⟩ := hgood F.lam0 F.α F.γ F.r0 hlam0 hlam01 hα hγ
  obtain ⟨c3, hc3, hl62q⟩ := hl62α αE hαE hαE1
  obtain ⟨C12, hC12, hpaths⟩ := hpathsS
  set! η1 := min (ζ / 2) (1 / 4) with hη1
  have hη1a : η1 ≤ (1 - dExp) * F.g0 / 12 :=
    (min_le_left _ _).trans (by linarith only [hζ, hζ0])
  have hη1b : η1 ≤ 1 / 4 := min_le_right _ _
  set! τ := η1 / 9 with hτ
  have hη10 : 0 < η1 := by positivity
  have hτ0 : 0 < τ := by positivity
  set! ν := Prop71.nu F.α F.g with hν_def
  have hν : 0 < ν := Prop37.nu_pos hα (by linarith only [hα12]) hg1

  let C := max 7 (2 * (1 + dExp) / c3 + 1)
  have hC7 : 7 ≤ C := le_max_left _ _
  have hCc0 : 0 < C := by linarith only [hC7]
  have hCbig : 1 ≤ c3 / 2 * C - dExp := by
    have h1 : 2 * (1 + dExp) / c3 + 1 ≤ C := le_max_right _ _
    have h2 : c3 / 2 * (2 * (1 + dExp) / c3 + 1) = 1 + dExp + c3 / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c3 / 2 by positivity)
    linarith only [h2, h3, hc3]
  set! Cv' := (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (C + 1) with hCv'
  have hCv'0 : 0 < Cv' := by positivity
  set! Λ := F.Λ0 + ν + C + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ, hΛ₀1, hν, hCc0]
  set! θA := τ / (6 * (1 + C) * (1 + Cs)) with hθA
  set! θκ := τ * (C - 1) / (3 * c3 * C * (1 + C) * (1 + Cs)) with hθκ
  set! θx := ζ / (36 * (1 + C) * (1 + Cs)) with hθx
  have hθA0 : 0 < θA := by positivity
  have hθκ0 : 0 < θκ := by
    have : 0 < C - 1 := by linarith only [hC7]
    positivity
  have hθx0 : 0 < θx := by positivity
  set! ε71 := ζ / (6 * C * (1 + Cs)) with hε71
  have hε710 : 0 < ε71 := by positivity
  obtain ⟨κx, hκx0, hκxlt, hκx_spec⟩ := exists_kappa_small hθx0
  have hκx1 := hκxlt.le
  have hkx := hκx_spec κx hκx0 le_rfl
  obtain ⟨A, hA4, hA_spec⟩ := exists_A_large hθA0
  have hA1 : 1 ≤ A := by linarith only [hA4]
  have hkA := hA_spec A le_rfl
  let b0 : ℕ := ⌈Real.logb 2 A⌉₊ + 2
  have hb0 : 4 * A ≤ (2 : ℝ) ^ b0 := four_mul_le_two_pow_jA hA1
  have hb1 : 1 ≤ b0 := one_le_jA A

  obtain ⟨κ, hκ0, hκlt, hκ_spec⟩ := exists_kappa_small hθκ0
  have hκ1 := hκlt.le
  have hkκ := hκ_spec κ hκ0 le_rfl
  obtain ⟨Jx, hJx⟩ := exists_two_pow_small (show 0 < min θA (min θκ θx) by positivity) 32
  have hJxA : 32 / (2 : ℝ) ^ Jx ≤ θA := hJx.trans (min_le_left _ _)
  have hJxκ : 32 / (2 : ℝ) ^ Jx ≤ θκ := hJx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hJxx : 32 / (2 : ℝ) ^ Jx ≤ θx := hJx.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B071, hB71⟩ := Prop37.exists_P71Concl (r0 := F.r0) (κx := κx) (A := A) (Λ := Λ)
      (ε := ε71)
    hα hα12 hγ hγ1 hg1 hg11 hκx0 (by linarith only [hκx1]) hA1 hΛ1 hε710
  obtain ⟨D0, hD0⟩ := Lemma63.hypDisp_of_scale (A := A) (κ := κ) (γ := γE) (Cc := C)
    hγE hκ0 (by linarith only [hC7])

  obtain ⟨B, hselK, hB⟩ := (F.selection.and (eventually_ge_atTop B071)).exists
  obtain ⟨CB0, K071, hK71⟩ := hB71 B hB
  let CB := max CB0 0
  have hCB : 0 ≤ CB := le_max_right _ _

  obtain ⟨δ, hδ0, hδ1, hδν, hδb, hδc, hδd, hCsCcδ⟩ :=
    choose_error_tolerance hν hCs0 hCc0 hct0 hc2 hτ0 hαE hc3 hCv'0 hζ0 hβ0

  obtain ⟨R, ρD, hR1, hu5, hρD, hρD0, hρDδ⟩ := choose_covering_scale
    (C := C) (CB := CB) (Cs := Cs) hζ0 hδ0

  obtain ⟨q, ϑ, hq1, hq2, hϑ0, hϑ1, hϑ2, hq1q⟩ := choose_nearby_exponent hη10 hρD0 hβ0

  obtain ⟨Cq, Cv, C8, hCq, hCv, hC8, hRd⟩ := exists_rdata_A hp1 prop_eq2_1_dExp hq1
  obtain ⟨c5, hc5, hL62⟩ := hl62q q hq1 hq2

  obtain ⟨kS, hks⟩ := rpow_neg_small
    (show 0 < min (F.g0 * ρD / (48 * (1 + Cs) * δ)) (τ * ρD / 144) by positivity)
  let s : ℝ := kS
  have hs0 : 0 ≤ s := Nat.cast_nonneg kS
  have hs1 : (2 : ℝ) ^ (-s) ≤ F.g0 * ρD / (48 * (1 + Cs) * δ) := hks.trans (min_le_left _ _)
  have hs2 : (2 : ℝ) ^ (-s) ≤ τ * ρD / 144 := hks.trans (min_le_right _ _)

  set! Lc := Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8 with hLc
  set! EB := |Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8| with hEB
  set! Q1 := (1 / q) * Real.logb 2 (max Cq 1) + c5 with hQ1
  have hQ10 : 0 ≤ Q1 := by
    have hq0 := (one_div_pos.mpr hd0).trans hq1
    exact add_nonneg (mul_nonneg (one_div_nonneg.mpr hq0.le)
      (Real.logb_nonneg (b := 2) (by norm_num) (le_max_right Cq 1))) hc5
  set! c'' := 24 * c3 * C * δ / (αE * ct) with hc''
  obtain ⟨kν, hkν⟩ := rpow_neg_small (show 0 < ζ / (18 * C * Cs) by positivity)
  have htρ : 0 < τ * ρD := by positivity
  suffices h : ∀ᶠ _ : ℕ in atTop, False from h.exists.choose_spec
  filter_upwards [eventually_ge_atTop (1 : ℕ), hselK, eventually_ge_atTop K071,
    eventually_le_mul_cast (96 * Cs * ((b0 : ℝ) + 1)) ((1 - dExp) ^ 2) (by positivity),
    eventually_le_mul_cast (48 * Cs * |Lc|) ((1 - dExp) ^ 2) (by positivity),
    eventually_le_mul_cast ((Real.logb 2 12 + 2 * (b0 : ℝ)) * Cs) (τ * ρD) htρ,
    eventually_le_mul_cast (EB * Cs) (τ * ρD) htρ,
    eventually_le_mul_cast ((2 + 2 * Real.logb 2 C12) * Cs) (τ * ρD) htρ,
    eventually_le_mul_cast (Q1 * Cs) (τ * ρD) htρ,
    eventually_le_mul_cast (2 * c3 * C * Cs) (τ / 3 * ρD) (by positivity),
    eventually_le_mul_cast (c'' * Cs) (τ / 3 * ρD) (by positivity),
    eventually_le_mul_cast (|Real.logb 2 Cv| * Cs) (τ * ρD) htρ,
    eventually_le_mul_cast (kν : ℝ) (ν / 3) (by positivity),
    eventually_le_mul_cast (12 * Cs * (1 + CB)) (ζ * ρD) (by positivity),
    eventually_le_mul_cast (D0 * 2 ^ R) δ hδ0] with
    K hK1' hselM hKbound kK1 kK2 kK3 kK4 kK5 kK6 kK7 kK8 kK9 kK10 kK11 kK12
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK1'
  have hK71' : Prop37.P71Concl F.α F.γ F.g κx A Λ ε71 F.r0 B CB0 K := hK71 K hKbound
  have hP : Prop37.P71Concl F.α F.γ F.g κx A Λ ε71 F.r0 B CB K := by
    intro Ω ρ _ _ σ' P x y S n' balanced hy
    obtain ⟨E, X, h1, h2, h3⟩ := hK71' σ' P x y S n' balanced hy
    exact ⟨E, X, h1, h2.trans (le_max_left _ _), h3⟩
  have hδK0 : 0 < δ * K := by positivity
  have hDb : Rectangles.Dbar (δ * K) R = ρD * K := by
    rw [hρD]
    exact Dbar_eq hδK0 hR1

  let ε52 := min ((1 - dExp) ^ 2 / 48) (τ * ρD / 3)
  have hε520 : 0 < ε52 := by positivity
  have hε52a : ε52 ≤ (1 - dExp) ^ 2 / 48 := min_le_left _ _
  have hε52b : ε52 ≤ τ * ρD / 3 := min_le_right _ _
  let η := min (1 / 2) (min (τ * ρD / 1152) (F.g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ)))
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : η ≤ τ * ρD / 1152 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ F.g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  suffices h : ∀ᶠ _ : ℕ in atTop, False from h.exists.choose_spec
  filter_upwards [hφ.eventually (eventually_ge_atTop (2 : ℕ)), F.activity 1 one_pos,
    h52ev ε52 hε520, hJev η hη0, hselM, hLev 1, hLev K,
    hLev (64 * s / (1 - dExp)), hLev (144 * s / (1 - dExp) ^ 2),
    hLev (3 * c3 * C * δ * K * (1 + 4 / αE) / (2 * τ * ρD)), hLev (δ * K / 7)] with
    m hm2 hbm1 h52m hJm hselm hL1 hLK hLs1 hLs2 hLc3 hLδ
  have hNup : (F.models m).N ≤ 2 * (F.models m).F.m ^ 10 := by have := F.size m; omega
  have hNlow := (F.size m).ge

  let S := fun o => (F.models m).flagTree.E
    ((F.models m).nsel F.lam0 F.α F.γ F.r0 K B F.g F.Λ0 o)
  obtain ⟨o, ho, hmax⟩ := (range K).exists_max_image S ⟨0, mem_range.mpr hK1'⟩
  have hmany : F.g0 * ((F.models m).L2 / K) ≤ S o := by
    rw [← mul_div_assoc, div_le_iff₀ hKr, mul_comm (S o)]
    refine hselm.trans ?_
    calc
      ∑ i ∈ range K, S i ≤ ∑ _i ∈ range K, S o := sum_le_sum hmax
      _ = (K : ℝ) * S o := by rw [sum_const, card_range, nsmul_eq_mul]
  obtain ⟨hW, hbound⟩ :=
      horizontal_bounds_step hd hnextS hrposS hnearS hdepth hd0 hβ0 hβ2 hlam0 hlam01 hα hα12
        hg0 hg1 hΛ₀1 hct hct0 hCs hCs0 hc2 hc3 hαE hC12 hGP hpaths hC7 hCc0 hCbig hη1a hη1b hτ
        hζ0 hτ0 hCv' hCv'0 hν_def hν hΛ hθA hθκ hθx hkA hkκ hkx hJxA hJxκ hJxx hA4 hb0 hb1
        hκ0 hκ1 hκx0 hκx1 hε71 hCB hD0 hδ0 hδ1 hδν hδb hδc hδd hCsCcδ hR1 hu5 hρD0 hρDδ
        hϑ0 hϑ1 hϑ2 hq1q hq1 hCq hCv hC8 hRd hc5 hL62 hs0 hs1 hs2 hLc hEB hQ1 hQ10 hc'' hkν hKr
        kK1 kK2 kK3 kK4 kK5 kK6 kK7 kK8 kK9 kK10 kK11 kK12 hP hδK0 hDb hε520 hε52a hε52b hη0
        hη2 hη3 hη4 (F.models m) hL1 hLK hLs1 hLs2 hLc3 hLδ hm2 hNup hNlow hbm1 h52m hJm
            (mem_range.mp ho)
  let D := Rectangles.Dbar (δ * K) R
  let W := D * ((F.models m).L2 / K)
  change 0 < W at hW
  change (1 - dExp) * (D * S o) - (1 - dExp) * F.g0 / 2 * W ≤ ζ * W at hbound
  have hD : 0 < D := by unfold D; rw [hDb]; exact mul_pos hρD0 hKr
  have hl : (1 - dExp) * F.g0 / 2 * W ≤ ζ * W := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmany hD.le) hβ0.le
    unfold W at hbound ⊢
    linarith only [h, hbound]
  exact (not_lt_of_ge hl) (mul_lt_mul_of_pos_right (by linarith only [hζ0, hζ]) hW)

end Prop38
end Halving
