/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Exp.Tail
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.LocalizedVersion
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.FiniteMesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Annular exceptional events (growth.tex l.700–708)

A finite mesh bounds the passage-time errors in the annular test. The mesh event
is measurable in the larger annulus by localization of each endpoint pair.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace FPPFluctuations.Usable

open BoundJ Exp Record

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem ann_mem_cube {x z : Pt 1} {R : ℝ} (hx : dist x z ≤ R) :
    x ∈ cubeAround z R := by
  intro i
  rw [dist_eq_norm] at hx
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Proofs.Profiles.abs_lon_le_norm (x - z)).trans hx
  · exact (Proofs.Profiles.abs_tr_apply_le_norm (x - z) j).trans hx

private theorem exists_ann_mesh (z : Pt 1) {r c : ℝ} (hr : 1 ≤ r) (hc : c ≤ 1) :
    ∃ J : Finset (Pt 1 × Pt 1), (J.card : ℝ) ≤ (7 * r) ^ 4 ∧
      (∀ p ∈ J, r - 1 ≤ dist p.1 z ∧ dist p.1 z ≤ 2 * r + 1 ∧
        dist p.1 p.2 ≤ c * r + 2) ∧
      ∀ x ∈ annulus z r (2 * r), ∀ y : Pt 1, dist x y ≤ c * r →
        ∃ p ∈ J, dist x p.1 ≤ 1 ∧ dist y p.2 ≤ 1 := by
  classical
  obtain ⟨G, _, hcard, _, hcover⟩ :=
    Proofs.SlabComparison.exists_unit_mesh z (L := 3 * r) (by linarith only [hr])
  let J := (G.product G).filter fun p =>
    r - 1 ≤ dist p.1 z ∧ dist p.1 z ≤ 2 * r + 1 ∧ dist p.1 p.2 ≤ c * r + 2
  have hGc : (G.card : ℝ) ≤ (7 * r) ^ 2 := by
    have hg : G.card ≤ ⌈6 * r⌉₊ ^ 2 := by
      have hmsh : ((1 : ℝ) + 1) * (3 * r) = 6 * r := by ring
      simpa only [Nat.cast_one, Nat.reduceAdd, hmsh] using hcard
    have hceil : (⌈6 * r⌉₊ : ℝ) ≤ 7 * r := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ 6 * r by linarith only [hr])
      linarith only [hh, hr]
    exact (by exact_mod_cast hg : (G.card : ℝ) ≤ (⌈6 * r⌉₊ : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _)
  have hJc : (J.card : ℝ) ≤ (7 * r) ^ 4 := by
    have hJ : J.card ≤ G.card * G.card :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_product G G)
    calc
      _ ≤ (G.card : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast hJ
      _ ≤ ((7 * r) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hGc _
      _ = _ := by ring
  refine ⟨J, hJc, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  intro x hx y hxy
  change r ≤ dist x z ∧ dist x z ≤ 2 * r at hx
  have hcr : c * r ≤ r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (zero_le_one.trans hr)
  have hy : dist y z ≤ 3 * r := by
    have ht := dist_triangle y x z
    rw [dist_comm y x] at ht
    linarith only [ht, hxy, hx.2, hcr]
  obtain ⟨a, ha, hxa⟩ := hcover x (ann_mem_cube (by linarith only [hx.2, hr]))
  obtain ⟨b, hb, hyb⟩ := hcover y (ann_mem_cube hy)
  refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, hxa, hyb⟩
  have hax := abs_le.mp ((abs_dist_sub_le x a z).trans hxa)
  have ht := dist_triangle4 a x y b
  rw [dist_comm a x] at ht
  exact ⟨by linarith only [hax.2, hx.1], by linarith only [hax.1, hx.2],
    by linarith only [ht, hxa, hyb, hxy]⟩

private theorem ann_localization {m M c r : ℝ} {a b z : Pt 1}
    (hm : 0 < m) (hM : 0 ≤ M) (hc : M * c ≤ m / 4) (hr : 1 ≤ r)
    (hlarge : (2 * M + 1) / m + 3 ≤ r / 4)
    (ha : r - 1 ≤ dist a z) (ha' : dist a z ≤ 2 * r + 1) (hab : dist a b ≤ c * r + 2) :
    ball a ((M * dist a b + 1) / m + 2) ⊆ annulus z (r / 2) (4 * r) := by
  have hMul := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hr)
  have hRad : (M * dist a b + 1) / m + 2 ≤ r / 2 - 1 := by
    have hD := mul_le_mul_of_nonneg_left hab hM
    have hdiv : (M * dist a b + 1) / m ≤ r / 4 + (2 * M + 1) / m := by
      apply (div_le_iff₀ hm).2
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith only [hD, hMul]
    linarith only [hdiv, hlarge]
  intro x hx
  change r / 2 ≤ dist x z ∧ dist x z ≤ 4 * r
  have h := abs_le.mp ((abs_dist_sub_le x a z).trans (mem_ball.mp hx).le)
  exact ⟨by linarith only [h.1, hRad, ha], by linarith only [h.2, hRad, ha', hr]⟩

private theorem ann_passTime_tail_eq (X : Setting.{u} 1) (a b : Pt 1) (v : ℝ) :
    X.P {ω | v < |X.passTime ω a b - dist a b|} =
      X.P {ω | v < |X.TRV (dist a b) ω - dist a b|} := by
  let S : Set ℝ := {t | v < |t - dist a b|}
  have hf : Measurable (fun t : ℝ => |t - dist a b|) :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  have hpass := Proofs.Profiles.aemeasurable_passTime (X := X) a b
  have hTRV : AEMeasurable (X.TRV (dist a b)) X.P :=
    Proofs.Profiles.aemeasurable_passTime (X := X) 0 (dist a b • e₁)
  change X.P ((fun ω => X.passTime ω a b) ⁻¹' S) = X.P (X.TRV (dist a b) ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable hpass hS, ← Measure.map_apply_of_aemeasurable hTRV hS,
    Proofs.Profiles.map_passTime_eq_map_TRV (X := X) (by decide : 1 ≤ (1 : ℕ)) a b]

private theorem ann_error_le (X : Setting.{u} 1) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ ω x, X.ρ ω x ≤ M) (ω : X.Ω) {x y a b : Pt 1}
    (ha : dist x a ≤ 1) (hb : dist y b ≤ 1) :
    |X.passTime ω x y - dist x y| ≤ |X.passTime ω a b - dist a b| + 2 * (M + 1) := by
  have hsum : dist x a + dist y b ≤ 2 := by linarith only [ha, hb]
  have hT := (Proofs.Profiles.abs_passTime_sub_le hX hM ω x y a b).trans
    (mul_le_mul_of_nonneg_left hsum hM)
  have hd : |dist x y - dist a b| ≤ dist x a + dist y b := by
    apply abs_le.mpr
    have h₁ := dist_triangle4 x a b y
    have h₂ := dist_triangle4 a x y b
    rw [dist_comm b y] at h₁
    rw [dist_comm a x] at h₂
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have herr :
      |(X.passTime ω x y - dist x y) - (X.passTime ω a b - dist a b)| ≤ 2 * (M + 1) := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith only [hT, hd.trans hsum])
  linarith only [herr, abs_sub_abs_le_abs_sub
    (X.passTime ω x y - dist x y) (X.passTime ω a b - dist a b)]

private theorem eventually_ann_scale {A : ℝ} (hA : 0 < A) {L : ℝ} (hL : 1 ≤ L) (K : ℝ) :
    ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ 1 ≤ unitsK A h ∧ K ≤ (unitsK A h : ℝ) ∧
      L * unitsK A h ≤ h := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hδ : 0 < 1 / (2 * L * A) := by positivity
  have hlogSmall := Real.isLittleO_log_id_atTop.bound hδ
  have hlogLarge := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 K / A)
  filter_upwards [hlogSmall, hlogLarge, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * L)] with h hs hl hh hhL
  have hlog := Real.log_nonneg hh
  have hk := Nat.le_ceil (A * Real.log h)
  have hbig : max 1 K ≤ (unitsK A h : ℝ) := by
    exact (by simpa only [mul_comm] using (div_le_iff₀ hA).mp hl : max 1 K ≤ A * Real.log h).trans
      hk
  refine ⟨hh, ?_, (le_max_right _ _).trans hbig, ?_⟩
  · exact_mod_cast (le_max_left _ _).trans hbig
  · change ‖Real.log h‖ ≤ (1 / (2 * L * A)) * ‖h‖ at hs
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (zero_le_one.trans hh)] at hs
    have hs' := (le_div_iff₀ (show 0 < 2 * L * A by positivity)).mp
      (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs : Real.log h ≤ h / (2 * L * A))
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg hA.le hlog)).le
    change L * (⌈A * Real.log h⌉₊ : ℝ) ≤ h
    linarith only [mul_le_mul_of_nonneg_left hceil hL₀.le, hs', hhL]

private theorem ann_mesh_budget {C d ν A h r : ℝ} {k : ℕ}
    (hν : 0 < ν) (hd : 0 < d) (hh : 1 ≤ h) (hr : 0 ≤ r)
    (hrh : r ≤ h ^ (5000 : ℝ)) (hCh : 7 ^ 4 * C ≤ h)
    (hA : 20001 / (d * ν) ≤ A) (hk : A * Real.log h ≤ (k : ℝ))
    {u : ℝ} (hu : ν ≤ u) :
    (7 * r) ^ 4 * (C * Real.exp (-(2 * d * u * k))) ≤ Real.exp (-(d * u * k)) := by
  have hpow : r ^ 4 ≤ h ^ (20000 : ℝ) := by
    calc
      _ ≤ (h ^ (5000 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ hr hrh _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hh)]
        norm_num
  have hpoly : (7 * r) ^ 4 * C ≤ h ^ (20001 : ℝ) := by
    rw [mul_pow, mul_right_comm]
    calc
      _ ≤ h * h ^ (20000 : ℝ) :=
        mul_le_mul hCh hpow (by positivity) (zero_le_one.trans hh)
      _ = _ := by
        conv_lhs => arg 1; rw [← Real.rpow_one h]
        rw [← Real.rpow_add (zero_lt_one.trans_le hh)]
        norm_num
  have hdk : 20001 * Real.log h ≤ d * u * k := by
    have hA' := (div_le_iff₀ (mul_pos hd hν)).mp hA
    have hlog := mul_le_mul_of_nonneg_right hA' (Real.log_nonneg hh)
    have hνk := mul_le_mul_of_nonneg_left hk (mul_pos hd hν).le
    have huk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd.le)
      (Nat.cast_nonneg k)
    linarith only [hlog, hνk, huk]
  have hpolyExp : (7 * r) ^ 4 * C ≤ Real.exp (d * u * k) := hpoly.trans (by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hh), mul_comm (Real.log h)]
    exact Real.exp_le_exp.mpr hdk)
  calc
    _ = ((7 * r) ^ 4 * C) * Real.exp (-(2 * d * u * k)) := by ring
    _ ≤ Real.exp (d * u * k) * Real.exp (-(2 * d * u * k)) :=
      mul_le_mul_of_nonneg_right hpolyExp (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- **USABLE-a** (eqs. `Zj`, `Ztail`, l.700–708). For displacement `c₁ r` with
`c₁ ≤ m/(4M)`, the annular test at radius `r ∈ [h, h^5000]` with accuracy `u k R(r/k)`,
`u ≥ ν`, fails with probability at most `exp(−c_ν u k)`, on an event of the noise in the annulus
`[r/2, 4r]`. Unit-net pairs, `Exp.measure_abs_TRV_gt_of_growth` (`l = r`, `B = 1`), the net power
absorbed into half the rate by `A ≥ A₀(ν)`, localized versions
(`exists_localized_passTime_version`) of the net passage times. -/
theorem exists_annTest_event_of_growth (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C) :
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ m / (4 * M) → ∀ ν : ℝ, 0 < ν → ∃ c_ν : ℝ, 0 < c_ν ∧
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ (z : Pt 1) (r : ℝ), h ≤ r → r ≤ h ^ (5000 : ℝ) → ∀ u : ℝ, ν ≤ u →
      ∃ Z : Set X.Ω, MeasurableSet[X.info (annulus z (r / 2) (4 * r))] Z ∧
        X.P Z ≤ ENNReal.ofReal (Real.exp (-(c_ν * u * unitsK A h))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ Z →
          AnnTest X z r c₁ (u * (unitsK A h * envelope X (r / unitsK A h))) ω := by
  classical
  intro c₁ _ hc₁ ν hν
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure X.P
  have hmM := (hX ω₀ 0).1.trans (hX ω₀ 0).2
  have hM := hm.trans_le hmM
  have hMc : M * c₁ ≤ m / 4 := by
    have hc := (le_div_iff₀ (show 0 < 4 * M by positivity)).mp hc₁
    linarith only [hc]
  have hc : c₁ ≤ 1 / 4 := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [hMc, hmM]
  obtain ⟨CR, _, hCR⟩ := hgrowth
  obtain ⟨C, c, hcpos, htail⟩ :=
    measure_abs_TRV_gt_of_growth m M CR 1 (ν / 2) zero_lt_one (by positivity)
  obtain ⟨L, htail⟩ := htail X hnorm hm hX hCR
  let d := c / 4
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, max 1 (20001 / (d * ν)), ?_⟩
  intro A hA
  have hApos : 0 < A := zero_lt_one.trans_le ((le_max_left _ _).trans hA)
  let K := 4 * (M + 1) / ν
  let C' := max 1 C
  have hC' : 0 ≤ C' := zero_le_one.trans (le_max_left _ _)
  obtain ⟨h₁, hh₁⟩ := eventually_atTop.1
    (eventually_ann_scale hApos (le_max_left 1 L) K)
  let R₀ := max (4 * ((2 * M + 1) / m + 3)) (7 ^ 4 * C')
  refine ⟨max h₁ (max 4 R₀), ?_⟩
  intro h hh z r hhr hrh u hu
  obtain ⟨hhone, hk, hK, hLk⟩ := hh₁ h ((le_max_left _ _).trans hh)
  have hhR : R₀ ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hr₄ : 4 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans (hh.trans hhr))
  have hr₁ : 1 ≤ r := hhone.trans hhr
  let k := unitsK A h
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hLr : max 1 L ≤ r / k := (le_div_iff₀ hkpos).2 (hLk.trans hhr)
  have henv : 1 ≤ envelope X (r / k) := by
    have h₁ := (le_max_left 1 L).trans hLr
    exact (Real.one_le_rpow h₁ (by norm_num [rhoExp])).trans (trialScale_envelope X h₁).2.1
  let v := u * (k * envelope X (r / k))
  have hv : 2 * (M + 1) ≤ v / 2 := by
    have hK' := (div_le_iff₀ hν).mp hK
    have hνk := mul_le_mul_of_nonneg_right hu hkpos.le
    have hu₀ := hν.le.trans hu
    have hv' : u * k ≤ v := by
      dsimp only [v]
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hu₀ hkpos.le) henv
    linarith only [hK', hνk, hv']
  obtain ⟨J, hJcard, hJ, hcover⟩ := exists_ann_mesh z hr₁ (by linarith only [hc])
  have hR : (2 * M + 1) / m + 3 ≤ r / 4 := by
    have hh' := (le_max_left _ _ : 4 * ((2 * M + 1) / m + 3) ≤ R₀).trans (hhR.trans hhr)
    linarith only [hh']
  let S := annulus z (r / 2) (4 * r)
  have hversion (p : J) : ∃ V : X.Ω → ℝ, Measurable[X.info S] V ∧
      V =ᵐ[X.P] fun ω => X.passTime ω p.val.1 p.val.2 := by
    obtain ⟨V, hV, hEq⟩ := Proofs.Classical.exists_localized_passTime_version X hm hX
      p.val.1 p.val.2
    obtain ⟨ha, ha', hab⟩ := hJ p.val p.property
    exact ⟨V, hV.mono (X.info_mono (ann_localization hm hM.le hMc hr₁ hR ha ha' hab)) le_rfl, hEq⟩
  choose V hV hEq using hversion
  let E (p : J) : Set X.Ω := {ω | v / 2 < |V p ω - dist p.val.1 p.val.2|}
  let Z := ⋃ p : J, E p
  have hE (p : J) : X.P (E p) ≤ ENNReal.ofReal (C' * Real.exp (-(2 * d * u * k))) := by
    let a := p.val.1
    let b := p.val.2
    have hdist : dist a b ≤ 1 * r := by
      have h := (hJ p.val p.property).2.2
      have hcr := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hr₁)
      linarith only [h, hcr, hr₄]
    have hEqE : E p =ᵐ[X.P] {ω | v / 2 < |X.passTime ω a b - dist a b|} := by
      filter_upwards [hEq p] with ω hω
      change (v / 2 < |V p ω - dist a b|) ↔ (v / 2 < |X.passTime ω a b - dist a b|)
      rw [hω]
    rw [measure_congr hEqE, ann_passTime_tail_eq]
    have ht := htail k hk r ((le_max_right 1 L).trans hLr)
      (dist a b) dist_nonneg hdist (u / 2) (by linarith only [hu])
    have hv₂ : v / 2 = u / 2 * k * envelope X (r / k) := by dsimp only [v]; ring
    have hexp : -(c * (u / 2) * k) = -(2 * d * u * k) := by dsimp only [d]; ring
    rw [← hv₂, hexp] at ht
    exact ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right 1 C) (Real.exp_pos _).le))
  have hEm (p : J) : MeasurableSet[X.info S] (E p) := by
    have hf : Measurable (fun t : ℝ => |t - dist p.val.1 p.val.2|) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    exact measurableSet_lt measurable_const (hf.comp (hV p))
  refine ⟨Z, MeasurableSet.iUnion hEm, ?_, ?_⟩
  · calc
      X.P Z ≤ ∑ p : J, X.P (E p) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : J, ENNReal.ofReal (C' * Real.exp (-(2 * d * u * k))) :=
        Finset.sum_le_sum fun p _ => hE p
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hJcard (mul_nonneg hC' (Real.exp_pos _).le)).trans ?_
        exact ann_mesh_budget hν hd hhone (zero_le_one.trans hr₁) hrh
          ((le_max_right _ _ : 7 ^ 4 * C' ≤ R₀).trans hhR)
          ((le_max_right _ _).trans hA) (Nat.le_ceil _) hu
  · filter_upwards [ae_all_iff.2 hEq] with ω hω hωZ
    intro x hx y hxy
    obtain ⟨p, hp, hxp, hyp⟩ := hcover x hx y hxy
    let q : J := ⟨p, hp⟩
    have hnE : ω ∉ E q := fun hmem => hωZ (mem_iUnion.mpr ⟨q, hmem⟩)
    have hq : |X.passTime ω p.1 p.2 - dist p.1 p.2| ≤ v / 2 := by
      apply le_of_not_gt
      change ¬ v / 2 < |V q ω - dist p.1 p.2| at hnE
      rwa [hω q] at hnE
    have hi := ann_error_le X hM.le (fun ω x => (hX ω x).2) ω hxp hyp
    change |X.passTime ω x y - dist x y| ≤ v
    linarith only [hi, hq, hv]

end FPPFluctuations.Usable
