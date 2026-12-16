/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Direction.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model
import LeanPool.FPPFluctuations.Direction.Geometry
import LeanPool.FPPFluctuations.Direction.Probability
import LeanPool.FPPFluctuations.Direction.StripRoute
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.SlabComparison.Cones
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # The initial cone for strip routes (growth.tex l.396–398) -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set Metric
open IsotropicVariance.Paper.Proofs.SlabComparison
open scoped ENNReal

namespace FPPFluctuations.Direction

open FPPFluctuations.Strip
universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem direction_strip_small_error {K A : ℝ} (hK : 0 < K) :
    ∃ r : ℝ, ∀ s ≥ r, 0 < s → A * s ^ ((24 : ℝ) / 25) ≤ s / (4 * K) := by
  have hlim : Tendsto (fun s : ℝ => A * s ^ (-(1 : ℝ) / 25)) atTop (nhds 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 25 by norm_num)).const_mul A
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / (4 * K) from one_div_pos.mpr (mul_pos
      (by norm_num) hK))))
  refine ⟨r, fun s hs hpos => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hr s hs) hpos.le
  rw [mul_assoc, ← Real.rpow_add_one hpos.ne',
    show -(1 : ℝ) / 25 + 1 = 24 / 25 by norm_num, one_div, mul_comm _ s, ← div_eq_mul_inv] at h
  exact h

private theorem direction_sqrt_le_shape_power {R s : ℝ} (hR : 1 ≤ R) (hs : R ≤ s) :
    Real.sqrt R ≤ s ^ ((24 : ℝ) / 25) := by
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow (zero_le_one.trans hR) hs (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le (hR.trans hs) (by norm_num))

/-- **Lemma `direction` (1)** (growth.tex l.396–398), conditional on the strip conclusion of
SHAPE-1. Near-optimal strip routes satisfy the initial cone outside a stretched exponential tail. -/
theorem measure_stripRoute_not_cone_of_shape (m M : ℝ) (X : Setting.{u} 1)
    (_hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hshape : ∀ C₁ : ℝ, 0 < C₁ →
      ∃ C c₀ σ r₀ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ n : ℝ, r / C₁ ≤ n → ∀ z : Pt 1,
        X.P {ω | ∃ x ∈ Metric.closedBall z (C₁ * r) ∩ strip n,
            ∃ y ∈ Metric.closedBall z (C₁ * r) ∩ strip n,
            C * r ^ ((24 : ℝ) / 25) < |stripDist M (X.ρ ω) n x y - dist x y|} ≤
          ENNReal.ofReal (C * Real.exp (-(c₀ * r ^ σ)))) :
    ∃ C c₀ σ R₁ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∀ R₀ : ℝ, R₁ ≤ R₀ → ∀ n : ℝ, 1 ≤ n → ∀ a : ℝ,
      X.P {ω | ∃ γ : RectifiableCurve (Pt 1), IsStripRoute M (X.ρ ω) n a (Real.sqrt R₀) γ ∧
          ∃ t ∈ Icc (0 : ℝ) 1, R₀ ≤ dist (γ.toFun t) (pt 0 a) ∧
            Pt.lon (γ.toFun t) < dist (γ.toFun t) (pt 0 a) / 2} ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ * R₀ ^ σ))) := by
  let K := max 2 (2 * M / m)
  have hK₂ : 2 ≤ K := le_max_left _ _
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le hK₂
  obtain ⟨C, c, σ, r₀, hc, hσ, ht⟩ := hshape K hK
  let A := max C 1
  have hA : 0 ≤ A := zero_le_one.trans (le_max_right C 1)
  obtain ⟨r₁, hr₁, hclose⟩ := direction_close_of_dyadic_excess
    (show 0 ≤ 3 * A + 1 by positivity)
  obtain ⟨r₂, hr₂⟩ := direction_strip_small_error (A := 2 * A + 1) hK
  let R₁ := max r₁ (max r₀ (max r₂ ((2 / m) ^ 2)))
  refine ⟨A / (1 - Real.exp (-(c * ((2 : ℝ) ^ σ - 1)))), c, σ, R₁, hc, hσ, ?_⟩
  intro R hR n hn a
  have hR₁ : r₁ ≤ R := (le_max_left _ _).trans hR
  have hR₀ : r₀ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR₂ : r₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
  hR))
  have hRsq : (2 / m) ^ 2 ≤ R := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hRone : 1 ≤ R := hr₁.trans hR₁
  have hRpos : 0 < R := zero_lt_one.trans_le hRone
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  let s (k : ℕ) := R * (2 : ℝ) ^ k
  have hsR (k : ℕ) : R ≤ s k :=
    le_mul_of_one_le_right hRpos.le (one_le_pow₀ (by norm_num))
  let z := pt 0 a
  let B (k : ℕ) := closedBall z (K * s k) ∩ strip n
  let E (k : ℕ) := {ω | s k ≤ K * n ∧ ∃ x ∈ B k, ∃ y ∈ B k,
    C * s k ^ ((24 : ℝ) / 25) < |stripDist M (X.ρ ω) n x y - dist x y|}
  have hE (k : ℕ) : X.P (E k) ≤ ENNReal.ofReal (A * Real.exp (-(c * (s k) ^ σ))) := by
    by_cases h : s k ≤ K * n
    · have hKn : s k / K ≤ n := (div_le_iff₀ hK).mpr (h.trans_eq (mul_comm _ _))
      exact (measure_mono (s := E k) (fun _ hw => hw.2)).trans
        ((ht _ (hR₀.trans (hsR k)) n hKn z).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _))))
    · have : E k = ∅ := by ext ω; simp [E, h]
      rw [this, measure_empty]
      exact zero_le
  refine (measure_mono (t := ⋃ k, E k) ?_).trans
    (direction_measure_iUnion_dyadic X.P hA hc hσ hRone E hE)
  intro ω hω
  by_contra hb
  obtain ⟨γ, hγ, t, ht, htR, hbad⟩ := hω
  let T := stripDist M (X.ρ ω) n
  have hgood (k : ℕ) (hk : s k ≤ K * n) {x y : Pt 1} (hx : x ∈ B k) (hy : y ∈ B k) :
      |T x y - dist x y| ≤ A * s k ^ ((24 : ℝ) / 25) := by
    have h := le_of_not_gt fun h => hb (mem_iUnion.mpr ⟨k, hk, x, hx, y, hy, h⟩)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg (hRpos.le.trans (hsR k)) _))
  have hσbounds : DensityBounds m M (X.ρ ω) :=
    ⟨hm, X.measurable_ρ.comp measurable_prodMk_left, fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  have hsqrt := Real.sqrt_nonneg R
  have hsqrtR : Real.sqrt R ≤ (m / 2) * R := by
    have h := Real.le_sqrt_of_sq_le hRsq
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp h) hsqrt
    rw [mul_comm (Real.sqrt R) m, mul_assoc, ← pow_two, Real.sq_sqrt hRpos.le] at hmul
    nlinarith only [hmul]
  have hsqrtMn : Real.sqrt R ≤ M * n := by
    have h := direction_strip_radius_le hσbounds hnpos.le hsqrt hγ ht
    have h' := (le_div_iff₀ hm).mp (htR.trans h)
    linarith only [h', hsqrtR]
  have hrad {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : dist (γ.toFun v) z ≤ K * n := by
    have h := direction_strip_radius_le hσbounds hnpos.le hsqrt hγ hv
    have hK' : 2 * M / m ≤ K := le_max_right _ _
    calc
      _ ≤ (M * n + Real.sqrt R) / m := h
      _ ≤ (2 * M * n) / m := by apply div_le_div_of_nonneg_right _ hm.le; linarith only [hsqrtMn]
      _ = (2 * M / m) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' hnpos.le
  have hz (k : ℕ) : z ∈ B k :=
    ⟨mem_closedBall_self (mul_nonneg hK.le (hRpos.le.trans (hsR k))), pt_zero_mem_strip hnpos.le a⟩
  have hBall (k : ℕ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
      (hd : dist (γ.toFun v) z ≤ 2 * s k) : γ.toFun v ∈ B k :=
    ⟨mem_closedBall.mpr (hd.trans (mul_le_mul_of_nonneg_right hK₂ (hRpos.le.trans (hsR k)))),
      hγ.2.2.1 v hv⟩
  have hu₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hterm : Pt.lon (γ.toFun 1) = n := hγ.2.1
  have hdTerm : n ≤ dist (γ.toFun 1) z := by
    rw [dist_comm]
    apply Proofs.Labels.le_dist_of_lon_sub hnpos.le
    change Pt.lon (γ.toFun 1) - 0 = n
    rw [hterm, sub_zero]
  have htermPos := hnpos.trans_le hdTerm
  have hend : 3 / 4 ≤ (1 : ℝ) * Pt.lon (direction (γ.toFun 1 - z)) := by
    let d := dist (γ.toFun 1) z
    obtain ⟨k, hkl, hku⟩ := direction_exists_dyadic_scale hRpos (le_max_left R d)
    change s k ≤ max R d at hkl
    change max R d < 2 * s k at hku
    have hk : s k ≤ K * n := hkl.trans (max_le (htR.trans (hrad ht)) (hrad hu₁))
    have hendB := hBall k hu₁ ((le_max_right R d).trans hku.le)
    let w := pt n a
    have hw : w ∈ terminal n := rfl
    have hdw : dist z w = n := by
      rw [Infra.Slab.dist_eq_abs_lon_sub (show Pt.tr z = Pt.tr w from rfl)]
      change |0 - n| = n
      rw [zero_sub, abs_neg, abs_of_nonneg hnpos.le]
    have hwB : w ∈ B k := by
      refine ⟨mem_closedBall.mpr ?_, ⟨hnpos.le, le_rfl⟩⟩
      rw [dist_comm, hdw]
      exact (hdTerm.trans ((le_max_right R d).trans hku.le)).trans
        (mul_le_mul_of_nonneg_right hK₂ (hRpos.le.trans (hsR k)))
    have he := (abs_le.mp (hgood k hk (hz k) hendB)).1
    rw [dist_comm z] at he
    have hw' := (abs_le.mp (hgood k hk (hz k) hwB)).2
    rw [hdw] at hw'
    have hcost : T z (γ.toFun 1) ≤ T z w + Real.sqrt R :=
      direction_strip_terminal_cost_le hσbounds hnpos.le hsqrt hγ hw
    have hsTol := direction_sqrt_le_shape_power hRone (hsR k)
    have hsmall := hr₂ (s k) (hR₂.trans (hsR k)) (hRpos.trans_le (hsR k))
    have hkd : s k ≤ K * d := hk.trans (mul_le_mul_of_nonneg_left hdTerm hK.le)
    have hsmall' : (2 * A + 1) * s k ^ ((24 : ℝ) / 25) ≤ d / 4 :=
      hsmall.trans ((div_le_div_of_nonneg_right hkd (by positivity : 0 ≤ 4 * K)).trans_eq (by
      field_simp))
    have hdn : 3 / 4 * d ≤ n := by
      change -(A * s k ^ ((24 : ℝ) / 25)) ≤ T z (γ.toFun 1) - d at he
      linarith only [he, hw', hcost, hsTol, hsmall',
        show (2 * A + 1) * s k ^ ((24 : ℝ) / 25) =
          2 * (A * s k ^ ((24 : ℝ) / 25)) + s k ^ ((24 : ℝ) / 25) by ring]
    have heq := congrArg Pt.lon (norm_smul_direction (γ.toFun 1 - z))
    rw [Pt.lon_smul, Pt.lon_sub, ← dist_eq_norm, hterm] at heq
    change d * Pt.lon (direction (γ.toFun 1 - z)) = n - 0 at heq
    rw [sub_zero] at heq
    rw [one_mul, ← mul_le_mul_iff_of_pos_left htermPos, heq]
    change d * (3 / 4) ≤ n
    linarith only [hdn]
  have hclose' := hclose R hR₁ γ.continuousOn htermPos (fun k v hv u hu hl hv' hu' => ?_) t ht htR
  · have h := direction_lon_cone (hRpos.trans_le htR) (Or.inl rfl) hend hclose'
    change _ ≤ (1 : ℝ) * (Pt.lon (γ.toFun t) - 0) at h
    rw [sub_zero, one_mul] at h
    exact hbad.not_ge h
  · have hk := hl.trans (hrad hv)
    have hu0 : u ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hu.1, hu.2⟩
    have h₁ := (abs_le.mp (hgood k hk (hz k) (hBall k hv hv'))).1
    have h₂ := (abs_le.mp (hgood k hk (hBall k hv hv') (hBall k hu0 hu'))).1
    have h₃ := (abs_le.mp (hgood k hk (hz k) (hBall k hu0 hu'))).2
    rw [dist_comm z] at h₁ h₃
    have hcost := direction_strip_ordered_defect hσbounds hnpos.le hsqrt hγ hv hu
    change T z (γ.toFun v) + T (γ.toFun v) (γ.toFun u) ≤ T z (γ.toFun u) + _ at hcost
    have htol := direction_sqrt_le_shape_power hRone (hsR k)
    change _ ≤ (3 * A + 1) * s k ^ ((24 : ℝ) / 25)
    linarith only [h₁, h₂, h₃, hcost, htol,
      show (3 * A + 1) * s k ^ ((24 : ℝ) / 25) =
        3 * (A * s k ^ ((24 : ℝ) / 25)) + s k ^ ((24 : ℝ) / 25) by ring]

end FPPFluctuations.Direction
