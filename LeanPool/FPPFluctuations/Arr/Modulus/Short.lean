/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Euclid
public import LeanPool.FPPFluctuations.Cells.Ratio
import LeanPool.FPPFluctuations.Arr.Modulus.Grid
import LeanPool.FPPFluctuations.Arr.TrialRescale
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Tube.Probability
import LeanPool.FPPFluctuations.Tube.Path
import LeanPool.FPPFluctuations.Tube.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform estimates on the short connections in the modulus argument -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Filter
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal Topology

namespace FPPFluctuations.Arr

universe u

/-- Some short connection in the endpoint boxes has excessive deviation from its chord. -/
def modulusChordBad (X : Setting.{u} 1) (L A u v K α : ℝ) : Set X.Ω :=
  {ω | ∃ x y : ℝ, |x| ≤ K ∧ |y| ≤ K ∧
    α < |prelimReal X L A ω u v (x, y) - eucCorr L A u v x y|}

private theorem modulus_short_budget {B α ε tmax : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (htmax : 0 < tmax) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ tmax ∧
      B / τ ^ 2 * Real.exp (-(α / (2 * τ ^ rhoExp))) ≤ ε := by
  have hρ : 0 < rhoExp := by norm_num [rhoExp]
  have hα₂ : 0 < α / 2 := by positivity
  have hlim : Tendsto (fun x : ℝ =>
      B * ((x ^ rhoExp) ^ (2 / rhoExp) * Real.exp (-(α / 2) * x ^ rhoExp))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / rhoExp) (α / 2) hα₂).comp
        (tendsto_rpow_atTop hρ)).const_mul B
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  let x := max R (max 1 tmax⁻¹)
  have hx₁ : 1 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  refine ⟨x⁻¹, inv_pos.mpr hx, inv_le_one_of_one_le₀ hx₁,
    (inv_le_comm₀ hx htmax).mpr ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  have hpow : (x ^ rhoExp) ^ (2 / rhoExp) = x ^ (2 : ℕ) := by
    rw [← Real.rpow_mul hx.le, show rhoExp * (2 / rhoExp) = (2 : ℝ) by field_simp [hρ.ne'],
      Real.rpow_two]
  have heav := (hR x (le_max_left _ _)).le
  rw [hpow] at heav
  have hex : α / (2 * x⁻¹ ^ rhoExp) = α / 2 * x ^ rhoExp := by
    rw [Real.inv_rpow hx.le]
    have hxp := Real.rpow_pos_of_pos hx rhoExp
    field_simp [hxp.ne']
  rw [hex, inv_pow, div_inv_eq_mul, mul_assoc]
  simpa only [neg_mul] using heav

theorem modulus_chord_bad_le (m M : ℝ) (hcell : cellEstimateRatio.{u} m M)
    {K α ε tmax : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hε : 0 < ε) (htmax : 0 < tmax) :
    ∃ τ ε₀ L₀ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ tmax ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L →
    TrialScale X L A → A ≤ ε₀ * L →
    ∀ u v : ℝ, τ ≤ v - u → v - u ≤ 2 * τ →
      X.P (modulusChordBad X L A u v K α) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, e, T, he, hcell⟩ := hcell 1 1 1 2 one_pos one_pos one_pos (by norm_num)
  let C' := max 1 C
  have hC' : 1 ≤ C' := le_max_left _ _
  have hC₀ : 0 ≤ C' := zero_le_one.trans hC'
  obtain ⟨τ, hτ, hτ₁, ht, hprob⟩ :=
    modulus_short_budget (B := (2 * K + 5) ^ 2 * C') hα hε htmax
  let a := τ / (2 * (K + 2))
  have ha : 0 < a := by dsimp [a]; positivity
  let r := τ ^ rhoExp
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  refine ⟨τ, min (e * τ / r) (a ^ 2), max (1 / τ) (T / τ), hτ, hτ₁, ht,
    lt_min (by positivity) (pow_pos ha _), ?_⟩
  intro X hX hm hρ L A hL hT hA u v huv hv
  have hLpos := zero_lt_one.trans_le hT.1
  have hApos := (Real.rpow_pos_of_pos hLpos rhoExp).trans_le hT.2.1
  let L' := τ * L
  let A' := r * A
  have hL'₁ : 1 ≤ L' := by
    have := (div_le_iff₀ hτ).mp ((le_max_left (1 / τ) (T / τ)).trans hL)
    simpa only [L', mul_comm] using this
  have hL'T : T ≤ L' := by
    have := (div_le_iff₀ hτ).mp ((le_max_right (1 / τ) (T / τ)).trans hL)
    simpa only [L', mul_comm] using this
  have hT' : TrialScale X L' A' := trialScale_rescale X hT hτ hτ₁ hL'₁
  have hA₁ : A ≤ e * τ / r * L :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hLpos.le)
  have hA' : A' ≤ e * L' := by
    dsimp [A', L']
    calc
      _ ≤ r * (e * τ / r * L) := mul_le_mul_of_nonneg_left hA₁ hr.le
      _ = _ := by field_simp
  have hA₂ : A ≤ a ^ 2 * L :=
    hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hLpos.le)
  let W := arrW L A
  have hW : 0 < W := Real.sqrt_pos.2 (mul_pos hLpos hApos)
  have hWsmall := modulus_arrW_le hLpos hA₂ ha.le
  let s := (v - u) * L
  have hs₁ : L' ≤ s := mul_le_mul_of_nonneg_right huv hLpos.le
  have hs₂ : s ≤ 2 * L' := by
    simpa only [mul_assoc, L'] using mul_le_mul_of_nonneg_right hv hLpos.le
  have hs : 0 < s := (zero_lt_one.trans_le hL'₁).trans_le hs₁
  have hsEq : u * L + s = v * L := by dsimp [s]; ring
  let w := trialW L' A' s
  have hw : τ * W ≤ w := by
    dsimp [w, L', A', r]
    rw [trialW_rescale hτ hLpos hs.le]
    exact (modulus_trialW_bounds hLpos hApos hτ hτ₁ (by norm_num : (1 : ℝ) ≤ 2)
      hs₁ (hs₂.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hLpos.le hτ₁) (by
        norm_num)))).1
  let q := trialQ L' A' s
  have hq : 0 < q := mul_pos
    (Real.rpow_pos_of_pos (div_pos hs (zero_lt_one.trans_le hL'₁)) _) (mul_pos hr hApos)
  have hq₂ : q ≤ 2 * r * A := by
    rw [mul_assoc]
    exact ratio_trialQ_le_mul (zero_lt_one.trans_le hL'₁) (mul_pos hr hApos).le hs.le
      (by norm_num) hs₂
  let I := modulusGrid K τ
  let center (i : I) := (i.val : ℝ) * τ * W
  have hcenter (i : I) : |center i| ≤ (K + 2) * W := by
    dsimp only [center]
    rw [abs_mul, abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right ((modulus_grid_center hτ i).trans (by linarith)) hW.le
  have hslope (i j : I) : |center j - center i| ≤ s := by
    refine (abs_sub _ _).trans ((add_le_add (hcenter j) (hcenter i)).trans ?_)
    calc
      _ = (2 * (K + 2)) * W := by ring
      _ ≤ (2 * (K + 2)) * (a * L) := mul_le_mul_of_nonneg_left hWsmall (by positivity)
      _ = τ * L := by dsimp [a]; field_simp
      _ ≤ _ := hs₁
  let J₀ (i : I) := vseg (u * L) (center i) w
  let J₁ (j : I) := vseg (u * L + s) (center j) w
  let Y (p : I × I) := cellDev X (J₀ p.1) (J₁ p.2)
  let E (p : I × I) : Set X.Ω := {ω | α ≤ Y p ω / A}
  let k := (2 * r)⁻¹
  have hk : 0 < k := inv_pos.mpr (by positivity)
  have hkq : k * q ≤ 1 * A := by
    rw [one_mul, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * r)]
    simpa only [mul_comm A] using hq₂
  have hE (p : I × I) :
      X.P (E p) ≤ ENNReal.ofReal (C' * Real.exp (-(α / (2 * r)))) := by
    have htail := tube_normalized_tail
      (aemeasurable_cellDev X hm hρ (J₀ p.1) (J₁ p.2))
      hApos hq one_pos hk hkq (le_max_right _ _) hC'
      (hcell X hX hm hρ L' A' hL'T hT' hA' s (by simpa only [one_mul] using hs₁) hs₂
        (u * L) (center p.1) (center p.2) w w le_rfl le_rfl
        (by simpa only [one_mul] using hslope p.1 p.2)) α
    simpa only [E, Y, k, neg_mul, inv_mul_eq_div, mul_comm α] using htail
  refine (measure_mono (t := ⋃ p, E p) ?_).trans <|
    (modulus_measure_iUnion_le X.P E hE).trans (ENNReal.ofReal_le_ofReal ?_)
  · rintro ω ⟨x, y, hx, hy, hbad⟩
    obtain ⟨i, hi⟩ := modulus_grid_cover (t := u * L) hτ hW.le hx hw
    obtain ⟨j, hj⟩ := modulus_grid_cover (t := v * L) hτ hW.le hy hw
    let P := pt (u * L) (x * W)
    let Q := pt (v * L) (y * W)
    have hEq : prelimReal X L A ω u v (x, y) - eucCorr L A u v x y =
        (X.passTime ω P Q - dist P Q) / A := by
      simp only [prelimReal, eucCorr, ← sub_div, P, Q, W]
      congr 1
      ring
    rw [hEq, abs_div, abs_of_pos hApos] at hbad
    have hPair (p₁ : Pt 1) (hp₁ : p₁ ∈ J₀ i) (p₂ : Pt 1) (hp₂ : p₂ ∈ J₁ j) :
        dist p₁ p₂ ≤ w + 2 * s := by
      have hd := dist_triangle4 p₁ (pt (u * L) (center i)) (pt (u * L + s) (center j)) p₂
      rw [dist_comm (pt (u * L + s) (center j))] at hd
      linarith only [hd, tube_cell_center_dist hp₁, tube_cell_center_dist hp₂,
        (tube_center_dist_bounds (t₀ := u * L) hs.le (hslope i j)).2]
    have hM : 0 ≤ M := hm.le.trans ((hρ ω P).1.trans (hρ ω P).2)
    have hdev := tube_abs_passTime_sub_dist_le_cellDev X hM (fun ω p => (hρ ω p).2)
      ω hPair (show P ∈ J₀ i from hi) (show Q ∈ J₁ j by simpa only [J₁, hsEq] using hj)
    exact mem_iUnion_of_mem (i, j) (hbad.le.trans (div_le_div_of_nonneg_right hdev hApos.le))
  · have hc := modulus_grid_card_le hK hτ hτ₁
    have hc' : (Fintype.card (I × I) : ℝ) ≤ ((2 * K + 5) / τ) ^ 2 := by
      rw [Fintype.card_prod, Nat.cast_mul, ← pow_two]
      exact pow_le_pow_left₀ (by positivity) hc 2
    refine (mul_le_mul_of_nonneg_right hc' ?_).trans ?_
    · exact mul_nonneg hC₀ (Real.exp_nonneg _)
    · convert hprob using 1
      rw [div_pow]
      ring

end FPPFluctuations.Arr
