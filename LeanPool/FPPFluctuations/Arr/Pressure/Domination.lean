/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Pressure.Defs
import LeanPool.FPPFluctuations.Arr.Pressure.Geometry
import LeanPool.FPPFluctuations.Cells.DevApi
import LeanPool.FPPFluctuations.Cells.Ratio
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.Tube.Geometry
import Mathlib.Data.Int.Interval

/-! # Summable domination for prelimit pressure

Below the cutoff the Euclidean chord penalty controls the jump index. A fixed
finite grid in each cell reduces the random error to the cell moment estimate.
Above the cutoff the step cost is deterministic.
-/

public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open FPPFluctuations.Strip FPPFluctuations.Tube FPPFluctuations.Cells FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Arr

universe u

private def pressureGrid (h q : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈h / (2 * q) + 1⌉) ⌈h / (2 * q) + 1⌉

private theorem pressure_grid_center {h q : ℝ} (hq : 0 < q) (i : pressureGrid h q) :
    |(i.val : ℝ) * q| ≤ h / 2 + 2 * q := by
  have hi := Finset.mem_Icc.mp i.property
  have hlo : -(⌈h / (2 * q) + 1⌉ : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi.1
  have hhi : (i.val : ℝ) ≤ (⌈h / (2 * q) + 1⌉ : ℝ) := by exact_mod_cast hi.2
  rw [abs_mul, abs_of_pos hq]
  apply (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) hq.le).trans
  have H := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (h / (2 * q) + 1)).le hq.le
  convert H using 1
  field_simp [hq.ne']
  ring

private theorem pressure_grid_cover {h q W x t : ℝ} {j : ℤ} (hq : 0 < q) (hW : 0 ≤ W)
    (hx : x ∈ pressureCell h j) {w : ℝ} (hw : q * W ≤ w) :
    ∃ i : pressureGrid h q, pt t (x * W) ∈ vseg t ((h * j + (i.val : ℝ) * q) * W) w := by
  obtain ⟨i, hi⟩ := tube_floor_cell (x - h * j) hq
  have hi' : |(i : ℝ)| ≤ h / (2 * q) + 1 := by
    have H := abs_sub_le ((i : ℝ) * q) (x - h * j) 0
    rw [sub_zero, sub_zero, abs_sub_comm ((i : ℝ) * q), abs_mul, abs_of_pos hq] at H
    rw [show h / (2 * q) + 1 = (h / 2 + q) / q by field_simp [hq.ne'],
      le_div_iff₀ hq]
    linarith only [H, hi, pressureCell_abs_sub hx, hq]
  have hi'' : i ∈ pressureGrid h q := by
    have H := abs_le.mp (hi'.trans (Int.le_ceil _))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast H.1, by exact_mod_cast H.2⟩
  refine ⟨⟨i, hi''⟩, tube_lon_pt _ _, ?_⟩
  rw [tube_trv_pt, ← sub_mul, abs_mul, abs_of_nonneg hW,
    show x - (h * j + (i : ℝ) * q) = x - h * j - (i : ℝ) * q by ring]
  exact (mul_le_mul_of_nonneg_right hi hW).trans (by linarith only [hw])

private theorem pressure_vseg_bounded (t y w : ℝ) : Bornology.IsBounded (vseg t y w) := by
  refine (Metric.isBounded_closedBall (x := pt t y) (r := w / 2)).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, ← tube_pt_eta p, hp.1, tube_dist_same_lon]
  exact hp.2

private theorem pressure_cellMin_attained (X : Setting.{u} 1) (L A r h : ℝ) (hh : 0 < h)
    (j : ℤ) (ω : X.Ω) :
    ∃ x ∈ pressureCell h 0, ∃ y ∈ pressureCell h j,
      cellMinPrelim X L A r h j ω = prelimReal X L A ω 0 r (x, y) := by
  have hc := continuous_prelimReal X L A ω 0 r
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((pressureCell_nonempty hh.le 0).prod (pressureCell_nonempty hh.le j)) hc.continuousOn
  refine ⟨p.1, hp.1, p.2, hp.2, le_antisymm ?_ ?_⟩
  · exact pressure_cellInf_le hc ⟨p.1, by rw [← pressureCell_zero]; exact hp.1⟩ ⟨p.2, hp.2⟩
  · refine le_pressure_cellInf (by linarith only [hh]) (by linarith only [hh]) fun x y => ?_
    exact hmin ⟨by change ↑x ∈ pressureCell h 0; rw [pressureCell_zero]; exact x.property,
        y.property⟩

private theorem pressure_grid_center_slope {h q W B r L : ℝ} {j : ℤ}
    (hh : 0 < h) (hq : 0 < q) (hW : 0 ≤ W)
    (hj : |(j : ℝ)| * h * W ≤ B * r * L) (hWR : 2 * (h / 2 + 2 * q) * W ≤ r * L)
    (i₀ i₁ : pressureGrid h q) :
    |(h * j + (i₁.val : ℝ) * q) * W - ((i₀.val : ℝ) * q) * W| ≤ (B + 1) * (r * L) := by
  have hc₁ := pressure_grid_center hq i₀
  have hc₂ := pressure_grid_center hq i₁
  have hcent := abs_add_le (h * (j : ℝ)) ((i₁.val : ℝ) * q - (i₀.val : ℝ) * q)
  have hdif := abs_sub ((i₁.val : ℝ) * q) ((i₀.val : ℝ) * q)
  rw [abs_mul, abs_of_pos hh, mul_comm h |(j : ℝ)|] at hcent
  rw [← sub_mul, show h * (j : ℝ) + (i₁.val : ℝ) * q - (i₀.val : ℝ) * q =
    h * (j : ℝ) + ((i₁.val : ℝ) * q - (i₀.val : ℝ) * q) by ring,
    abs_mul, abs_of_nonneg hW]
  have hb : |h * (j : ℝ) + ((i₁.val : ℝ) * q - (i₀.val : ℝ) * q)| ≤
      |(j : ℝ)| * h + 2 * (h / 2 + 2 * q) := by linarith only [hcent, hdif, hc₁, hc₂]
  have H := mul_le_mul_of_nonneg_right hb hW
  rw [add_mul] at H
  nlinarith only [H, hj, hWR]

private theorem pressure_grid_point (X : Setting.{u} 1) {m M L A r h B c₀ lam q U c : ℝ} {j : ℤ}
    (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (hL : 0 < L) (hA : 0 < A) (hr : 0 < r) (hh : 0 < h) (hB : 0 < B) (hlam : 0 < lam)
    (hq : 0 < q) (hQ : 0 < trialQ L A (r * L)) (hQU : trialQ L A (r * L) ≤ U * A)
    (hqW : q * arrW L A ≤ trialW L A (r * L)) (hWs : h * arrW L A ≤ r * L)
    (hj : |(j : ℝ)| * h * arrW L A ≤ B * r * L)
    (hc : c ≤ lam * (h ^ 2 / (2 * (B + 2) * r))) (ω : X.Ω) :
    let W := arrW L A
    let s := r * L
    let w := trialW L A s
    let K := h ^ 2 / (2 * (B + 2) * r)
    ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B c₀ j ω)) ≤
      ENNReal.ofReal (Real.exp (2 * lam * K) * Real.exp (-c * |(j : ℝ)|)) *
      ∑ ij : pressureGrid h q × pressureGrid h q, ENNReal.ofReal (Real.exp ((lam * U) *
        cellDev X (vseg 0 (((ij.1.val : ℝ) * q) * W) w)
          (vseg s ((h * j + (ij.2.val : ℝ) * q) * W) w) ω / trialQ L A s)) := by
  classical
  let W := arrW L A
  let s := r * L
  let Q := trialQ L A s
  let w := trialW L A s
  let G := pressureGrid h q × pressureGrid h q
  let I (i : pressureGrid h q) := vseg 0 (((i.val : ℝ) * q) * W) w
  let J (i : pressureGrid h q) := vseg s ((h * j + (i.val : ℝ) * q) * W) w
  let D (ij : G) := cellDev X (I ij.1) (J ij.2)
  let E (ij : G) (ω : X.Ω) := ENNReal.ofReal (Real.exp ((lam * U) * D ij ω / Q))
  let K := h ^ 2 / (2 * (B + 2) * r)
  let KJ := Real.exp (2 * lam * K) * Real.exp (-c * |(j : ℝ)|)
  change _ ≤ ENNReal.ofReal KJ * ∑ ij : G, E ij ω
  have hKJ : 0 ≤ KJ := by dsimp [KJ]; positivity
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  obtain ⟨x, hx, y, hy, he⟩ := pressure_cellMin_attained X L A r h hh j ω
  obtain ⟨i₀, hi₀⟩ := pressure_grid_cover hq hW hx (t := 0) hqW
  obtain ⟨i₁, hi₁⟩ := pressure_grid_cover hq hW hy (t := s) hqW
  let ij : G := (i₀, i₁)
  have h0 : pt 0 (x * W) ∈ I i₀ := by simpa only [Int.cast_zero, mul_zero, zero_add] using hi₀
  have hdev := abs_passTime_sub_dist_le_cellDev X hm hρ (pressure_vseg_bounded ..)
    (pressure_vseg_bounded ..) ω h0 hi₁
  have hlo := (neg_le_abs _).trans hdev
  have hk := pressure_chord_excess hL hA hr hh hB hx hy hWs (by simpa only [mul_assoc] using hj)
  have hmin : K * (|(j : ℝ)| - 2) - D ij ω / A ≤ cellMinPrelim X L A r h j ω := by
    rw [he, prelimReal, zero_mul, sub_zero, le_div_iff₀ hA]
    have hk' := (le_div_iff₀ hA).mp hk
    have hD : D ij ω / A * A = D ij ω := div_mul_cancel₀ _ hA.ne'
    rw [sub_mul, hD]
    change -(X.passTime ω (pt 0 (x * W)) (pt s (y * W)) -
      dist (pt 0 (x * W)) (pt s (y * W))) ≤ D ij ω at hlo
    linarith only [hk', hlo]
  have hdu : D ij ω / A ≤ U * D ij ω / Q := by
    have hDn : 0 ≤ D ij ω := cellDev_nonneg _ _ _ _
    apply (div_le_div_iff₀ hA hQ).mpr
    have := mul_le_mul_of_nonneg_left hQU hDn
    linarith only [this, show U * D ij ω * A = D ij ω * (U * A) by ring]
  have hpen := mul_le_mul_of_nonneg_right (show c ≤ lam * K from hc)
    (abs_nonneg (j : ℝ))
  have hneg := mul_le_mul_of_nonpos_left hmin (neg_nonpos.mpr hlam.le)
  have hErr := mul_le_mul_of_nonneg_left hdu hlam.le
  have hexp : -lam * cellMinPrelim X L A r h j ω ≤
      2 * lam * K + -c * |(j : ℝ)| + (lam * U) * D ij ω / Q := by
    linarith only [hneg, hpen, hErr, show lam * (U * D ij ω / Q) =
      (lam * U) * D ij ω / Q by ring, show -lam * (K * (|(j : ℝ)| - 2) - D ij ω / A) =
      -(lam * K) * |(j : ℝ)| + 2 * lam * K + lam * (D ij ω / A) by ring]
  calc
    _ ≤ ENNReal.ofReal KJ * E ij ω := by
      rw [cellMinTrunc, ite_eq_left hj]
      dsimp only [E]
      rw [← ENNReal.ofReal_mul hKJ]
      dsimp only [KJ]
      rw [← Real.exp_add, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)
    _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun ij => E ij ω)
      (fun _ _ => zero_le) (Finset.mem_univ ij)) _

/-- Uniform exponential decay in the jump index for the prelimit pressure moments. -/
theorem lintegral_exp_cellMinTrunc_le_of_trialScale (m M : ℝ) : ∀ B₀ c₀ r h lam : ℝ, 0 < B₀ →
    0 < c₀ → 0 < r → 0 < h → 0 < lam → ∃ C c ε₀ L₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L A : ℝ), L₀ ≤ L → TrialScale X L A → A ≤ ε₀ * L →
    ∀ j : ℤ, ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B₀ c₀ j ω)) ∂X.P ≤
      ENNReal.ofReal (C * Real.exp (-c * |(j : ℝ)|)) := by
  classical
  intro B c₀ r h lam hB hc₀ hr hh hlam
  let q := min r 1
  let U := max 1 r
  let R := h / 2 + 2 * q
  let K := h ^ 2 / (2 * (B + 2) * r)
  let c := min (lam * K) (lam * c₀ * h)
  let d := min 1 (r / max h (2 * R))
  have hq : 0 < q := lt_min hr one_pos
  have hU : 1 ≤ U := le_max_left _ _
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : 0 < d := lt_min one_pos (div_pos hr (lt_max_of_lt_left hh))
  have hd₁ : d ≤ 1 := min_le_left _ _
  obtain ⟨C₀, ε, L₀, hε, hcell⟩ := lintegral_exp_cellDev_of_trialScale_ratio.{u} m M
    (B + 1) (lam * U) r r (by positivity) (mul_pos hlam (zero_lt_one.trans_le hU)) hr le_rfl
  let G := pressureGrid h q × pressureGrid h q
  let C := max 1 ((Fintype.card G : ℝ) * (max C₀ 0 * Real.exp (2 * lam * K)))
  refine ⟨C, c, min ε (d ^ 2), L₀, lt_min (by positivity) (by positivity),
    lt_min hε (sq_pos_of_pos hd), ?_⟩
  intro X hnorm hm hρ L A hL₀ htrial hAL j
  have hL : 0 < L := zero_lt_one.trans_le htrial.1
  have hA : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le htrial.2.1
  let W := arrW L A
  let s := r * L
  let Q := trialQ L A s
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hs : 0 < s := mul_pos hr hL
  have hWL : W ≤ d * L := pressure_width_le hL hd.le
    (hAL.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le))
  have hWsmall : max h (2 * R) * W ≤ s := by
    have hpos : 0 < max h (2 * R) := lt_max_of_lt_left hh
    have hdl : d * max h (2 * R) ≤ r :=
      (le_div_iff₀ hpos).mp (min_le_right _ _)
    calc
      _ ≤ max h (2 * R) * (d * L) := mul_le_mul_of_nonneg_left hWL hpos.le
      _ = (d * max h (2 * R)) * L := by ring
      _ ≤ s := mul_le_mul_of_nonneg_right hdl hL.le
  have hWs : h * W ≤ s := (mul_le_mul_of_nonneg_right (le_max_left _ _) hW).trans hWsmall
  have hWR : 2 * R * W ≤ s := (mul_le_mul_of_nonneg_right (le_max_right _ _) hW).trans hWsmall
  by_cases hj : |(j : ℝ)| * h * W ≤ B * r * L
  · have hqW : q * W ≤ trialW L A s := by
      have hqr : q ≤ r := min_le_left _ _
      have hpow : q ≤ r ^ rhoExp := by
        calc
          q ≤ q ^ rhoExp := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge hq (min_le_right _ _)
                (show rhoExp ≤ 1 by norm_num [rhoExp])
          _ ≤ r ^ rhoExp := Real.rpow_le_rpow hq.le hqr (by norm_num [rhoExp])
      have hQ' : q * A ≤ Q := by
        simpa only [Q, trialQ, s, mul_div_cancel_right₀ _ hL.ne'] using
          mul_le_mul_of_nonneg_right hpow hA.le
      unfold trialW
      change q * Real.sqrt (L * A) ≤ Real.sqrt (s * Q)
      rw [← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg q)]
      apply Real.sqrt_le_sqrt
      calc
        q ^ 2 * (L * A) = (q * L) * (q * A) := by ring
        _ ≤ s * Q := mul_le_mul (mul_le_mul_of_nonneg_right hqr hL.le) hQ'
          (mul_nonneg hq.le hA.le) hs.le
    have hQ : 0 < Q := mul_pos (Real.rpow_pos_of_pos (div_pos hs hL) _) hA
    have hQU : Q ≤ U * A := ratio_trialQ_le_mul hL hA.le hs.le hU
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
    let w := trialW L A s
    let I (i : pressureGrid h q) := vseg 0 (((i.val : ℝ) * q) * W) w
    let J (i : pressureGrid h q) := vseg s ((h * j + (i.val : ℝ) * q) * W) w
    let D (ij : G) := cellDev X (I ij.1) (J ij.2)
    let E (ij : G) (ω : X.Ω) := ENNReal.ofReal (Real.exp ((lam * U) * D ij ω / Q))
    have hE (ij : G) : AEMeasurable (E ij) X.P :=
      ((((aemeasurable_cellDev X hm hρ _ _).const_mul _).div_const _).exp).ennreal_ofReal
    have hmoment (ij : G) : (∫⁻ ω, E ij ω ∂X.P) ≤ ENNReal.ofReal (max C₀ 0) := by
      have H := hcell X hnorm hm hρ L A hL₀ htrial
        (hAL.trans (mul_le_mul_of_nonneg_right (min_le_left ε (d ^ 2)) hL.le))
        s le_rfl le_rfl 0 (((ij.1.val : ℝ) * q) * W) ((h * j + (ij.2.val : ℝ) * q) * W)
        w w le_rfl le_rfl (pressure_grid_center_slope hh hq hW hj hWR ij.1 ij.2)
      simpa only [E, D, I, J, zero_add] using
        H.trans (ENNReal.ofReal_le_ofReal (le_max_left C₀ (0 : ℝ)))
    let KJ := Real.exp (2 * lam * K) * Real.exp (-c * |(j : ℝ)|)
    have hKJ : 0 ≤ KJ := by dsimp [KJ]; positivity
    have hpt (ω : X.Ω) :
        ENNReal.ofReal (Real.exp (-lam * cellMinTrunc X L A r h B c₀ j ω)) ≤
          ENNReal.ofReal KJ * ∑ ij : G, E ij ω := by
      exact pressure_grid_point X hm hρ hL hA hr hh hB hlam hq hQ hQU hqW hWs hj
        (min_le_left (lam * K) (lam * c₀ * h)) ω
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal KJ * ∑ ij : G, E ij ω ∂X.P := lintegral_mono hpt
      _ = ENNReal.ofReal KJ * ∑ ij : G, ∫⁻ ω, E ij ω ∂X.P := by
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun ij _ => hE ij),
          lintegral_finsetSum' _ fun ij _ => hE ij]
      _ ≤ ENNReal.ofReal KJ * ∑ _ij : G, ENNReal.ofReal (max C₀ 0) :=
        mul_le_mul_right (Finset.sum_le_sum fun ij _ => hmoment ij) _
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hKJ]
        apply ENNReal.ofReal_le_ofReal
        rw [show KJ * ((Fintype.card G : ℝ) * max C₀ 0) =
          ((Fintype.card G : ℝ) * (max C₀ 0 * Real.exp (2 * lam * K))) *
          Real.exp (-c * |(j : ℝ)|) by dsimp [KJ]; ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hAL' : A ≤ L := hAL.trans (by
      have hd₂ := pow_le_pow_left₀ hd.le hd₁ 2
      exact (mul_le_mul_of_nonneg_right ((min_le_right ε _).trans hd₂) hL.le).trans_eq (by ring))
    have hWA : A ≤ W := by
      apply (Real.le_sqrt hA.le (mul_nonneg hL.le hA.le)).mpr
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hAL' hA.le
    have hmul := mul_le_mul_of_nonneg_left hWA
      (show 0 ≤ c₀ * |(j : ℝ)| * h by positivity)
    have hpen := mul_le_mul_of_nonneg_right (min_le_right (lam * K) (lam * c₀ * h))
      (abs_nonneg (j : ℝ))
    have hlow : c₀ * |(j : ℝ)| * h ≤ c₀ * |(j : ℝ)| * h * W / A :=
      (le_div_iff₀ hA).mpr hmul
    have hj' : ¬ |(j : ℝ)| * h * arrW L A ≤ B * r * L := hj
    simp only [cellMinTrunc, ite_eq_right hj', lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    have hn := mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hlam.le)
    calc
      _ ≤ Real.exp (-c * |(j : ℝ)|) := Real.exp_le_exp.mpr (by nlinarith only [hn, hpen])
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)

end FPPFluctuations.Arr
