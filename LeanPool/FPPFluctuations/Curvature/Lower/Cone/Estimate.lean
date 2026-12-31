/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.Lattice.Dual
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform support-gap and Taylor estimates for the switch geometry. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

private theorem cone_norm_normalized_sub_le {x e : Pt 1} (hx : x ≠ 0) (he : ‖e‖ = 1) :
    ‖‖x‖⁻¹ • x - e‖ ≤ 2 * ‖x - e‖ := by
  have hn := norm_pos_iff.mpr hx
  have hrad : ‖‖x‖⁻¹ • x - x‖ = |‖x‖ - 1| := by
    have hr : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
    rw [hr]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |‖x‖⁻¹ - 1| * ‖x‖ = |(‖x‖⁻¹ - 1) * ‖x‖| := by rw [abs_mul, abs_of_pos hn]
      _ = |‖x‖ - 1| := by rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul, abs_sub_comm]
  calc
    ‖‖x‖⁻¹ • x - e‖ ≤ ‖‖x‖⁻¹ • x - x‖ + ‖x - e‖ := by
      conv_lhs => rw [← sub_add_sub_cancel (‖x‖⁻¹ • x) x e]
      exact norm_add_le _ _
    _ ≤ 2 * ‖x - e‖ := by
      rw [hrad, ← he]
      linarith only [abs_norm_sub_norm_le x e]

private theorem cone_ne_zero_of_mem_unit_closedBall {e x : Pt 1} (he : ‖e‖ = 1) {s : ℝ}
    (hs : s ≤ 1 / 2) (hx : x ∈ Metric.closedBall e s) : x ≠ 0 := by
  intro h
  have hdist := mem_closedBall_iff_norm.mp hx
  rw [h, zero_sub, norm_neg, he] at hdist
  linarith only [hdist, hs]

private theorem cone_norm_fderiv_sub_le_on_closedBall (μ : PtNorm 1) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hH : ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ K * ‖x - y‖ ^ α)
    {e : Pt 1} (he : ‖e‖ = 1) {s : ℝ} (hs : s ≤ 1 / 2)
    {x : Pt 1} (hx : x ∈ Metric.closedBall e s) :
    ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) e‖ ≤ K * (2 * s) ^ α := by
  have hdist : ‖x - e‖ ≤ s := mem_closedBall_iff_norm.mp hx
  have hx₀ := cone_ne_zero_of_mem_unit_closedBall he hs hx
  rw [← fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hx₀))]
  exact (hH _ e (norm_smul_inv_norm (𝕜 := ℝ) hx₀) he).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((cone_norm_normalized_sub_le hx₀ he).trans (by linarith))
        hα)
      hK)

-- Bound the error after subtracting the first-order term throughout a small ball.
private theorem cone_norm_taylor_sub_le (μ : PtNorm 1) {α K : ℝ} (hα : 0 ≤ α)
    (hK : 0 ≤ K)
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    (hH : ∀ x y : Pt 1, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖fderiv ℝ (fun z => μ.val z) x - fderiv ℝ (fun z => μ.val z) y‖ ≤ K * ‖x - y‖ ^ α)
    {e : Pt 1} (he : ‖e‖ = 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 2)
    {z : Pt 1} (hz : z ∈ Metric.closedBall e s) :
    ‖μ.val z - μ.val e - fderiv ℝ (fun y => μ.val y) e (z - e)‖ ≤ K * (2 * s) ^ α * ‖z - e‖ := by
  let D := fderiv ℝ (fun y => μ.val y) e
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => μ.val x - D x) (f' := fun x => fderiv ℝ (fun y => μ.val y) x - D)
    (s := Metric.closedBall e s)
    (fun x hx =>
      ((hd x (cone_ne_zero_of_mem_unit_closedBall he hs hx)).hasFDerivAt.sub
        D.hasFDerivAt).hasFDerivWithinAt)
    (fun _ hx => cone_norm_fderiv_sub_le_on_closedBall μ hα hK hH he hs hx)
    (convex_closedBall e s) (Metric.mem_closedBall_self hs₀) hz
  rw [map_sub]
  rw [show μ.val z - μ.val e - (D z - D e) = (μ.val z - D z) - (μ.val e - D e) by ring]
  exact h

/-- A small gap at a displacement of length at least `S/4` controls its derivative. -/
theorem cone_exists_deriv_close (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : ℝ} {v w : Pt 1}, 0 < S → S / 4 ≤ ‖v‖ → w ≠ 0 →
      μ.val v - fderiv ℝ (fun x => μ.val x) w v ≤ δ * S →
      ‖fderiv ℝ (fun x => μ.val x) v - fderiv ℝ (fun x => μ.val x) w‖ ≤ ε := by
  obtain ⟨C, hC, hdual⟩ := exists_norm_fderiv_sub_le_rpow μ (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num) hC1
  let δ := (ε / C) ^ (5 : ℕ) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro S v w hS hv hw hgap
  have hvp : 0 < ‖v‖ := (by positivity : 0 < S / 4).trans_le hv
  have hv₀ := norm_pos_iff.mp hvp
  let D := fderiv ℝ (fun x => μ.val x) w
  have h := hdual (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)
    (norm_smul_inv_norm (𝕜 := ℝ) hv₀) (norm_smul_inv_norm (𝕜 := ℝ) hw)
  rw [fderiv_smul_eq μ (inv_pos.mpr hvp), fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hw))] at h
  have hscale : μ.val (‖v‖⁻¹ • v) - D (‖v‖⁻¹ • v) = (μ.val v - D v) / ‖v‖ := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
      map_smul, smul_eq_mul, ← mul_sub, div_eq_inv_mul]
  change _ ≤ C * (μ.val (‖v‖⁻¹ • v) - D (‖v‖⁻¹ • v)) ^ _ at h
  rw [hscale, show (1 / 4 : ℝ) / (1 + 1 / 4) = 1 / 5 by norm_num] at h
  have hr : (μ.val v - D v) / ‖v‖ ≤ (ε / C) ^ (5 : ℕ) := by
    apply (div_le_iff₀ hvp).mpr
    exact hgap.trans (by
      have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (ε / C) ^ (5 : ℕ))
      dsimp [δ]
      linarith only [hh])
  have hg : 0 ≤ (μ.val v - D v) / ‖v‖ :=
    div_nonneg (sub_nonneg.mpr (fderiv_apply_le_norm μ hw (hC1.1 _ hw) v)) hvp.le
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg hr (by norm_num))
    hC.le).trans_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ ε / C)]
  norm_num
  field_simp

/-- A triangle defect transfers to the support of a summand of macroscopic length. -/
theorem cone_exists_gap_of_triangle (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : ℝ} {u v : Pt 1}, 0 < S → ‖u‖ ≤ B * S →
      S / 4 ≤ ‖v‖ → μ.val u + μ.val v - μ.val (u + v) ≤ δ * S →
      μ.val u - fderiv ℝ (fun x => μ.val x) v u ≤ ε * S := by
  obtain ⟨lo, _, hlo, _, hμ⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  obtain ⟨d, hd, hclose⟩ := cone_exists_deriv_close μ hC1 (show 0 < ε / (2 * B) by positivity)
  let δ := min (lo / 8) (min d (ε / 2))
  refine ⟨δ, lt_min (by positivity) (lt_min hd (by positivity)), ?_⟩
  intro S u v hS hu hv htri
  have hδd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hvpos := mul_le_mul_of_nonneg_left hv hlo.le
  have huv : u + v ≠ 0 := by
    intro hz
    rw [hz, map_zero, sub_zero] at htri
    have hh := mul_le_mul_of_nonneg_right (min_le_left (lo / 8) (min d (ε / 2))) hS.le
    linarith only [htri, hh, hvpos, (hμ v).1, apply_nonneg μ.val u, mul_pos hlo hS]
  let F := fderiv ℝ (fun x => μ.val x) (u + v)
  let D := fderiv ℝ (fun x => μ.val x) v
  have hF := fderiv_apply_le_norm μ huv (hC1.1 _ huv)
  have he := fderiv_apply_self μ huv (hC1.1 _ huv)
  change F (u + v) = _ at he
  rw [map_add] at he
  have hvg : μ.val v - F v ≤ d * S := by
    linarith only [he, htri, hF u, mul_le_mul_of_nonneg_right hδd hS.le]
  have hc : ‖D - F‖ ≤ ε / (2 * B) := hclose hS hv huv hvg
  have hb : (F - D) u ≤ (ε / (2 * B)) * (B * S) := by
    have hn : ‖F - D‖ ≤ ε / (2 * B) := (norm_sub_rev _ _).trans_le hc
    exact (le_abs_self _).trans (((F - D).le_opNorm u).trans
      (mul_le_mul hn hu (norm_nonneg _) (by positivity)))
  rw [sub_apply] at hb
  have hh : (ε / (2 * B)) * (B * S) = ε / 2 * S := by field_simp
  rw [hh] at hb
  change μ.val u - D u ≤ _
  linarith only [hb, he, htri, hF v, mul_le_mul_of_nonneg_right hδε hS.le]

/-- The Hölder estimate on the circle yields a Taylor bound at the scale of the base point. -/
theorem cone_exists_taylor_bound (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v h : Pt 1}, v ≠ 0 →
      μ.val (v + h) - μ.val v - fderiv ℝ (fun x => μ.val x) v h ≤
        C * (2 * ‖h‖ / ‖v‖) ^ (1 / 4 : ℝ) * ‖h‖ := by
  obtain ⟨_, L, _, hL, hμ⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  obtain ⟨hd, K, hH⟩ := hC1
  let C := max K (2 * L)
  have hC : 0 < C := (by positivity : 0 < 2 * L).trans_le (le_max_right _ _)
  have hH' (x y : Pt 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :=
    (hH x y hx hy).trans (mul_le_mul_of_nonneg_right (le_max_left K (2 * L))
      (Real.rpow_nonneg (norm_nonneg (x - y)) (1 / 4)))
  refine ⟨C, hC, fun {v h} hv => ?_⟩
  have hvp := norm_pos_iff.mpr hv
  let e := ‖v‖⁻¹ • v
  let w := ‖v‖⁻¹ • (v + h)
  let s := ‖h‖ / ‖v‖
  let D := fderiv ℝ (fun x => μ.val x) v
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hwe : w - e = ‖v‖⁻¹ • h := by rw [← smul_sub, add_sub_cancel_left]
  have hs : ‖w - e‖ = s := by
    rw [hwe, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
    exact (div_eq_inv_mul _ _).symm
  have hratio : 2 * ‖h‖ / ‖v‖ = 2 * s := by dsimp [s]; ring
  rw [hratio]
  change μ.val (v + h) - μ.val v - D h ≤ _
  by_cases hsmall : s ≤ 1 / 2
  · have hb := (le_abs_self _).trans (cone_norm_taylor_sub_le μ
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hC.le hd hH' he
      (div_nonneg (norm_nonneg _) hvp.le) hsmall (mem_closedBall_iff_norm.mpr hs.le))
    rw [hs, hwe, show fderiv ℝ (fun x => μ.val x) e = D from fderiv_smul_eq μ (inv_pos.mpr hvp),
      D.map_smul, smul_eq_mul] at hb
    have hμscale (u : Pt 1) : μ.val (‖v‖⁻¹ • u) = ‖v‖⁻¹ * μ.val u := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
    change μ.val (‖v‖⁻¹ • (v + h)) - μ.val (‖v‖⁻¹ • v) - ‖v‖⁻¹ * D h ≤ _ at hb
    rw [hμscale, hμscale] at hb
    have hs' : ‖v‖ * s = ‖h‖ := by dsimp only [s]; field_simp
    have hh := mul_le_mul_of_nonneg_left hb hvp.le
    rw [show ‖v‖ * (‖v‖⁻¹ * μ.val (v + h) - ‖v‖⁻¹ * μ.val v - ‖v‖⁻¹ * D h) =
      μ.val (v + h) - μ.val v - D h by field_simp] at hh
    calc
      _ ≤ ‖v‖ * (C * (2 * s) ^ (1 / 4 : ℝ) * s) := hh
      _ = _ := by rw [← hs']; ring
  · have hs' : 1 ≤ (2 * s) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith only [le_of_not_ge hsmall]) (by norm_num)
    have hD := fderiv_apply_le_norm μ hv (hd _ hv) (-h)
    rw [map_neg, map_neg_eq_map] at hD
    have hb : μ.val (v + h) - μ.val v - D h ≤ 2 * L * ‖h‖ := by
      linarith only [map_add_le_add μ.val v h, (hμ h).2, hD]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right K (2 * L)).trans (le_mul_of_one_le_right hC.le hs')) (norm_nonneg _))

end FPPCurvature
