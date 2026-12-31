/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ApGeom.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleBound
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.ApGeom.Bounds
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice

/-! Quadratic support loss and the angular comparison for a broken chord. -/

public section

open scoped RealInnerProductSpace

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP InnerProductGeometry

theorem dirs_pt2_coords (w : Pt 1) : pt2 w.fst (w.snd 0) = w := by
  apply pt_ext
  · rfl
  · ext i
    fin_cases i
    rfl

theorem dirs_point_sub_pt2 (u w : Vertex 1) :
    point w - point u = pt2 ((w.1 : ℝ) - u.1) ((w.2 0 : ℝ) - u.2 0) :=
  (dirs_pt2_coords _).symm

theorem dirs_norm_sub_ray_le (w e : Pt 1) (he : e ≠ 0) :
    ‖w - (‖w‖ / ‖e‖) • e‖ ≤ ‖w‖ * angle w e := by
  by_cases hw : w = 0
  · simp [hw]
  have hw₀ := norm_pos_iff.mpr hw
  have he₀ := norm_pos_iff.mpr he
  let k := ‖w‖ / ‖e‖
  let q := angle w e
  have hk : 0 < k := div_pos hw₀ he₀
  have hnorm : ‖k • e‖ = ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact div_mul_cancel₀ _ he₀.ne'
  have hq : 0 ≤ q := angle_nonneg _ _
  have hi := cos_angle_mul_norm_mul_norm w (k • e)
  rw [angle_smul_right_of_pos _ _ hk, hnorm] at hi
  have hsq := norm_sub_sq_real w (k • e)
  rw [hnorm, ← hi] at hsq
  change _ = _ - 2 * (Real.cos q * _) + _ at hsq
  have hcos := Real.cos_two_mul (q / 2)
  rw [show 2 * (q / 2) = q by ring] at hcos
  have htrig := Real.sin_sq_add_cos_sq (q / 2)
  have heq : ‖w - k • e‖ ^ 2 = (2 * ‖w‖ * Real.sin (q / 2)) ^ 2 := by
    calc
      _ = 2 * ‖w‖ ^ 2 * (1 - Real.cos q) := by linarith only [hsq]
      _ = 2 * ‖w‖ ^ 2 * (2 * Real.sin (q / 2) ^ 2) := by
        congr 1
        linarith only [htrig, hcos]
      _ = _ := by ring
  have hsin : 0 ≤ Real.sin (q / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [angle_le_pi w e, Real.pi_pos])
  change ‖w - k • e‖ ≤ ‖w‖ * q
  rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp heq]
  have h := Real.sin_le (show 0 ≤ q / 2 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ ‖w‖ by positivity)]

theorem dirs_fst_pos_of_angle_le {t : ℝ} (ht : |t| ≤ 1) {w : Pt 1} (hw : w ≠ 0)
    (hangle : angle w (pt2 1 t) ≤ 1 / 4) : 0 < w.fst := by
  have he : pt2 1 t ≠ 0 := by
    intro he
    have := congrArg (fun w : Pt 1 => w.fst) he
    change (1 : ℝ) = 0 at this
    norm_num at this
  have he₀ := norm_pos_iff.mpr he
  have he₁ : ‖pt2 1 t‖ ≤ 2 := by
    rw [apGeom_pt2_norm, Real.sqrt_le_left (by norm_num)]
    nlinarith only [(abs_le.mp ht).1, (abs_le.mp ht).2,
      mul_nonneg (show 0 ≤ 1 - t by linarith [(abs_le.mp ht).2])
        (show 0 ≤ 1 + t by linarith [(abs_le.mp ht).1])]
  have hproj := stripCompare_abs_fst_le_norm (w - (‖w‖ / ‖pt2 1 t‖) • pt2 1 t)
  change |w.fst - ‖w‖ / ‖pt2 1 t‖ * 1| ≤ _ at hproj
  rw [mul_one] at hproj
  have h := abs_le.mp (hproj.trans (dirs_norm_sub_ray_le w _ he))
  have hl : ‖w‖ / 2 ≤ ‖w‖ / ‖pt2 1 t‖ := div_le_div_of_nonneg_left (norm_nonneg _) he₀ he₁
  have hu := mul_le_mul_of_nonneg_left hangle (norm_nonneg w)
  linarith only [h.1, hl, hu, norm_pos_iff.mpr hw]

private theorem dirs_support_all (μ : PtNorm 1) {s q : ℝ}
    (hq : ∀ t : ℝ, slopeCost μ s + q * (t - s) ≤ slopeCost μ t) (w : Pt 1) :
    (slopeCost μ s - q * s) * w.fst + q * w.snd 0 ≤ μ.val w := by
  have hchart (u : Pt 1) (hu : 0 < u.fst) :
      (slopeCost μ s - q * s) * u.fst + q * u.snd 0 ≤ μ.val u := by
    have h := mul_le_mul_of_nonneg_left (hq (u.snd 0 / u.fst)) hu.le
    have heq : u.fst • pt2 1 (u.snd 0 / u.fst) = u := by
      rw [apGeom_pt2_smul, mul_one, mul_comm u.fst, div_mul_cancel₀ _ hu.ne', dirs_pt2_coords]
    conv_rhs => rw [← heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hu]
    change _ ≤ u.fst * slopeCost μ (u.snd 0 / u.fst)
    have hmul := div_mul_cancel₀ (u.snd 0) hu.ne'
    change _ ≤ u.fst * slopeCost μ (u.snd 0 / u.fst) at h
    linarith only [show (slopeCost μ s - q * s) * u.fst + q * u.snd 0 =
      u.fst * (slopeCost μ s + q * (u.snd 0 / u.fst - s)) by linear_combination -q * hmul, h]
  let M := 1 + |w.fst|
  have hM : 0 < M := by positivity
  have hu : 0 < (w + M • pt2 1 s).fst := by
    change 0 < w.fst + M * 1
    dsimp [M]
    linarith only [neg_le_abs w.fst]
  have h := hchart _ hu
  have hh := map_add_le_add μ.val w (M • pt2 1 s)
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hM] at hh
  change μ.val (w + M • pt2 1 s) ≤ μ.val w + M * slopeCost μ s at hh
  change (slopeCost μ s - q * s) * (w.fst + M * 1) + q * (w.snd 0 + M * s) ≤ _ at h
  linarith only [h, hh]

/-- At sufficiently small later angle, the triangle deficit and the Hölder slope estimate
control the squared earlier angle. -/
theorem dirs_exists_angle_triangle_bound (μ : PtNorm 1) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧
      ∀ u w : Pt 1, u ≠ 0 → w ≠ 0 → angle w (pt2 1 t₀) ≤ ε →
        |w.snd 0| ≤ 2 * |w.fst| ∧
        ∀ E : ℝ, 0 ≤ E → μ.val u + μ.val (w - u) - μ.val w ≤ E →
          angle u (pt2 1 t₀) ≤
            B * ((angle w (pt2 1 t₀)) ^ δ + Real.sqrt (E / ‖u‖)) := by
  obtain ⟨c, hc, hangle⟩ := exists_mul_angle_sq_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨D, ρ, hD, hρ, hslope⟩ :=
    exists_abs_subgradient_sub_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨C, hC, hchart⟩ := abs_div_sub_le_mul_angle t₀ ht₀
  let ε := min (1 / 4) (min (Real.pi / 8) (min ρ 1 / C))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (lt_min hρ one_pos) hC))
  let J := 3 * D * C ^ δ
  have hJ : 0 < J := by positivity
  let B := max (2 * J / c) (2 / Real.sqrt c)
  have hB : 0 < B := (by positivity : 0 < 2 * J / c).trans_le (le_max_left _ _)
  refine ⟨B, ε, hB, hε, ?_⟩
  intro u w hu hw hθ
  let θ := angle w (pt2 1 t₀)
  let t := w.snd 0 / w.fst
  have ht := dirs_fst_pos_of_angle_le ht₀ hw (hθ.trans (min_le_left (1 / 4 : ℝ) _))
  have ht' : |t - t₀| ≤ C * θ := by
    simpa only [dirs_pt2_coords] using hchart w.fst (w.snd 0) ht
      (by rw [dirs_pt2_coords]; exact hθ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : |t - t₀| ≤ min ρ 1 := ht'.trans
    ((mul_le_mul_of_nonneg_left
      (hθ.trans ((min_le_right _ _).trans (min_le_right _ _))) hC.le).trans_eq
        (mul_div_cancel₀ _ hC.ne'))
  have htw : |t| ≤ 2 := by
    have hh := (abs_sub_abs_le_abs_sub t t₀).trans (hsmall.trans (min_le_right _ _))
    linarith only [hh, ht₀]
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right htw ht.le
    dsimp [t] at h
    rwa [abs_div, abs_of_pos ht, div_mul_cancel₀ _ ht.ne', ← abs_of_pos ht] at h
  intro E hE htriangle
  obtain ⟨q, hq⟩ := reg_exists_supporting_slope μ t
  have hq₀ : |q - b₀| ≤ D * |t - t₀| ^ δ := by
    have h := hslope (t - t₀) (hsmall.trans (min_le_left _ _)) q
    rw [show t₀ + (t - t₀) = t by ring] at h
    exact h hq
  have htμ : μ.val w = (slopeCost μ t - q * t) * w.fst + q * w.snd 0 := by
    have hmul : t * w.fst = w.snd 0 := div_mul_cancel₀ _ ht.ne'
    have heq : w.fst • pt2 1 t = w := by
      rw [apGeom_pt2_smul, mul_one, mul_comm w.fst, hmul, dirs_pt2_coords]
    conv_lhs => rw [← heq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
    change w.fst * slopeCost μ t = _
    rw [← hmul]
    ring
  have huμ := dirs_support_all μ hq (w - u)
  change (slopeCost μ t - q * t) * (w.fst - u.fst) + q * (w.snd 0 - u.snd 0) ≤ _ at huμ
  have huδ : μ.val u - ((slopeCost μ t - q * t) * u.fst + q * u.snd 0) ≤ E := by
    rw [htμ] at htriangle
    linarith only [htriangle, huμ]
  have huangle := hangle u.fst (u.snd 0)
  rw [dirs_pt2_coords] at huangle
  have hqbound : slopeCost μ t - q * t + q * t₀ ≤ slopeCost μ t₀ := by
    linarith only [hq t₀]
  -- Apply the support difference to the residual after projecting onto the ray.
  let e := pt2 1 t₀
  let k := ‖u‖ / ‖e‖
  let z := u - k • e
  have he : e ≠ 0 := by
    intro he
    have := congrArg (fun w : Pt 1 => w.fst) he
    change (1 : ℝ) = 0 at this
    norm_num at this
  have hproj := dirs_norm_sub_ray_le u e he
  change ‖z‖ ≤ ‖u‖ * angle u e at hproj
  have hb₀ : slopeCost μ t₀ + b₀ * (t - t₀) ≤ slopeCost μ t := by
    have hh := hangle 1 t
    have hn : 0 ≤ c * ‖pt2 1 t‖ * angle (pt2 1 t) (pt2 1 t₀) ^ 2 := by positivity
    change _ ≤ slopeCost μ t - ((slopeCost μ t₀ - b₀ * t₀) * 1 + b₀ * t) at hh
    linarith only [hh, hn]
  let Z := slopeCost μ t - q * t - (slopeCost μ t₀ - b₀ * t₀)
  have hc₁ : |slopeCost μ t - q * t + q * t₀ - slopeCost μ t₀| ≤ |q - b₀| := by
    have h := abs_mul (q - b₀) (t - t₀)
    have hh := mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) (abs_nonneg (q - b₀))
    rw [mul_one, ← h] at hh
    have h' := (le_abs_self ((q - b₀) * (t - t₀))).trans hh
    exact abs_le.mpr ⟨by linarith only [hb₀, h'], by linarith only [hqbound, abs_nonneg (q - b₀)]⟩
  have hc₂ : |Z| ≤ 2 * |q - b₀| := calc
    _ ≤ |slopeCost μ t - q * t + q * t₀ - slopeCost μ t₀| + |(q - b₀) * t₀| := by
      rw [show Z = (slopeCost μ t - q * t + q * t₀ - slopeCost μ t₀) - (q - b₀) * t₀ by
        dsimp [Z]; ring]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left ht₀ (abs_nonneg (q - b₀))
      linarith only [hc₁, h]
  have hzc : Z * u.fst + (q - b₀) * u.snd 0 ≤ Z * z.fst + (q - b₀) * z.snd 0 := by
    have hk : 0 ≤ k := by positivity
    have h := mul_nonneg hk (show 0 ≤ -(Z + (q - b₀) * t₀) by
      dsimp [Z]
      linarith only [hqbound])
    change _ ≤ Z * (u.fst - k * 1) + (q - b₀) * (u.snd 0 - k * t₀)
    linarith only [h]
  have hza := stripCompare_abs_fst_le_norm z
  have hzb := stripCompare_abs_snd_le_norm z
  have hzcb : Z * z.fst + (q - b₀) * z.snd 0 ≤ (3 * |q - b₀|) * ‖z‖ := calc
    _ ≤ |Z| * |z.fst| + |q - b₀| * |z.snd 0| := by
      rw [← abs_mul, ← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ _ := by
      have h₁ := mul_le_mul hc₂ hza (abs_nonneg _) (by positivity : 0 ≤ 2 * |q - b₀|)
      have h₂ := mul_le_mul_of_nonneg_left hzb (abs_nonneg (q - b₀))
      linarith only [h₁, h₂]
  let ψ := angle u e
  have hψ : 0 ≤ ψ := angle_nonneg _ _
  have hθ₀ : 0 ≤ θ := angle_nonneg _ _
  have hqJ : 3 * |q - b₀| ≤ J * θ ^ δ := by
    have hp := Real.rpow_le_rpow (abs_nonneg _) ht' (by linarith : 0 ≤ δ)
    rw [Real.mul_rpow hC.le hθ₀] at hp
    dsimp [J]
    nlinarith only [hq₀, mul_le_mul_of_nonneg_left hp hD.le]
  have hterm : Z * u.fst + (q - b₀) * u.snd 0 ≤ (J * θ ^ δ) * (‖u‖ * ψ) :=
    (hzc.trans hzcb).trans (mul_le_mul hqJ hproj (norm_nonneg _) (by positivity))
  have hsq : c * ψ ^ 2 ≤ J * θ ^ δ * ψ + E / ‖u‖ := by
    have hu₀ := norm_pos_iff.mpr hu
    have h := div_mul_cancel₀ E hu₀.ne'
    apply le_of_mul_le_mul_right _ hu₀
    change c * ‖u‖ * ψ ^ 2 ≤ _ at huangle
    dsimp [Z] at hterm
    linear_combination huangle + huδ + hterm - h
  have hx : 0 ≤ θ ^ δ := Real.rpow_nonneg hθ₀ _
  have hy : 0 ≤ E / ‖u‖ := by positivity
  change ψ ≤ B * (θ ^ δ + Real.sqrt (E / ‖u‖))
  by_cases hψsmall : ψ ≤ 2 * J / c * θ ^ δ
  · exact hψsmall.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hx).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hB.le))
  · have hh : 2 * J * θ ^ δ ≤ c * ψ := by
      have h := mul_le_mul_of_nonneg_right (le_of_not_ge hψsmall) hc.le
      rwa [show 2 * J / c * θ ^ δ * c = 2 * J * θ ^ δ by field_simp, mul_comm ψ c] at h
    have hz : (Real.sqrt c * ψ) ^ 2 ≤ (2 * Real.sqrt (E / ‖u‖)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hy]
      nlinarith only [hsq, mul_le_mul_of_nonneg_right hh hψ, hy]
    have hψ' := (sq_le_sq₀ (by positivity) (by positivity)).mp hz
    have hψ'' : ψ ≤ 2 / Real.sqrt c * Real.sqrt (E / ‖u‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc), mul_comm ψ]
      exact hψ'
    exact hψ''.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hB.le))

end FPPLattice
