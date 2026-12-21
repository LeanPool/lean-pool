/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Quadratic angular coercivity from aperture.tex (G). -/

public section

namespace FPPLattice

open Set Filter CurvatureVariance InnerProductGeometry
open scoped Topology

private theorem apGeom_pt2_coords (z : Pt 1) : pt2 z.fst (z.snd 0) = z := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    change z.snd 0 = z.snd j
    rw [Subsingleton.elim j 0]

private theorem apGeom_pt2_add (a b x y : ℝ) :
    pt2 a b + pt2 x y = pt2 (a + x) (b + y) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

private theorem apGeom_norm_pos (μ : PtNorm 1) {z : Pt 1} (hz : z ≠ 0) : 0 < μ.val z :=
  lt_of_le_of_ne (apply_nonneg _ _) (fun h => hz (μ.property _ h.symm))

private theorem apGeom_chart_gap (μ : PtNorm 1) (t b₀ : ℝ) {a b : ℝ} (ha : 0 < a) :
    μ.val (pt2 a b) - ((slopeCost μ t - b₀ * t) * a + b₀ * b) =
      a * (slopeCost μ (t + (b / a - t)) - slopeCost μ t - b₀ * (b / a - t)) := by
  have he : a • pt2 1 (b / a) = pt2 a b := by
    rw [apGeom_pt2_smul, mul_one, mul_comm a, div_mul_cancel₀ _ ha.ne']
  rw [← he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha]
  change a * slopeCost μ (b / a) - _ = _
  rw [add_sub_cancel]
  field_simp [ha.ne']
  ring

private theorem apGeom_norm_chart_le (s : ℝ) : ‖pt2 1 s‖ ≤ 1 + |s| := by
  rw [apGeom_pt2_norm, one_pow]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
  have he : (1 + |s|) ^ 2 = 1 + 2 * |s| + s ^ 2 := by rw [add_sq, sq_abs]; ring
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    (by rw [hsq, he]; linarith only [abs_nonneg s])

private theorem apGeom_gap_pos_off_ray (μ : PtNorm 1) (t b₀ d r : ℝ)
    (hd : 0 < d) (hr : 0 < r)
    (hlower : ∀ v : ℝ, |v| ≤ r →
      d * v ^ 2 ≤ slopeCost μ (t + v) - slopeCost μ t - b₀ * v)
    {a b : ℝ} (hz : pt2 a b ≠ 0) (hoff : a ≤ 0 ∨ r * a ≤ |b - a * t|) :
    0 < μ.val (pt2 a b) - ((slopeCost μ t - b₀ * t) * a + b₀ * b) := by
  by_cases hline : b - a * t = 0
  · have hb : b = a * t := sub_eq_zero.mp hline
    have han : a ≤ 0 := by
      rcases hoff with ha | hh
      · exact ha
      · rw [hline, abs_zero] at hh
        exact nonpos_of_mul_nonpos_right hh hr
    have ha : a < 0 := han.lt_of_ne (by
      intro he
      apply hz
      rw [hb, he, zero_mul]
      rfl)
    have hz' : pt2 a (a * t) ≠ 0 := by simpa only [hb] using hz
    have hpos := apGeom_norm_pos μ hz'
    have hg : 0 ≤ slopeCost μ t := apply_nonneg _ _
    have hmul := mul_nonpos_of_nonneg_of_nonpos hg ha.le
    rw [hb]
    linarith only [hpos, hmul, show (slopeCost μ t - b₀ * t) * a + b₀ * (a * t) =
      slopeCost μ t * a by ring]
  -- Add a positive multiple of the reference ray to enter the local slope chart.
  -- The triangle inequality bounds the translated gap by the original gap.
  · let Δ := b - a * t
    let x := 1 + |a| + |Δ| / r
    have hlast : 0 ≤ |Δ| / r := div_nonneg (abs_nonneg _) hr.le
    have hx : 0 < x := by dsimp [x]; linarith only [abs_nonneg a, hlast]
    have hshift : 0 < x - a := by dsimp [x]; linarith only [le_abs_self a, hlast]
    let y := b + (x - a) * t
    have hv : y / x - t = Δ / x := by
      rw [div_sub' hx.ne']
      congr 1
      dsimp [y, Δ]
      ring
    have hvr : |y / x - t| ≤ r := by
      rw [hv, abs_div, abs_of_pos hx, div_le_iff₀ hx, ← div_le_iff₀' hr]
      dsimp [x]
      linarith only [abs_nonneg a]
    have hvne : y / x - t ≠ 0 := by rw [hv]; exact div_ne_zero hline hx.ne'
    have hgap := apGeom_chart_gap μ t b₀ hx (b := y)
    have hstrict : 0 < μ.val (pt2 x y) - ((slopeCost μ t - b₀ * t) * x + b₀ * y) := by
      rw [hgap]
      exact mul_pos hx ((mul_pos hd (sq_pos_of_ne_zero hvne)).trans_le (hlower _ hvr))
    have hadd : pt2 a b + (x - a) • pt2 1 t = pt2 x y := by
      rw [apGeom_pt2_smul, mul_one, apGeom_pt2_add, add_sub_cancel]
    have htri := map_add_le_add μ.val (pt2 a b) ((x - a) • pt2 1 t)
    rw [hadd, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hshift] at htri
    change _ ≤ μ.val (pt2 a b) + (x - a) * slopeCost μ t at htri
    have haff : (slopeCost μ t - b₀ * t) * x + b₀ * y =
        (slopeCost μ t - b₀ * t) * a + b₀ * b + (x - a) * slopeCost μ t := by
      dsimp [y]
      ring
    rw [haff] at hstrict
    linarith only [htri, hstrict]

private theorem apGeom_gap_uniform_off_ray (μ : PtNorm 1) (t b₀ d r : ℝ)
    (hd : 0 < d) (hr : 0 < r)
    (hlower : ∀ v : ℝ, |v| ≤ r →
      d * v ^ 2 ≤ slopeCost μ (t + v) - slopeCost μ t - b₀ * v) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : ℝ, (a ≤ 0 ∨ r * a ≤ |b - a * t|) →
      η * ‖pt2 a b‖ ≤ μ.val (pt2 a b) - ((slopeCost μ t - b₀ * t) * a + b₀ * b) := by
  let S : Set (Pt 1) := Metric.sphere 0 1 ∩
    ({z : Pt 1 | z.fst ≤ 0} ∪ {z : Pt 1 | r * z.fst ≤ |z.snd 0 - z.fst * t|})
  let G : Pt 1 → ℝ := fun z => μ.val z - ((slopeCost μ t - b₀ * t) * z.fst + b₀ * z.snd 0)
  have ha : Continuous (fun z : Pt 1 => z.fst) := WithLp.continuous_fst _ _ _
  have hb : Continuous (fun z : Pt 1 => z.snd 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (WithLp.continuous_snd _ _ _)
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    ((isClosed_le ha continuous_const).union
      (isClosed_le (continuous_const.mul ha) ((hb.sub (ha.mul continuous_const)).abs)))
  have hnonempty : S.Nonempty := by
    refine ⟨pt2 0 1, ?_, Or.inl (show (0 : ℝ) ≤ 0 from le_rfl)⟩
    rw [Metric.mem_sphere, dist_zero_right, apGeom_pt2_norm]
    norm_num
  have hμ : Continuous (fun z : Pt 1 => μ.val z) :=
    continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)
  have hG : Continuous G :=
    hμ.sub ((continuous_const.mul ha).add (continuous_const.mul hb))
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hnonempty hG.continuousOn
  have hz0 : z ≠ 0 := by
    have hnorm := hz.1
    rw [Metric.mem_sphere, dist_zero_right] at hnorm
    intro he
    rw [he, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hη : 0 < G z := by
    have h := apGeom_gap_pos_off_ray μ t b₀ d r hd hr hlower
      (a := z.fst) (b := z.snd 0) (by rwa [apGeom_pt2_coords]) hz.2
    simpa only [apGeom_pt2_coords] using h
  refine ⟨G z, hη, ?_⟩
  intro a b hoff
  let N := ‖pt2 a b‖
  by_cases hzero : pt2 a b = 0
  · have ha₀ : a = 0 := congrArg (fun w : Pt 1 => w.fst) hzero
    have hb₀ : b = 0 := congrArg (fun w : Pt 1 => w.snd 0) hzero
    rw [hzero, ha₀, hb₀, norm_zero, map_zero]
    ring_nf
    exact le_rfl
  have hN : 0 < N := norm_pos_iff.mpr hzero
  let w := N⁻¹ • pt2 a b
  have hw : w = pt2 (N⁻¹ * a) (N⁻¹ * b) := apGeom_pt2_smul _ _ _
  have hwn : ‖w‖ = 1 := by
    rw [show w = N⁻¹ • pt2 a b by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)]
    exact inv_mul_cancel₀ hN.ne'
  have hwS : w ∈ S := by
    refine ⟨by rwa [Metric.mem_sphere, dist_zero_right], ?_⟩
    change w.fst ≤ 0 ∨ r * w.fst ≤ |w.snd 0 - w.fst * t|
    rw [hw]
    change N⁻¹ * a ≤ 0 ∨ r * (N⁻¹ * a) ≤ |N⁻¹ * b - (N⁻¹ * a) * t|
    rcases hoff with h | h
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hN.le) h)
    · right
      rw [show N⁻¹ * b - (N⁻¹ * a) * t = N⁻¹ * (b - a * t) by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hN), show r * (N⁻¹ * a) = N⁻¹ * (r * a) by ring]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN.le)
  have hscale : G w =
      N⁻¹ * (μ.val (pt2 a b) - ((slopeCost μ t - b₀ * t) * a + b₀ * b)) := by
    have hnorm : μ.val w = N⁻¹ * μ.val (pt2 a b) := by
      rw [show w = N⁻¹ • pt2 a b by rfl, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hN)]
    change μ.val w - _ = _
    rw [hnorm, hw]
    change N⁻¹ * μ.val (pt2 a b) - ((slopeCost μ t - b₀ * t) * (N⁻¹ * a) + b₀ * (N⁻¹ * b)) = _
    ring
  have hm := mul_le_mul_of_nonneg_left (hmin hwS) hN.le
  rw [hscale, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, mul_comm N] at hm
  exact hm

/-- aperture.tex eq. `angle` (l.127), with `ζ = (g(t₀) − b₀t₀, b₀)`. -/
theorem exists_mul_angle_sq_le_of_bounds (μ : PtNorm 1) (t₀ d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀)
    (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      c * ‖pt2 a b‖ * InnerProductGeometry.angle (pt2 a b) (pt2 1 t₀) ^ 2 ≤
        μ.val (pt2 a b) - ((slopeCost μ t₀ - b₀ * t₀) * a + b₀ * b) := by
  have hlower := fun v hv => (hG v hv).1
  obtain ⟨η, hη, haway⟩ := apGeom_gap_uniform_off_ray μ t₀ b₀ d₀ r hd₀ hr hlower
  let M := 1 + |t₀| + r
  have hM : 0 < M := by dsimp [M]; linarith only [abs_nonneg t₀, hr]
  let c := min (d₀ / M) (η / Real.pi ^ 2)
  refine ⟨c, lt_min (div_pos hd₀ hM) (div_pos hη (sq_pos_of_pos Real.pi_pos)), ?_⟩
  intro a b
  let θ := angle (pt2 a b) (pt2 1 t₀)
  change c * ‖pt2 a b‖ * θ ^ 2 ≤ _
  by_cases h : a ≤ 0 ∨ r * a ≤ |b - a * t₀|
  · have hθ := pow_le_pow_left₀ (angle_nonneg (pt2 a b) (pt2 1 t₀))
      (angle_le_pi (pt2 a b) (pt2 1 t₀)) 2
    have hc : c * Real.pi ^ 2 ≤ η :=
      (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp (min_le_right _ _)
    calc
      _ = (c * θ ^ 2) * ‖pt2 a b‖ := by ring
      _ ≤ η * ‖pt2 a b‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hθ (le_min (by positivity) (by positivity))).trans hc)
          (norm_nonneg _)
      _ ≤ _ := haway a b h
  · push Not at h
    obtain ⟨ha, hb⟩ := h
    let v := b / a - t₀
    have hv : |v| ≤ r := by
      change |b / a - t₀| ≤ r
      rw [div_sub' ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
      exact (by simpa only [mul_comm r a] using hb.le)
    have hchart : pt2 a b = a • pt2 1 (b / a) := by
      rw [apGeom_pt2_smul, mul_one, mul_comm a, div_mul_cancel₀ _ ha.ne']
    have hθ : θ ≤ |v| := by
      dsimp [θ, v]
      rw [hchart, angle_smul_left_of_pos _ _ ha]
      exact apGeom_angle_le_abs_sub _ _
    have hsq := pow_le_pow_left₀ (angle_nonneg (pt2 a b) (pt2 1 t₀)) hθ 2
    rw [sq_abs] at hsq
    have hs : |b / a| ≤ |t₀| + r := by
      rw [← sub_add_cancel (b / a) t₀]
      exact (abs_add_le _ _).trans (by linarith only [hv])
    have hn : ‖pt2 a b‖ ≤ a * M := by
      rw [hchart, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left ((apGeom_norm_chart_le _).trans
        (by dsimp [M]; linarith only [hs])) ha.le
    have hc : c * M ≤ d₀ := (le_div_iff₀ hM).mp (min_le_left _ _)
    have hc₀ : 0 ≤ c := le_min (by positivity) (by positivity)
    calc
      _ ≤ (c * (a * M)) * θ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc₀) (sq_nonneg _)
      _ = a * (c * M) * θ ^ 2 := by ring
      _ ≤ a * d₀ * v ^ 2 := mul_le_mul
        (mul_le_mul_of_nonneg_left hc ha.le) hsq (sq_nonneg _) (mul_nonneg ha.le hd₀.le)
      _ = a * (d₀ * v ^ 2) := by ring
      _ ≤ _ := by
        rw [apGeom_chart_gap μ t₀ b₀ ha]
        exact mul_le_mul_of_nonneg_left (hlower v hv) ha.le

end FPPLattice
