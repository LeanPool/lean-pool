/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages
import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Integral estimates for boundary averages

Kernel estimates and Tonelli give the gradient and value bounds in
terms of the fractional boundary integral.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The kernel bound `∫ max(|x - y|, r)^(-α) dx ≤ K r^(n - α)` for `α > n`. -/
theorem DT9_kernel_max {α : ℝ} (hα : (n : ℝ) < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Fin n → ℝ) (r : ℝ), 0 < r →
      ∫⁻ x, ENNReal.ofReal (max (dist x y) r ^ (-α)) ≤
        ENNReal.ofReal (K * r ^ ((n : ℝ) - α)) := by
  have hα0 : 0 < α := lt_of_le_of_lt n.cast_nonneg hα
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  set I := ∫⁻ v : Fin n → ℝ, ENNReal.ofReal (max ‖v‖ 1 ^ (-α)) with hI
  have hIfin : I < ⊤ := by
    have h1 : I ≤ ∫⁻ v : Fin n → ℝ,
        ENNReal.ofReal (2 ^ α) * ENNReal.ofReal ((1 + ‖v‖) ^ (-α)) := by
      refine lintegral_mono fun v => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm : (1 + ‖v‖) / 2 ≤ max ‖v‖ 1 := by
        rcases le_total ‖v‖ 1 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc max ‖v‖ 1 ^ (-α) ≤ ((1 + ‖v‖) / 2) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hm (by linarith)
        _ = 2 ^ α * (1 + ‖v‖) ^ (-α) := by
            rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ)
                ≤ 2),
              div_inv_eq_mul, mul_comm]
    refine h1.trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (finite_integral_one_add_norm (E := Fin n → ℝ) (μ := volume) (by rwa [hn]))
  refine ⟨I.toReal, ENNReal.toReal_nonneg, fun y r hr => ?_⟩
  set F : (Fin n → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (max ‖u‖ r ^ (-α)) with hF
  have hFm : Measurable F := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_norm.max measurable_const).pow_const _
  have e1 : ∫⁻ x, ENNReal.ofReal (max (dist x y) r ^ (-α)) = ∫⁻ u, F u := by
    simp_rw [dist_eq_norm]
    exact lintegral_sub_right_eq_self F y
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hr.ne'
  rw [hn] at hmap
  have e2 : ∫⁻ v, F (r • v) = ENNReal.ofReal (|(r ^ n)⁻¹|) * ∫⁻ u, F u := by
    rw [← lintegral_map hFm (measurable_const_smul r), hmap, lintegral_smul_measure]
    rfl
  have e3 : ∫⁻ v, F (r • v) = ENNReal.ofReal (r ^ (-α)) * I := by
    rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ?_
    rw [hF]
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg hr.le,
      show max (r * ‖v‖) r = r * max ‖v‖ 1 by rw [mul_max_of_nonneg _ _ hr.le, mul_one],
      Real.mul_rpow hr.le (by positivity)]
  have hrn : 0 < r ^ n := pow_pos hr n
  have e4 : ∫⁻ u, F u = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (r ^ (-α)) * I) := by
    rw [← e3, e2, abs_of_pos (inv_pos.2 hrn), ← mul_assoc, ← ENNReal.ofReal_mul hrn.le,
      mul_inv_cancel₀ hrn.ne', ENNReal.ofReal_one, one_mul]
  rw [e1, e4, ← mul_assoc, ← ENNReal.ofReal_mul hrn.le, mul_comm,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hIfin.ne]
  refine le_of_eq ?_
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, sub_eq_add_neg]

/-- The two-point kernel bound: integrating `h^(-α)` over the points `x` whose ball of radius
`4 h x` contains both `y` and `z` gives at most `K |y - z|^(n - α)`, and nothing when
`|y - z| > 8 R ≥ 8 h`. -/
theorem DT9_kernel_two {α : ℝ} (hα : (n : ℝ) < α) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (E : Set (Fin n → ℝ)), MeasurableSet E →
      ∀ (h : (Fin n → ℝ) → ℝ), (∀ x ∈ E, 0 < h x) → ∀ R : ℝ, (∀ x ∈ E, h x ≤ R) →
      ∀ y z : Fin n → ℝ, y ≠ z →
      ∫⁻ x in E, (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
          (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z *
          ENNReal.ofReal (h x ^ (-α)) ≤
        ENNReal.ofReal (K₂ * dist y z ^ ((n : ℝ) - α)) *
          (closedBall y (8 * R)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z := by
  have hα0 : 0 < α := lt_of_le_of_lt n.cast_nonneg hα
  obtain ⟨K, hK0, hK⟩ := DT9_kernel_max hα
  refine ⟨4 ^ α * K * 2 ^ (α - n), by positivity, ?_⟩
  intro E hE h hpos R hR y z hyz
  have hd : 0 < dist y z := dist_pos.2 hyz
  have hr : 0 < dist y z / 2 := by positivity
  by_cases hz : z ∈ closedBall y (8 * R)
  · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    calc ∫⁻ x in E, (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
          (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z *
          ENNReal.ofReal (h x ^ (-α))
        ≤ ∫⁻ x in E, ENNReal.ofReal (4 ^ α) *
            ENNReal.ofReal (max (dist x y) (dist y z / 2) ^ (-α)) := by
          refine setLIntegral_mono' hE fun x hx => ?_
          by_cases hy' : y ∈ closedBall x (4 * h x)
          · by_cases hz' : z ∈ closedBall x (4 * h x)
            · rw [indicator_of_mem hy', indicator_of_mem hz']
              simp only [Pi.one_apply, one_mul]
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [mem_closedBall] at hy' hz'
              have hM : max (dist x y) (dist y z / 2) ≤ 4 * h x := by
                refine max_le (by rw [dist_comm]; exact hy') ?_
                have := dist_triangle y x z
                have e1 := dist_comm x y
                have e2 := dist_comm x z
                linarith
              have hM0 : 0 < max (dist x y) (dist y z / 2) := lt_max_of_lt_right hr
              have hhx := hpos x hx
              calc h x ^ (-α) = 4 ^ α * (4 * h x) ^ (-α) := by
                    rw [Real.mul_rpow (by norm_num) hhx.le, ← mul_assoc,
                      ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
                _ ≤ 4 ^ α * max (dist x y) (dist y z / 2) ^ (-α) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM0 hM (by linarith))
                      (by positivity)
            · rw [indicator_of_notMem hz']
              simp
          · rw [indicator_of_notMem hy']
            simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (4 ^ α) *
            ENNReal.ofReal (max (dist x y) (dist y z / 2) ^ (-α)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (4 ^ α) * ∫⁻ x, ENNReal.ofReal (max (dist x y) (dist y z / 2) ^ (-α)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 ^ α) * ENNReal.ofReal (K * (dist y z / 2) ^ ((n : ℝ) - α)) := by
          gcongr
          exact hK y _ hr
      _ = ENNReal.ofReal (4 ^ α * K * 2 ^ (α - n) * dist y z ^ ((n : ℝ) - α)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.div_rpow hd.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
            neg_sub]
          ring
  · rw [indicator_of_notMem hz, mul_zero]
    refine le_of_le_of_eq (setLIntegral_mono' (g := fun _ => 0) hE fun x hx => ?_) (by simp)
    by_cases hy' : y ∈ closedBall x (4 * h x)
    · by_cases hz' : z ∈ closedBall x (4 * h x)
      · exfalso
        apply hz
        rw [mem_closedBall] at hy' hz' ⊢
        have h1 := dist_triangle z x y
        have h2 := hR x hx
        rw [dist_comm x y] at h1
        linarith
      · rw [indicator_of_notMem hz']
        simp
    · rw [indicator_of_notMem hy']
      simp

theorem DT9_measurable_ind {X : Type*} [MeasurableSpace X] {a g : X → (Fin n → ℝ)}
    (ha : Measurable a) (hg : Measurable g) {h : (Fin n → ℝ) → ℝ} (hh : Measurable h) (k : ℝ) :
    Measurable fun p => (closedBall (a p) (k * h (a p))).indicator
      (1 : (Fin n → ℝ) → ℝ≥0∞) (g p) := by
  have e : (fun p => (closedBall (a p) (k * h (a p))).indicator
      (1 : (Fin n → ℝ) → ℝ≥0∞) (g p)) =
      {p | dist (g p) (a p) ≤ k * h (a p)}.indicator 1 := by
    funext p
    simp [Set.indicator]
  rw [e]
  exact measurable_const.indicator
    (measurableSet_le (hg.dist ha) (measurable_const.mul (hh.comp ha)))

/-- Tonelli with the two-point kernel. -/
theorem DT9_tonelli {α : ℝ} (hα : (n : ℝ) < α) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (ν : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [SFinite ν]
      (F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞), Measurable F → (∀ y, F (y, y) = 0) →
      ∀ (E : Set (Fin n → ℝ)), MeasurableSet E →
      ∀ (h : (Fin n → ℝ) → ℝ), Measurable h → (∀ x ∈ E, 0 < h x) →
      ∀ R : ℝ, (∀ x ∈ E, h x ≤ R) →
      ∫⁻ x in E, ENNReal.ofReal (h x ^ (-α)) *
          ∫⁻ q, (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * F q ∂ν ≤
        ENNReal.ofReal K₂ * ∫⁻ q, (closedBall q.1 (8 * R)).indicator
          (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - α)) * F q ∂ν
              := by
  obtain ⟨K₂, hK₂0, hK⟩ := DT9_kernel_two hα
  refine ⟨K₂, hK₂0, ?_⟩
  intro ν _ F hF hF0 E hE h hh hpos R hR
  set G : (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun x q =>
    ENNReal.ofReal (h x ^ (-α)) * ((closedBall x (4 * h x)).indicator
      (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
      (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * F q) with hG
  have hGm : Measurable (Function.uncurry G) := by
    refine Measurable.mul ?_ (Measurable.mul (Measurable.mul ?_ ?_) (hF.comp measurable_snd))
    · exact ENNReal.measurable_ofReal.comp ((hh.comp measurable_fst).pow_const _)
    · exact DT9_measurable_ind measurable_fst measurable_snd.fst hh 4
    · exact DT9_measurable_ind measurable_fst measurable_snd.snd hh 4
  calc ∫⁻ x in E, ENNReal.ofReal (h x ^ (-α)) *
          ∫⁻ q, (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * F q ∂ν
      = ∫⁻ x in E, ∫⁻ q, G x q ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [hG, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ q, (∫⁻ x in E, G x q) ∂ν := lintegral_lintegral_swap hGm.aemeasurable
    _ ≤ ∫⁻ q, ENNReal.ofReal K₂ * ((closedBall q.1 (8 * R)).indicator
          (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - α)) * F q)
          ∂ν := by
        refine lintegral_mono fun q => ?_
        obtain ⟨y, z⟩ := q
        by_cases hyz : y = z
        · subst hyz
          simp [hG, hF0]
        have hm : Measurable fun x =>
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z *
            ENNReal.ofReal (h x ^ (-α)) :=
          ((DT9_measurable_ind measurable_id measurable_const hh 4).mul
            (DT9_measurable_ind measurable_id measurable_const hh 4)).mul
            (ENNReal.measurable_ofReal.comp (hh.pow_const _))
        have e : ∫⁻ x in E, G x (y, z) = (∫⁻ x in E,
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            (closedBall x (4 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z *
            ENNReal.ofReal (h x ^ (-α))) * F (y, z) := by
          rw [← lintegral_mul_const _ hm]
          refine lintegral_congr fun x => ?_
          simp only [hG]
          ring
        rw [e]
        calc _ ≤ (ENNReal.ofReal (K₂ * dist y z ^ ((n : ℝ) - α)) *
              (closedBall y (8 * R)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) z) * F (y, z) :=
              mul_le_mul_of_nonneg_right (hK E hE h hpos R hR y z hyz) bot_le
          _ = _ := by
              rw [ENNReal.ofReal_mul hK₂0]
              ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Jensen's inequality for a finite measure, from Hölder's inequality. -/
theorem DT9_holder {X : Type*} [MeasurableSpace X] (ν : Measure X) {p : ℝ} (hp : 1 < p)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ a, f a ∂ν) ^ p ≤ ν univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq1 : 1 / q * p = p - 1 := by
    rw [hq, Real.conjExponent]
    field_simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ a, f a ∂ν) ^ p ≤ ((∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * ν univ ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = ν univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hq1, mul_comm]

/-- The double oscillation integral of an integrable function is finite. -/
theorem DT9_J_lt_top {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {β : (Fin n → ℝ) → ℝ}
    (hβ : Integrable β μ) (S : Set (Fin n → ℝ)) :
    ∫⁻ z in S, ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ < ⊤ := by
  calc ∫⁻ z in S, ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ
      ≤ ∫⁻ z, ∫⁻ y, (‖β y‖ₑ + ‖β z‖ₑ) ∂μ ∂μ :=
        (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z =>
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => eNorm_sub_le))
    _ = ∫⁻ z, ((∫⁻ y, ‖β y‖ₑ ∂μ) + ‖β z‖ₑ * μ univ) ∂μ := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const]
    _ = (∫⁻ y, ‖β y‖ₑ ∂μ) * μ univ + (∫⁻ z, ‖β z‖ₑ ∂μ) * μ univ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_mul_const' _ _ (measure_ne_top μ univ)]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hβ.2 (measure_lt_top μ _),
        ENNReal.mul_lt_top hβ.2 (measure_lt_top μ _)⟩

/-- The pointwise bound on the line derivatives of the extension. -/
theorem DT9_lineDeriv_le {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {s Hm : ℝ}
    (hHm : 0 < Hm) {x : Fin n → ℝ} (hx : 0 < DT9_H B s x) (hxH : DT9_H B s x ≤ Hm)
    (v : Fin n → ℝ) :
    ‖lineDeriv ℝ (DT9_G μ B β s) x v‖ ≤
      32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
          (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 /
          (DT9_H B s x * ((DT9_H B s x / 4) ^ (n - 1)) ^ 2) *
        (∫⁻ z in closedBall x (4 * DT9_H B s x),
          ∫⁻ y in closedBall x (4 * DT9_H B s x), ‖β y - β z‖ₑ ∂μ ∂μ).toReal * ‖v‖ := by
  have hfin := hA.finite
  set K₀ := 32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
    (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have := hA.C_nonneg
    have := hA.c_pos
    have : 0 < min (1 / 2 : ℝ) (r₀ / (2 * Hm)) :=
      lt_min (by norm_num) (div_pos hA.r₀_pos (by positivity))
    positivity
  set J := ∫⁻ z in closedBall x (4 * DT9_H B s x),
    ∫⁻ y in closedBall x (4 * DT9_H B s x), ‖β y - β z‖ₑ ∂μ ∂μ with hJ
  have hJt : J ≠ ⊤ := (DT9_J_lt_top hβ _).ne
  refine norm_lineDeriv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [ball_mem_nhds x (by positivity : 0 < DT9_H B s x / 4)] with x' hx'
  rw [mem_ball, dist_comm] at hx'
  have h := DT9_lip_pt hA hβ hHm hx hxH hx'.le
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eNorm] at h2
  refine h2.trans (le_of_eq ?_)
  rw [dist_eq_norm, norm_sub_rev]
  ring

/-- The exponent bookkeeping of the gradient bound. -/
theorem DT9_pow_alg {h p : ℝ} (hh : 0 < h) (m : ℕ) :
    (1 / (h * ((h / 4) ^ m) ^ 2)) ^ p * (((4 * h) ^ m) * ((4 * h) ^ m)) ^ (p - 1) =
      (4 : ℝ) ^ ((2 * m : ℝ) * (2 * p - 1)) * h ^ (-(p + 2 * m)) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hA : 0 < 1 / (h * ((h / 4) ^ m) ^ 2) := by positivity
  have hB : 0 < ((4 * h) ^ m) * ((4 * h) ^ m) := by positivity
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, Real.rpow_def_of_pos h4,
    Real.rpow_def_of_pos hh, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [one_div, Real.log_inv, Real.log_mul hh.ne' (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hh.ne' h4.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul h4.ne' hh.ne']
  ring

/-- The `p`-th power of the gradient bound, as a weight `h^(-(p + 2n - 2))` times the
`p`-oscillation of `β` on `S × S`, `S = closedBall x (4 h)`. -/
theorem DT9_grad_pow {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    (hβm : StronglyMeasurable β) {p : ℝ} (hp : 1 < p) {Hm : ℝ} (hHm : 0 < Hm) :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ (s : ℝ) (x : Fin n → ℝ), 0 < DT9_H B s x → DT9_H B s x ≤ Hm →
      ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ₑ ^ p ≤
        ENNReal.ofReal K₃ * (ENNReal.ofReal (DT9_H B s x ^ (-(p + 2 * ((n - 1 : ℕ) : ℝ)))) *
          ∫⁻ q, (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
            (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
            ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ)) := by
  have hfin := hA.finite
  have hp0 : 0 < p := by linarith
  set K₀ := 32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
    (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have := hA.C_nonneg
    have := hA.c_pos
    have : 0 < min (1 / 2 : ℝ) (r₀ / (2 * Hm)) :=
      lt_min (by norm_num) (div_pos hA.r₀_pos (by positivity))
    positivity
  have hC := hA.C_nonneg
  refine ⟨K₀ ^ p * (C * C) ^ (p - 1) * (4 : ℝ) ^ ((2 * (n - 1 : ℕ) : ℝ) * (2 * p - 1)),
    by positivity, fun s x hx hxH => ?_⟩
  set h := DT9_H B s x with hh
  set S := closedBall x (4 * h) with hS
  set J := ∫⁻ z in S, ∫⁻ y in S, ‖β y - β z‖ₑ ∂μ ∂μ with hJ
  have hJt : J ≠ ⊤ := (DT9_J_lt_top hβ _).ne
  set A := K₀ / (h * ((h / 4) ^ (n - 1)) ^ 2) with hAdef
  have hA0 : 0 ≤ A := by positivity
  -- the sup norm of the gradient
  have hnorm : ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ ≤ A * J.toReal := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (DT9_lineDeriv_le hA hβ hHm hx hxH (Pi.single i 1)).trans (le_of_eq ?_)
    rw [Pi.norm_single, norm_one, mul_one]
  have h1 : ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ₑ ≤
      ENNReal.ofReal A * J := by
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hJt, ← ENNReal.ofReal_mul hA0]
    exact ENNReal.ofReal_le_ofReal hnorm
  -- `J` as a product integral and Jensen
  set F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q => ‖β q.2 - β q.1‖ₑ with hF
  have hFm : Measurable F :=
    ((hβm.measurable.comp measurable_snd).sub (hβm.measurable.comp measurable_fst)).eNorm
  set ν := (μ.restrict S).prod (μ.restrict S) with hν
  have hJν : J = ∫⁻ q, F q ∂ν := by
    rw [hν, lintegral_prod _ hFm.aemeasurable]
  have hνu : ν univ = μ S * μ S := by
    rw [hν, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  have hμS : μ S ≤ ENNReal.ofReal (C * (4 * h) ^ (n - 1)) := hA.upper x _ (by positivity)
  have hJp : J ^ p ≤ (ENNReal.ofReal (C * (4 * h) ^ (n - 1)) *
      ENNReal.ofReal (C * (4 * h) ^ (n - 1))) ^ (p - 1) * ∫⁻ q, F q ^ p ∂ν := by
    rw [hJν]
    refine (DT9_holder ν hp hFm.aemeasurable).trans ?_
    rw [hνu]
    gcongr
  have hFp : ∫⁻ q, F q ^ p ∂ν = ∫⁻ q, S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
      S.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 * ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ) := by
    rw [hν, Measure.prod_restrict, ← lintegral_indicator (measurableSet_closedBall.prod
      measurableSet_closedBall)]
    refine lintegral_congr fun q => ?_
    by_cases h1 : q.1 ∈ S
    · by_cases h2 : q.2 ∈ S
      · rw [indicator_of_mem (Set.mk_mem_prod h1 h2), indicator_of_mem h1, indicator_of_mem h2]
        simp [hF]
      · rw [indicator_of_notMem (show q ∉ S ×ˢ S from fun h => h2 h.2), indicator_of_notMem h2]
        simp
    · rw [indicator_of_notMem (show q ∉ S ×ˢ S from fun h => h1 h.1), indicator_of_notMem h1]
      simp
  calc ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ₑ ^ p
      ≤ (ENNReal.ofReal A * J) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = ENNReal.ofReal A ^ p * J ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ ≤ ENNReal.ofReal A ^ p * ((ENNReal.ofReal (C * (4 * h) ^ (n - 1)) *
          ENNReal.ofReal (C * (4 * h) ^ (n - 1))) ^ (p - 1) * ∫⁻ q, F q ^ p ∂ν) := by
        gcongr
    _ = ENNReal.ofReal (A ^ p * ((C * (4 * h) ^ (n - 1)) * (C * (4 * h) ^ (n - 1))) ^ (p - 1)) *
          ∫⁻ q, F q ^ p ∂ν := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hA0 hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [hFp, ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have e := DT9_pow_alg hx (p := p) (n - 1)
        have e2 : A ^ p * ((C * (4 * h) ^ (n - 1)) * (C * (4 * h) ^ (n - 1))) ^ (p - 1) =
            K₀ ^ p * (C * C) ^ (p - 1) * ((1 / (h * ((h / 4) ^ (n - 1)) ^ 2)) ^ p *
              (((4 * h) ^ (n - 1)) * ((4 * h) ^ (n - 1))) ^ (p - 1)) := by
          rw [hAdef, div_eq_mul_one_div K₀, Real.mul_rpow hK₀0 (by positivity),
            show (C * (4 * h) ^ (n - 1)) * (C * (4 * h) ^ (n - 1)) =
              (C * C) * (((4 * h) ^ (n - 1)) * ((4 * h) ^ (n - 1))) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
          ring
        rw [e2, e]
        ring

/-- The exponent bookkeeping of the value bound. -/
theorem DT9_pow_alg2 {h p : ℝ} (hh : 0 < h) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a * (2 * h) ^ m) ^ (p - 1) * (1 / (b * h ^ m)) ^ p =
      a ^ (p - 1) * (1 / b) ^ p * ((2 : ℝ) ^ ((m : ℝ) * (p - 1)) * h ^ (-(m : ℝ))) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.mul_rpow ha (by positivity), one_div, mul_inv, Real.mul_rpow (by positivity)
    (by positivity), ← one_div]
  have e : ((2 * h) ^ m) ^ (p - 1) * ((h ^ m)⁻¹) ^ p =
      (2 : ℝ) ^ ((m : ℝ) * (p - 1)) * h ^ (-(m : ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos h2, Real.rpow_def_of_pos hh, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_inv, Real.log_pow, Real.log_pow, Real.log_mul h2.ne' hh.ne']
    ring
  rw [← e]
  ring

/-- The `p`-th power of the value of the extension. -/
theorem DT9_val_pow {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    {p : ℝ} (hp : 1 < p) {Hm : ℝ} (hHm : 0 < Hm) :
    ∃ K₄ : ℝ, 0 ≤ K₄ ∧ ∀ (s : ℝ) (x : Fin n → ℝ), 0 < DT9_H B s x → DT9_H B s x ≤ Hm →
      ‖DT9_G μ B β s x‖ₑ ^ p ≤ ENNReal.ofReal K₄ *
        (ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          ∫⁻ y, (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            ‖β y‖ₑ ^ p ∂μ) := by
  have hfin := hA.finite
  have hp0 : 0 < p := by linarith
  set κ := min (1 / 2 : ℝ) (r₀ / Hm) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hA.r₀_pos hHm)
  have hC := hA.C_nonneg
  set b := c * κ ^ (n - 1) with hb
  have hb0 : 0 < b := mul_pos hA.c_pos (pow_pos hκ0 _)
  refine ⟨C ^ (p - 1) * (1 / b) ^ p * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (p - 1)),
    by positivity, fun s x hx hxH => ?_⟩
  set h := DT9_H B s x with hh
  set S := closedBall x (2 * h) with hS
  set w : (Fin n → ℝ) → ℝ := fun y => DT9_ψ (dist x y / h) with hw
  set m := ∫ y, w y ∂μ with hm
  set ℓ := b * h ^ (n - 1) with hℓ
  have hℓ0 : 0 < ℓ := mul_pos hb0 (pow_pos hx _)
  have hmℓ : ℓ ≤ m := by
    have h1 := DT9_mass_lower hA hHm hx hxH (le_max_left _ _)
    rw [← ofReal_measureReal (measure_ne_top μ _)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 h1
    refine le_trans ?_ (h2.trans (DT9_measureReal_le_mass μ x hx))
    rw [hℓ, hb, mul_assoc, ← mul_pow]
  have hm0 : 0 < m := hℓ0.trans_le hmℓ
  -- the first-power bound
  have h1 : ‖DT9_G μ B β s x‖ₑ ≤ (∫⁻ y in S, ‖β y‖ₑ ∂μ) * ENNReal.ofReal (1 / ℓ) := by
    change ‖(∫ y, β y * w y ∂μ) / m‖ₑ ≤ _
    rw [eNorm_eq_nnNorm, nnNorm_div, ENNReal.coe_div (nnNorm_ne_zero_iff.2 hm0.ne'),
      ← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm, Real.eNorm_of_nonneg hm0.le, div_eq_mul_inv]
    gcongr
    · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, eNorm_mul]
        refine mul_le_of_le_one_right' ?_
        rw [Real.eNorm_of_nonneg (DT9_ψ_nonneg _)]
        exact ENNReal.ofReal_le_one.2 (DT9_ψ_le_one _)
      · rw [indicator_of_notMem hy, hw]
        simp only
        rw [DT9_ψ_eq_zero_of_notMem hx hy, mul_zero, eNorm_zero]
    · rw [← ENNReal.ofReal_inv_of_pos hm0, one_div]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hℓ0 hmℓ)
  have hμS : μ S ≤ ENNReal.ofReal (C * (2 * h) ^ (n - 1)) := hA.upper x _ (by positivity)
  have hhol := DT9_holder (μ.restrict S) hp
    (f := fun y => ‖β y‖ₑ) hβ.aestronglyMeasurable.eNorm.restrict
  rw [Measure.restrict_apply_univ] at hhol
  have hind : ∫⁻ y in S, ‖β y‖ₑ ^ p ∂μ = ∫⁻ y, (closedBall x (2 * h)).indicator
      (1 : (Fin n → ℝ) → ℝ≥0∞) y * ‖β y‖ₑ ^ p ∂μ := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  calc ‖DT9_G μ B β s x‖ₑ ^ p
      ≤ ((∫⁻ y in S, ‖β y‖ₑ ∂μ) * ENNReal.ofReal (1 / ℓ)) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = (∫⁻ y in S, ‖β y‖ₑ ∂μ) ^ p * ENNReal.ofReal (1 / ℓ) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ ≤ (ENNReal.ofReal (C * (2 * h) ^ (n - 1)) ^ (p - 1) * ∫⁻ y in S, ‖β y‖ₑ ^ p ∂μ) *
          ENNReal.ofReal (1 / ℓ) ^ p := by
        gcongr
        exact hhol.trans (by gcongr)
    _ = ENNReal.ofReal ((C * (2 * h) ^ (n - 1)) ^ (p - 1) * (1 / ℓ) ^ p) *
          ∫⁻ y in S, ‖β y‖ₑ ^ p ∂μ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ENNReal.ofReal_mul
          (by positivity)]
        ring
    _ = _ := by
        rw [hind, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hℓ,
          DT9_pow_alg2 hx (n - 1) hC hb0]
        congr 2
        ring

/-- Tonelli for the value bound. -/
theorem DT9_val_swap (μ : Measure (Fin n → ℝ)) [SFinite μ] {g : (Fin n → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (E : Set (Fin n → ℝ)) {h W : (Fin n → ℝ) → ℝ} (hh : Measurable h)
    (hW : Measurable W) :
    ∫⁻ x in E, ENNReal.ofReal (W x) *
        ∫⁻ y, (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y * g y ∂μ =
      ∫⁻ y, g y * (∫⁻ x in E, ENNReal.ofReal (W x) *
        (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y) ∂μ := by
  have hm : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (W p.1) * ((closedBall p.1 (2 * h p.1)).indicator
        (1 : (Fin n → ℝ) → ℝ≥0∞) p.2 * g p.2) :=
    (ENNReal.measurable_ofReal.comp (hW.comp measurable_fst)).mul
      ((DT9_measurable_ind measurable_fst measurable_snd hh 2).mul (hg.comp measurable_snd))
  calc ∫⁻ x in E, ENNReal.ofReal (W x) *
        ∫⁻ y, (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y * g y ∂μ
      = ∫⁻ x in E, ∫⁻ y, ENNReal.ofReal (W x) *
          ((closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y * g y) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ y, (∫⁻ x in E, ENNReal.ofReal (W x) *
          ((closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y * g y)) ∂μ :=
        lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (W x) *
          ((closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y * g y))
          hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun y => ?_
        have hmeas : Measurable fun x => ENNReal.ofReal (W x) *
            (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y :=
          (ENNReal.measurable_ofReal.comp hW).mul
            (DT9_measurable_ind measurable_id measurable_const hh 2)
        rw [mul_comm (g y), ← lintegral_mul_const _ hmeas]
        exact lintegral_congr fun x => by ring

/-- The global value kernel: `∫_E h^(-(n-1)) 1[|x - y| ≤ 2h] dx` is bounded when `h ≤ R` on `E`. -/
theorem DT9_val_kernel (hn : 1 ≤ n) (R : ℝ) :
    ∃ K₅ : ℝ, 0 ≤ K₅ ∧ ∀ (E : Set (Fin n → ℝ)) (h : (Fin n → ℝ) → ℝ), MeasurableSet E →
      (∀ x ∈ E, 0 < h x) → (∀ x ∈ E, h x ≤ R) → ∀ y,
      ∫⁻ x in E, ENNReal.ofReal (h x ^ (-((n - 1 : ℕ) : ℝ))) *
        (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ≤ ENNReal.ofReal K₅ := by
  set m : ℝ := ((n - 1 : ℕ) : ℝ) with hmdef
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  set I := ∫⁻ u in ball (0 : Fin n → ℝ) (2 * |R| + 1), ENNReal.ofReal (‖u‖ ^ (-m)) with hI
  have hIfin : I < ⊤ := by
    have hint : IntegrableOn (fun u : Fin n → ℝ => ‖u‖ ^ (-m)) (ball 0 (2 * |R| + 1)) volume := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := m) (by rw [hfr]; exact hn)
        (by rw [hfr, hmdef]; exact_mod_cast Nat.sub_lt (by omega) one_pos) ?_
        (continuous_norm.measurable.pow_const _).aestronglyMeasurable
      refine Eventually.of_forall fun u => ?_
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
    have := hint.2
    rw [HasFiniteIntegral] at this
    refine lt_of_le_of_lt (le_of_eq ?_) this
    refine lintegral_congr fun u => ?_
    rw [Real.eNorm_of_nonneg (by positivity)]
  refine ⟨2 ^ m * I.toReal, by positivity, fun E h hE hpos hR y => ?_⟩
  have hne : ∀ᵐ x ∂(volume.restrict E), x ≠ y := by
    refine ae_restrict_of_ae (ae_iff.2 ?_)
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    rw [← Metric.closedBall_zero, Real.volume_pi_closedBall y le_rfl, mul_zero, Fintype.card_fin,
      zero_pow (by omega), ENNReal.ofReal_zero]
  calc ∫⁻ x in E, ENNReal.ofReal (h x ^ (-m)) *
        (closedBall x (2 * h x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y
      ≤ ∫⁻ x in E, ENNReal.ofReal (2 ^ m) *
          (ball y (2 * |R| + 1)).indicator (fun x => ENNReal.ofReal (dist x y ^ (-m))) x := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne, ae_restrict_mem hE] with x hx hxE
        by_cases hy : y ∈ closedBall x (2 * h x)
        · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
          rw [mem_closedBall] at hy
          have hd : 0 < dist x y := dist_pos.2 hx
          have hxb : x ∈ ball y (2 * |R| + 1) := by
            rw [mem_ball]
            have := hR x hxE
            have := le_abs_self R
            rw [dist_comm] at hy
            linarith
          rw [indicator_of_mem hxb, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc h x ^ (-m) ≤ (dist x y / 2) ^ (-m) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [dist_comm] at hy; linarith)
                  (by linarith)
            _ = 2 ^ m * dist x y ^ (-m) := by
                rw [Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
                  div_inv_eq_mul, mul_comm]
        · rw [indicator_of_notMem hy, mul_zero]
          exact bot_le
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ m) *
          (ball y (2 * |R| + 1)).indicator (fun x => ENNReal.ofReal (dist x y ^ (-m))) x :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 ^ m) * I := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
          hI]
        congr 1
        have e := lintegral_sub_right_eq_self (μ := volume)
          (fun u : Fin n → ℝ => (ball (0 : Fin n → ℝ) (2 * |R| + 1)).indicator
            (fun u => ENNReal.ofReal (‖u‖ ^ (-m))) u) y
        rw [lintegral_indicator measurableSet_ball] at e
        rw [← e, ← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun x => ?_
        simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
    _ = ENNReal.ofReal (2 ^ m * I.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hIfin.ne]

theorem DT9_len_le (z : Fin n → ℝ) : len z ≤ Real.sqrt n * ‖z‖ := by
  unfold len dot
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, z i * z i ≤ ∑ _i : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm z i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (z i), abs_mul_abs_self (z i)]
    _ = n * ‖z‖ ^ 2 := by simp

/-- The integrand of the two-point bound is dominated by the Slobodeckij integrand. -/
theorem DT9_slobo_le (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) (β : (Fin n → ℝ) → ℝ)
    (q : (Fin n → ℝ) × (Fin n → ℝ)) :
    ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
        ‖β q.2 - β q.1‖ₑ ^ p ≤
      ENNReal.ofReal (Real.sqrt n ^ ((n : ℝ) - 1 + (p - 1))) *
        (if q.1 = q.2 then 0 else
          ENNReal.ofReal (|β q.1 - β q.2| ^ p / len (q.1 - q.2) ^ ((n : ℝ) - 1 + (p - 1)))) := by
  obtain ⟨y, z⟩ := q
  have hp0 : 0 < p := by linarith
  by_cases hyz : y = z
  · subst hyz
    simp [ENNReal.zero_rpow_of_pos hp0]
  simp only [hyz, ↓reduceIte]
  set a : ℝ := (n : ℝ) - 1 + (p - 1) with ha
  have ha0 : 0 < a := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp : (n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)) = -a := by
    rw [Nat.cast_sub hn, ha]
    push_cast
    ring
  rw [hexp]
  have hd : 0 < dist y z := dist_pos.2 hyz
  set L := len (y - z) with hL
  have hLd : L ≤ Real.sqrt n * dist y z := by rw [dist_eq_norm]; exact DT9_len_le _
  have hL0 : 0 < L := by
    have := PLaplace.norm_le_len (y - z)
    rw [← dist_eq_norm] at this
    linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : dist y z ^ (-a) ≤ (L / Real.sqrt n) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hsn]; linarith)
      (by linarith)
  have h2 : (L / Real.sqrt n) ^ (-a) = Real.sqrt n ^ a / L ^ a := by
    rw [Real.div_rpow hL0.le hsn.le, Real.rpow_neg hL0.le, Real.rpow_neg hsn.le]
    field_simp
  calc dist y z ^ (-a) * |β y - β z| ^ p ≤ (L / Real.sqrt n) ^ (-a) * |β y - β z| ^ p :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.sqrt n ^ a * (|β y - β z| ^ p / L ^ a) := by
        rw [h2]
        ring

end PLaplace
