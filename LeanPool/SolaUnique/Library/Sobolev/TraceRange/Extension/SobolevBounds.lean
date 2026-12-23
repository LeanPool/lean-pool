/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.IntegralBounds
import all LeanPool.SolaUnique.Library.Sobolev.TraceRange.Extension.BoundaryAverages

/-!
# Sobolev bounds for the averaged extension

Obtain weak gradients, integrability and small boundary-layer errors
from the estimates for the averages and the fractional seminorm.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open Set Metric
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The real form of the pointwise Lipschitz estimate. -/
theorem DT9_lip_real {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {s Hm : ℝ}
    (hHm : 0 < Hm) {x x' : Fin n → ℝ} (hx : 0 < DT9_H B s x) (hxH : DT9_H B s x ≤ Hm)
    (hd : dist x x' ≤ DT9_H B s x / 4) :
    dist (DT9_G μ B β s x') (DT9_G μ B β s x) ≤
      32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
          (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 /
          (DT9_H B s x * ((DT9_H B s x / 4) ^ (n - 1)) ^ 2) *
        (∫⁻ z, ∫⁻ y, ‖β y - β z‖ₑ ∂μ ∂μ).toReal * dist x x' := by
  have hfin := hA.finite
  have hK₀0 : 0 ≤ 32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
      (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 := by
    have := hA.C_nonneg
    have := hA.c_pos
    have : 0 < min (1 / 2 : ℝ) (r₀ / (2 * Hm)) :=
      lt_min (by norm_num) (div_pos hA.r₀_pos (by positivity))
    positivity
  have hJ := DT9_J_lt_top hβ (univ : Set (Fin n → ℝ))
  simp only [Measure.restrict_univ] at hJ
  have hJS : ∫⁻ z in closedBall x (4 * DT9_H B s x),
      ∫⁻ y in closedBall x (4 * DT9_H B s x), ‖β y - β z‖ₑ ∂μ ∂μ ≤
      ∫⁻ z, ∫⁻ y, ‖β y - β z‖ₑ ∂μ ∂μ :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun z => setLIntegral_le_lintegral _ _)
  have h := DT9_lip_pt hA hβ hHm hx hxH hd
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ.ne)
    (h.trans (mul_le_mul_of_nonneg_left hJS bot_le))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eNorm] at h2
  rw [Real.dist_eq]
  refine h2.trans (le_of_eq ?_)
  ring

/-- The extension is locally Lipschitz where its scale is positive and bounded. -/
theorem DT9_locLip {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {s Hm : ℝ}
    (hHm : 0 < Hm) {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hpos : ∀ x ∈ U, 0 < DT9_H B s x)
    (hle : ∀ x ∈ U, DT9_H B s x ≤ Hm) : LocallyLipschitzOn U (DT9_G μ B β s) := by
  intro x₀ hx₀
  set h₀ := DT9_H B s x₀ with hh₀
  have hh₀0 : 0 < h₀ := hpos x₀ hx₀
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set r := min ε (h₀ / 16) with hr
  have hr0 : 0 < r := lt_min hε (by positivity)
  set K₀ := 32 * (1 + C * 16 ^ (n - 1) / (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1))) /
    (c * min (1 / 2) (r₀ / (2 * Hm)) ^ (n - 1)) ^ 2 with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have := hA.C_nonneg
    have := hA.c_pos
    have : 0 < min (1 / 2 : ℝ) (r₀ / (2 * Hm)) :=
      lt_min (by norm_num) (div_pos hA.r₀_pos (by positivity))
    positivity
  set J := (∫⁻ z, ∫⁻ y, ‖β y - β z‖ₑ ∂μ ∂μ).toReal with hJ
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  set L := K₀ / (h₀ / 2 * ((h₀ / 8) ^ (n - 1)) ^ 2) * J with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L.toNNReal, ball x₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hr0),
    LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_⟩
  rw [mem_ball] at hx hx'
  have hxU : x ∈ U := hεU (mem_ball.2 (lt_of_lt_of_le hx (min_le_left _ _)))
  have hlip := DT9_H_lip B s x x₀
  have hhx : h₀ / 2 ≤ DT9_H B s x := by
    have := (abs_le.1 hlip).1
    have : dist x x₀ < h₀ / 16 := lt_of_lt_of_le hx (min_le_right _ _)
    linarith
  have hd : dist x' x ≤ DT9_H B s x / 4 := by
    have := dist_triangle x' x₀ x
    rw [dist_comm x₀ x] at this
    have h1 : dist x' x₀ < h₀ / 16 := lt_of_lt_of_le hx' (min_le_right _ _)
    have h2 : dist x x₀ < h₀ / 16 := lt_of_lt_of_le hx (min_le_right _ _)
    linarith
  rw [dist_comm x' x] at hd
  have h := DT9_lip_real hA hβ hHm (hpos x hxU) (hle x hxU) hd
  rw [← hK₀, ← hJ] at h
  rw [Real.coe_toNNReal _ hL0, dist_comm (DT9_G μ B β s x)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  rw [hL]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK₀0 (by positivity) ?_) hJ0
  have h8 : h₀ / 8 ≤ DT9_H B s x / 4 := by linarith
  have hx0 : 0 ≤ DT9_H B s x := (hpos x hxU).le
  gcongr

/-- The mass of the weight is positive at a positive scale. -/
theorem DT9_mass_pos {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {s : ℝ} {x : Fin n → ℝ} (hx : 0 < DT9_H B s x) :
    0 < ∫ y, DT9_ψ (dist x y / DT9_H B s x) ∂μ := by
  have hfin := hA.finite
  have h1 := DT9_mass_lower hA hx hx le_rfl (le_max_left _ _)
  have hκ : 0 < min (1 / 2 : ℝ) (r₀ / DT9_H B s x) :=
    lt_min (by norm_num) (div_pos hA.r₀_pos hx)
  have h2 : 0 < μ (closedBall x (DT9_H B s x)) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (mul_pos hA.c_pos (pow_pos (mul_pos hκ hx) _))) h1
  exact lt_of_lt_of_le (ENNReal.toReal_pos h2.ne' (measure_ne_top μ _))
    (DT9_measureReal_le_mass μ x hx)

/-- At a positive scale the extension is continuous on the whole space. -/
theorem DT9_G_continuous {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)} {C c r₀ : ℝ}
    (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ) {s : ℝ}
    (hs : 0 < s) : Continuous (DT9_G μ B β s) := by
  have hfin := hA.finite
  have hpos : ∀ x, 0 < DT9_H B s x := fun x => lt_max_of_lt_right hs
  exact DT9_av_continuous hβ (DT9_H_continuous B s) hpos fun x => DT9_mass_pos hA (hpos x)

/-- Where `2 dist(x, B) > s ≥ 0`, the extension at scale `s` agrees near `x` with that at
scale `0`. -/
theorem DT9_G_eq_nhds (μ : Measure (Fin n → ℝ)) (B : Set (Fin n → ℝ)) (β : (Fin n → ℝ) → ℝ)
    {s : ℝ} {x : Fin n → ℝ} (hx : s < 2 * infDist x B) :
    DT9_G μ B β s =ᶠ[𝓝 x] DT9_G μ B β 0 := by
  have hV : IsOpen {x' : Fin n → ℝ | s < 2 * infDist x' B} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_infDist_pt B))
  filter_upwards [hV.mem_nhds hx] with x' hx'
  have h0 : (0 : ℝ) ≤ 2 * infDist x' B := by have := infDist_nonneg (x := x') (s := B); linarith
  simp only [DT9_G, DT9_H, max_eq_left hx'.le, max_eq_left h0]

theorem DT9_len_continuous : Continuous (len : (Fin n → ℝ) → ℝ) := by
  unfold len dot
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_apply i))

/-- `MemLp` from a finite `p`-th power integral. -/
theorem DT9_memLp_of_lintegral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {p : ℝ} (hp : 0 < p) {f : X → E} (hf : AEStronglyMeasurable f ν)
    (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂ν < ⊤) : MemLp f (ENNReal.ofReal p) ν := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp)
    ENNReal.ofReal_ne_top hf).2 ?_
  rwa [ENNReal.toReal_ofReal hp.le]

/-- The `Lᵖ` norms tend to `0` when the `p`-th power integrals do. -/
theorem DT9_eLpNorm_tendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : ℕ → Measure X} {p : ℝ} (hp : 0 < p) {f : ℕ → X → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) (ν k))
    (h : Tendsto (fun k => ∫⁻ x, ‖f k x‖ₑ ^ p ∂ν k) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (f k) (ENNReal.ofReal p) (ν k)) atTop (𝓝 0) := by
  have e : ∀ k, eLpNorm (f k) (ENNReal.ofReal p) (ν k) =
      (∫⁻ x, ‖f k x‖ₑ ^ p ∂ν k) ^ (1 / p) := fun k => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top (hf k),
      ENNReal.toReal_ofReal hp.le]
  simp_rw [e]
  have := h.ennrpow_const (1 / p)
  rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this

/-- The gradient integral over a set where the scale is at most `R'`. -/
theorem DT9_grad_int (hn : 2 ≤ n) {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)}
    {C c r₀ : ℝ} (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    (hβm : StronglyMeasurable β) {p : ℝ} (hp : 1 < p) {Hm : ℝ} (hHm : 0 < Hm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (E : Set (Fin n → ℝ)) (R' : ℝ), MeasurableSet E →
      (∀ x ∈ E, 0 < DT9_H B s x) → (∀ x ∈ E, DT9_H B s x ≤ Hm) →
      (∀ x ∈ E, DT9_H B s x ≤ R') →
      ∫⁻ x in E, ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ₑ ^ p ≤
        ENNReal.ofReal K * ∫⁻ q, (closedBall q.1 (8 * R')).indicator
          (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
          ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
          ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ) := by
  have hfin := hA.finite
  have hp0 : 0 < p := by linarith
  have hα : (n : ℝ) < p + 2 * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  obtain ⟨K₃, hK₃0, hK₃⟩ := DT9_grad_pow hA hβ hβm hp hHm
  obtain ⟨K₂, hK₂0, hK₂⟩ := DT9_tonelli hα
  refine ⟨K₃ * K₂, by positivity, fun s E R' hE hpos hle hR => ?_⟩
  have hFm : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ) => ‖β q.2 - β q.1‖ₑ ^ p :=
    ((hβm.measurable.comp measurable_snd).sub (hβm.measurable.comp measurable_fst)).eNorm.pow_const
      p
  have hF0 : ∀ y : Fin n → ℝ, ‖β (y, y).2 - β (y, y).1‖ₑ ^ p = 0 := fun y => by
    simp [ENNReal.zero_rpow_of_pos hp0]
  calc ∫⁻ x in E, ‖(fun i => lineDeriv ℝ (DT9_G μ B β s) x (Pi.single i 1))‖ₑ ^ p
      ≤ ∫⁻ x in E, ENNReal.ofReal K₃ *
          (ENNReal.ofReal (DT9_H B s x ^ (-(p + 2 * ((n - 1 : ℕ) : ℝ)))) *
          ∫⁻ q, (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
            (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
            ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ)) :=
        setLIntegral_mono' hE fun x hx => hK₃ s x (hpos x hx) (hle x hx)
    _ = ENNReal.ofReal K₃ * ∫⁻ x in E,
          ENNReal.ofReal (DT9_H B s x ^ (-(p + 2 * ((n - 1 : ℕ) : ℝ)))) *
          ∫⁻ q, (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.1 *
            (closedBall x (4 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
            ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K₃ * (ENNReal.ofReal K₂ * ∫⁻ q, (closedBall q.1 (8 * R')).indicator
          (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
          ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
          ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ)) := by
        gcongr
        exact hK₂ (μ.prod μ) (fun q => ‖β q.2 - β q.1‖ₑ ^ p) hFm hF0 E hE (DT9_H B s)
          (DT9_H_continuous B s).measurable hpos R' hR
    _ = _ := by rw [ENNReal.ofReal_mul hK₃0, mul_assoc]

/-- The value integral over a set where the scale is positive and at most `Hm`. -/
theorem DT9_val_int (hn : 1 ≤ n) {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)}
    {C c r₀ : ℝ} (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    (hβm : StronglyMeasurable β) {p : ℝ} (hp : 1 < p) {Hm : ℝ} (hHm : 0 < Hm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (E : Set (Fin n → ℝ)), MeasurableSet E →
      (∀ x ∈ E, 0 < DT9_H B s x) → (∀ x ∈ E, DT9_H B s x ≤ Hm) →
      ∫⁻ x in E, ‖DT9_G μ B β s x‖ₑ ^ p ≤ ENNReal.ofReal K * ∫⁻ y, ‖β y‖ₑ ^ p ∂μ := by
  have hfin := hA.finite
  obtain ⟨K₄, hK₄0, hK₄⟩ := DT9_val_pow hA hβ hp hHm
  obtain ⟨K₅, hK₅0, hK₅⟩ := DT9_val_kernel hn Hm
  refine ⟨K₄ * K₅, by positivity, fun s E hE hpos hle => ?_⟩
  have hg : Measurable fun y => ‖β y‖ₑ ^ p := hβm.measurable.eNorm.pow_const p
  have hW : Measurable fun x => DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ)) :=
    (DT9_H_continuous B s).measurable.pow_const _
  calc ∫⁻ x in E, ‖DT9_G μ B β s x‖ₑ ^ p
      ≤ ∫⁻ x in E, ENNReal.ofReal K₄ *
          (ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          ∫⁻ y, (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            ‖β y‖ₑ ^ p ∂μ) :=
        setLIntegral_mono' hE fun x hx => hK₄ s x (hpos x hx) (hle x hx)
    _ = ENNReal.ofReal K₄ * ∫⁻ x in E, ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          ∫⁻ y, (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            ‖β y‖ₑ ^ p ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K₄ * ∫⁻ y, ‖β y‖ₑ ^ p * (∫⁻ x in E,
          ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y) ∂μ := by
        rw [DT9_val_swap μ hg E (DT9_H_continuous B s).measurable hW]
    _ ≤ ENNReal.ofReal K₄ * ∫⁻ y, ‖β y‖ₑ ^ p * ENNReal.ofReal K₅ ∂μ := by
        gcongr with y
        exact hK₅ E (DT9_H B s) hE hpos hle y
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK₄0]
        ring

/-- The value integral over a layer where the scale equals `s`. -/
theorem DT9_val_layer (hn : 1 ≤ n) {μ : Measure (Fin n → ℝ)} {B : Set (Fin n → ℝ)}
    {C c r₀ : ℝ} (hA : DT9_Ahlfors μ B C c r₀) {β : (Fin n → ℝ) → ℝ} (hβ : Integrable β μ)
    (hβm : StronglyMeasurable β) {p : ℝ} (hp : 1 < p) {Hm : ℝ} (hHm : 0 < Hm) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (E : Set (Fin n → ℝ)), 0 < s → s ≤ Hm → MeasurableSet E →
      (∀ x ∈ E, DT9_H B s x = s) →
      ∫⁻ x in E, ‖DT9_G μ B β s x‖ₑ ^ p ≤ ENNReal.ofReal (K * s) * ∫⁻ y, ‖β y‖ₑ ^ p ∂μ := by
  have hfin := hA.finite
  obtain ⟨K₄, hK₄0, hK₄⟩ := DT9_val_pow hA hβ hp hHm
  refine ⟨K₄ * 4 ^ n, by positivity, fun s E hs hsH hE hEs => ?_⟩
  have hg : Measurable fun y => ‖β y‖ₑ ^ p := hβm.measurable.eNorm.pow_const p
  have hW : Measurable fun x => DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ)) :=
    (DT9_H_continuous B s).measurable.pow_const _
  have hinner : ∀ y, ∫⁻ x in E, ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
      (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y ≤
      ENNReal.ofReal (4 ^ n * s) := by
    intro y
    calc ∫⁻ x in E, ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y
        ≤ ∫⁻ x in E, ENNReal.ofReal (s ^ (-((n - 1 : ℕ) : ℝ))) *
            (closedBall y (2 * s)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x := by
          refine setLIntegral_mono' hE fun x hx => ?_
          rw [hEs x hx]
          by_cases hy : y ∈ closedBall x (2 * s)
          · rw [indicator_of_mem hy, indicator_of_mem (mem_closedBall_comm.1 hy)]
            exact le_rfl
          · rw [indicator_of_notMem hy]
            simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (s ^ (-((n - 1 : ℕ) : ℝ))) *
            (closedBall y (2 * s)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) x :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (s ^ (-((n - 1 : ℕ) : ℝ))) * ENNReal.ofReal ((2 * (2 * s)) ^ n) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one
            measurableSet_closedBall, Real.volume_pi_closedBall y (by positivity),
            Fintype.card_fin]
      _ = ENNReal.ofReal (4 ^ n * s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show 2 * (2 * s) = 4 * s by ring, mul_pow, ← Real.rpow_natCast s n,
            Nat.cast_sub hn, ← mul_assoc, mul_comm (s ^ _), mul_assoc, ← Real.rpow_add hs]
          congr 1
          simp
  calc ∫⁻ x in E, ‖DT9_G μ B β s x‖ₑ ^ p
      ≤ ∫⁻ x in E, ENNReal.ofReal K₄ *
          (ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          ∫⁻ y, (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            ‖β y‖ₑ ^ p ∂μ) :=
        setLIntegral_mono' hE fun x hx => hK₄ s x (by rw [hEs x hx]; exact hs)
          (by rw [hEs x hx]; exact hsH)
    _ = ENNReal.ofReal K₄ * ∫⁻ x in E, ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          ∫⁻ y, (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y *
            ‖β y‖ₑ ^ p ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K₄ * ∫⁻ y, ‖β y‖ₑ ^ p * (∫⁻ x in E,
          ENNReal.ofReal (DT9_H B s x ^ (-((n - 1 : ℕ) : ℝ))) *
          (closedBall x (2 * DT9_H B s x)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) y) ∂μ := by
        rw [DT9_val_swap μ hg E (DT9_H_continuous B s).measurable hW]
    _ ≤ ENNReal.ofReal K₄ * ∫⁻ y, ‖β y‖ₑ ^ p * ENNReal.ofReal (4 ^ n * s) ∂μ := by
        gcongr with y
        exact hinner y
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          show K₄ * 4 ^ n * s = K₄ * (4 ^ n * s) by ring, ENNReal.ofReal_mul hK₄0]
        ring

/-- The two-point integral of `β` restricted to pairs at distance at most `8 R`. -/
noncomputable def DT9_Φ (μ : Measure (Fin n → ℝ)) (β : (Fin n → ℝ) → ℝ) (p R : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, (closedBall q.1 (8 * R)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
    ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
    ‖β q.2 - β q.1‖ₑ ^ p ∂(μ.prod μ)

/-- The two-point integral is finite and tends to `0` with the distance cut. -/
theorem DT9_Φ_prop (hn : 1 ≤ n) {μ : Measure (Fin n → ℝ)} [SFinite μ] {p : ℝ} (hp : 1 < p)
    {β : (Fin n → ℝ) → ℝ} (hβm : StronglyMeasurable β)
    (hslobo : (∫⁻ x, ∫⁻ y, (if x = y then 0 else
      ENNReal.ofReal (|β x - β y| ^ p / len (x - y) ^ ((n : ℝ) - 1 + (p - 1)))) ∂μ ∂μ) < ⊤) :
    (∀ R, DT9_Φ μ β p R < ⊤) ∧
      ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) →
        Tendsto (fun k => DT9_Φ μ β p (s k)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (n : ℝ) - 1 + (p - 1) with ha
  set Sl : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q => if q.1 = q.2 then 0 else
    ENNReal.ofReal (|β q.1 - β q.2| ^ p / len (q.1 - q.2) ^ a) with hSl
  have hSlm : Measurable Sl := by
    refine Measurable.ite (isClosed_diagonal (X := Fin n → ℝ)).measurableSet measurable_const ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact (continuous_abs.measurable.comp ((hβm.measurable.comp measurable_fst).sub
        (hβm.measurable.comp measurable_snd))).pow_const p
    · exact (DT9_len_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const a
  have hSlfin : ∫⁻ q, Sl q ∂(μ.prod μ) < ⊤ := by
    rw [lintegral_prod _ hSlm.aemeasurable]
    exact hslobo
  set bound : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
      ‖β q.2 - β q.1‖ₑ ^ p with hbound
  have hbm : Measurable bound :=
    (ENNReal.measurable_ofReal.comp ((measurable_fst.dist measurable_snd).pow_const _)).mul
      (((hβm.measurable.comp measurable_snd).sub
        (hβm.measurable.comp measurable_fst)).eNorm.pow_const p)
  have hbfin : ∫⁻ q, bound q ∂(μ.prod μ) < ⊤ := by
    calc ∫⁻ q, bound q ∂(μ.prod μ) ≤ ∫⁻ q, ENNReal.ofReal (Real.sqrt n ^ a) * Sl q ∂(μ.prod μ) :=
          lintegral_mono fun q => DT9_slobo_le hn hp β q
      _ = ENNReal.ofReal (Real.sqrt n ^ a) * ∫⁻ q, Sl q ∂(μ.prod μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSlfin
  have hle : ∀ R q, (closedBall q.1 (8 * R)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
      ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
      ‖β q.2 - β q.1‖ₑ ^ p ≤ bound q := by
    intro R q
    rw [mul_assoc]
    refine mul_le_of_le_one_left' ?_
    by_cases h : q.2 ∈ closedBall q.1 (8 * R)
    · rw [indicator_of_mem h, Pi.one_apply]
    · rw [indicator_of_notMem h]
      exact zero_le_one
  refine ⟨fun R => lt_of_le_of_lt (lintegral_mono (hle R)) hbfin, fun {s} hs => ?_⟩
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.prod μ)
    (F := fun k q => (closedBall q.1 (8 * s k)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) q.2 *
      ENNReal.ofReal (dist q.1 q.2 ^ ((n : ℝ) - (p + 2 * ((n - 1 : ℕ) : ℝ)))) *
      ‖β q.2 - β q.1‖ₑ ^ p) (f := fun _ => 0) bound
    (fun k => ((DT9_measurable_ind (h := fun _ => s k) measurable_fst measurable_snd
      measurable_const 8).mul
      (ENNReal.measurable_ofReal.comp ((measurable_fst.dist measurable_snd).pow_const _))).mul
      (((hβm.measurable.comp measurable_snd).sub
        (hβm.measurable.comp measurable_fst)).eNorm.pow_const p))
    (fun k => Eventually.of_forall (hle (s k))) hbfin.ne (Eventually.of_forall fun q => ?_)
  · simp only [lintegral_zero] at h
    exact h
  by_cases hq : q.1 = q.2
  · refine tendsto_const_nhds.congr fun k => ?_
    simp [hq, ENNReal.zero_rpow_of_pos hp0]
  · have hd : 0 < dist q.1 q.2 := dist_pos.2 hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.eventually (Iio_mem_nhds (by positivity : 0 < dist q.1 q.2 / 8))]
      with k hk
    have hnot : q.2 ∉ closedBall q.1 (8 * s k) := by
      rw [mem_closedBall, not_le, dist_comm]
      linarith
    rw [indicator_of_notMem hnot]
    simp

/-- Two functions that agree on `U \ L`, `L ⊆ U`, differ in `Lᵖ(U)` by at most the sum of their
`Lᵖ(L)` norms. -/
theorem DT9_split {E : Type*} [NormedAddCommGroup E] {U L : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) (hL : MeasurableSet L) (hLU : L ⊆ U) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : (Fin n → ℝ) → E} (hfg : ∀ x ∈ U, x ∉ L → f x = g x) :
    eLpNorm (f - g) q (volume.restrict U) ≤
      eLpNorm f q (volume.restrict L) + eLpNorm g q (volume.restrict L) := by
  have e1 : (f - g) =ᵐ[volume.restrict U] L.indicator (f - g) := by
    refine (ae_restrict_iff' hU).2 (Eventually.of_forall fun x hx => ?_)
    by_cases hxL : x ∈ L
    · rw [indicator_of_mem hxL]
    · rw [indicator_of_notMem hxL, Pi.sub_apply, hfg x hx hxL, sub_self]
  rw [eLpNorm_congr_ae e1, eLpNorm_indicator_eq_eLpNorm_restrict hL.nullMeasurableSet,
    Measure.restrict_restrict hL, inter_eq_left.2 hLU]
  exact eLpNorm_sub_le hq

end PLaplace
