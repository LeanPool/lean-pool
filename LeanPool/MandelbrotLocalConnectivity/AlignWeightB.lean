/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignWeightA

/-!
# The weights of `Align` for actual maps, part B: the flat metric of `Q(I, J)` and the field `test`

[Jas26a, 2.3 (a)], [Kah06, 2.4], proved. In the universal cover `S r` of `U_N \ A_t`, with the
structure pulled back by `g = F^N` (that is, `g ∘ G` holomorphic), the
quadrilateral `Q(I, J)` is `S r` with the sides `I = ℝ` and `J = (lo, hi) + i r`, the ideal
interval of the lift `Θ` to the far end; `Ψ : S r → (0, a) × (0, 1)` is its
uniformization. The metric `s |Ψ'|` with `s = 1 / (1 - δ₁ - δ₂)`, pushed down to `U_N` by
`Surf.push`, has area at most `s² a` for the measure `AN g`, and every lifted path that runs
from relative height `≤ δ₁` at `I` to relative height `≤ δ₂` at `J` (or back) has length at least
`1` in the metric pulled back by `g`.

* `lift_hasDerivAt`: a lift through a holomorphic map with non-zero derivative is differentiable.
* `len_lift`: the length of a lifted path is at least the change of `s Im Ψ`.
* `flat_area`: the area of `s |Ψ'|`.
* `test_surf`: the metric of `test`.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.AlignWeight
open MLC.Funnel MLC.Surf MLC.CanonProof

/-! ## 1. Lifted paths -/

/--
**A lift through a locally invertible holomorphic map is differentiable**: if `P ∘ w = f` near
`y₀`, `w` is continuous at `y₀` and `P' (w y₀) ≠ 0`, then
`w' (y₀) = f' (y₀) / P' (w y₀)`. -/
theorem lift_hasDerivAt {P : ℂ → ℂ} {w f : ℝ → ℂ} {y₀ : ℝ} {v : ℂ}
    (hP : AnalyticAt ℂ P (w y₀)) (hP' : deriv P (w y₀) ≠ 0) (hw : ContinuousAt w y₀)
    (he : ∀ᶠ y in 𝓝 y₀, P (w y) = f y) (hf : HasDerivAt f v y₀) :
    HasDerivAt w ((deriv P (w y₀))⁻¹ * v) y₀ :=
  by
  have hs : HasStrictDerivAt P (deriv P (w y₀)) (w y₀) := hP.hasStrictDerivAt
  have h1 := hs.to_localInverse hP'
  have h0 : P (w y₀) = f y₀ := he.self_of_nhds
  rw [h0] at h1
  have h2 := h1.hasDerivAt.comp y₀ hf
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [he, hw.eventually (hs.eventually_left_inverse hP')] with y h3 h4
  simp only [Function.comp_apply, ← h3]; exact h4.symm

/--
**The length of a lifted path** in the metric `ρ`, which dominates `s |Ψ'|` in the metric of `P`,
is at least the change of `s Im Ψ`. Here `w` lifts `f` through `P`,
and `P' ∘ w ≠ 0` off a countable set of times. -/
theorem len_lift {r c d s : ℝ} (hcd : c ≤ d) (hs : 0 ≤ s) {P Ψ : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (S r)) (hΨ : DifferentiableOn ℂ Ψ (S r)) {w f v : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc c d)) (hwS : ∀ y ∈ Icc c d, w y ∈ S r)
    (he : ∀ y ∈ Icc c d, P (w y) = f y) (hf : ∀ y ∈ Ioo c d, HasDerivAt f (v y) y)
    {E : Set ℝ} (hE : E.Countable) (hE' : ∀ y ∈ Ioo c d \ E, deriv P (w y) ≠ 0)
    {ρ : ℂ → ℝ≥0∞}
    (hρ :
      ∀ z ∈ S r,
        deriv P z ≠ 0 →
          ENNReal.ofReal (s * ‖deriv Ψ z‖) ≤ ρ z * ENNReal.ofReal ‖deriv P z‖) :
    ENNReal.ofReal (s * |(Ψ (w d)).im - (Ψ (w c)).im|) ≤
      ∫⁻ y in Ioo c d, ρ (w y) * ENNReal.ofReal ‖v y‖ :=
  by
  set x : ℝ → ℝ := fun y => s * (Ψ (w y)).im with hx
  set x' : ℝ → ℝ := fun y => s * (deriv Ψ (w y) * ((deriv P (w y))⁻¹ * v y)).im with hx'
  have hd : ∀ y ∈ Ioo c d \ E, HasDerivAt x (x' y) y := fun y hy =>
    by
    have hyI : Icc c d ∈ 𝓝 y := Icc_mem_nhds hy.1.1 hy.1.2
    have hS : S r ∈ 𝓝 (w y) := (isOpen_S r).mem_nhds (hwS y (Ioo_subset_Icc_self hy.1))
    have h1 :=
      lift_hasDerivAt (hP.analyticAt hS) (hE' y hy) (hwc.continuousAt hyI)
        (Filter.mem_of_superset hyI fun y' hy' => he y' hy') (hf y hy.1)
    have h2 := ((hΨ.differentiableAt hS).hasDerivAt.comp y h1)
    exact (imCLM.hasFDerivAt.comp_hasDerivAt y h2).const_mul s
  have hc : ContinuousOn x (Icc c d) :=
    continuousOn_const.mul
      (continuous_im.comp_continuousOn (hΨ.continuousOn.comp hwc fun y hy => hwS y hy))
  have hb : ∀ y ∈ Ioo c d \ E, ENNReal.ofReal |x' y| ≤ ρ (w y) * ENNReal.ofReal ‖v y‖ :=
    fun y hy => by
    have hz := hwS y (Ioo_subset_Icc_self hy.1)
    have hP0 := hE' y hy
    have hn : 0 < ‖deriv P (w y)‖ := norm_pos_iff.2 hP0
    have h1 : |x' y| ≤ s * ‖deriv Ψ (w y)‖ * (‖deriv P (w y)‖⁻¹ * ‖v y‖) :=
      by
      rw [hx']; dsimp only
      rw [abs_mul, abs_of_nonneg hs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) hs
      rw [norm_mul, norm_mul, norm_inv]
    calc
      ENNReal.ofReal |x' y| ≤
          ENNReal.ofReal (s * ‖deriv Ψ (w y)‖) *
            ENNReal.ofReal (‖deriv P (w y)‖⁻¹ * ‖v y‖) :=
        by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal h1
      _ ≤
          ρ (w y) * ENNReal.ofReal ‖deriv P (w y)‖ *
            ENNReal.ofReal (‖deriv P (w y)‖⁻¹ * ‖v y‖) :=
        by gcongr; exact hρ _ hz hP0
      _ = ρ (w y) * ENNReal.ofReal ‖v y‖ := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc,
          mul_inv_cancel₀ hn.ne', one_mul]
  have e : s * |(Ψ (w d)).im - (Ψ (w c)).im| = |x d - x c| := by rw [hx]; dsimp only; rw [←
      mul_sub, abs_mul, abs_of_nonneg hs]
  rw [e]
  rcases le_total 0 (x d - x c) with h | h
  · rw [abs_of_nonneg h]; exact sub_le_lintegral hcd hE hc hd hb
  · rw [abs_of_nonpos h, neg_sub]
    have hd' : ∀ y ∈ Ioo c d \ E, HasDerivAt (fun y => -x y) (-x' y) y := fun y hy =>
      (hd y hy).neg
    have :=
      sub_le_lintegral (g := fun y => ρ (w y) * ENNReal.ofReal ‖v y‖) hcd hE hc.neg hd'
        (fun y hy => by rw [abs_neg]; exact hb y hy)
    simpa [sub_eq_add_neg, add_comm] using this

/-! ## 2. The area of the flat metric -/

/-- `∫ (s |Ψ'|)² ≤ s² a`: `Ψ` maps `S r` injectively into `(0, a) × (0, 1)`. -/
theorem flat_area {r lo hi a s : ℝ} (hs : 0 ≤ s) {Φ Ψ : ℂ → ℂ} (q : QU r lo hi a Φ Ψ) :
    ∫⁻ z in S r, ENNReal.ofReal (s * ‖deriv Ψ z‖) ^ 2 ≤ ENNReal.ofReal (s ^ 2 * a) :=
  by
  have hSm : MeasurableSet (S r) := (isOpen_S r).measurableSet
  have hd :
    ∀ z ∈ S r,
      HasFDerivWithinAt Ψ
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Ψ z)).restrictScalars ℝ) (S r) z :=
    fun z hz =>
    ((q.d'.differentiableAt
            ((isOpen_S r).mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
  have hinj : InjOn Ψ (S r) := fun z hz w hw hzw => by rw [← q.r z hz, ← q.r w hw, hzw]
  have h5 : volume (Ψ '' S r) ≤ ENNReal.ofReal a := by
    calc
      _ ≤ volume (Surf.Bx a) := measure_mono (by rintro _ ⟨z, hz, rfl⟩; exact q.m' hz)
      _ = _ := by
        rw [Surf.Bx, vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo,
          Real.volume_Ioo];
        simp
  have h6 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hd hinj 1
  simp only [Pi.one_apply, mul_one, setLIntegral_one, Cyl.abs_det_smulRight] at h6
  have e1 :
    ∀ z,
      ENNReal.ofReal (s * ‖deriv Ψ z‖) ^ 2 =
        ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (‖deriv Ψ z‖ ^ 2) :=
    fun z => by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp only [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h6,
    ENNReal.ofReal_mul (by positivity)]
  gcongr

/-! ## 3. The metric of `test` -/

/-- **The metric of `test`** ([Jas26a, 2.3 (a)]; [Kah06, 2.4], proved). `G : S r → U_N \ A_t` is
the universal cover at the initial hole, with `g ∘ G` holomorphic for `g = F^N`;
`Θ : S r → S r'` the lift to the cover at the final hole (a conformal isomorphism, in the normal
form `Cf`), with ideal interval `(lo, hi)`, and `Ψ` the uniformization of
`Q(I, J)`, of width `a`. The metric `|Ψ'| / (1 - δ₁ - δ₂)`, pushed down by `Surf.push`, has area
`≤ a / (1 - δ₁ - δ₂)²` for `AN g`, and length `≥ 1` along every path of `U_N` that lifts
to a path `w` from relative height `≤ δ₁` at `I` to relative height `≤ δ₂` at `J`, or back; the
lengths are those of the metric of `g`: `v` is the derivative of `g` along the path. -/
theorem test_surf {r lo hi a r' A B C D δ₁ δ₂ : ℝ} {Φ Ψ Θ Θ' G g Pa Pb : ℂ → ℂ} {Wset : Set ℂ}
    (q : QU r lo hi a Φ Ψ) (Cf : Cf r r' Θ A B C D)
    (L : Lift Pa Pb r r' Θ Θ') (hJ : Jv r r' Θ = Ioo lo hi) (hP : DifferentiableOn ℂ (fun z => g
        (G z)) (S r)) (hG : ContinuousOn G (S r)) (hg : Differentiable ℝ g)
    (hg0 : ∀ w ∈ Wset, 0 ≤ (fderiv ℝ g w).det) (hW : MeasurableSet Wset) (hGW : MapsTo G (S r)
        Wset) (hδ : δ₁ + δ₂ < 1) :
    ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧ ∫⁻ y, ρ y ^ 2 ∂(AN g Wset) ≤ ENNReal.ofReal (a / (1 - δ₁ - δ₂)
        ^ 2) ∧
      ∀ (c d : ℝ) (w f v : ℝ → ℂ) (E : Set ℝ), c ≤ d → ContinuousOn w (Icc c d) → (∀ y ∈ Icc c d,
          w y ∈ S r) → (∀ y ∈ Icc c d, g (G (w y)) = f y) →
        (∀ y ∈ Ioo c d, HasDerivAt f (v y) y) → E.Countable → (∀ y ∈ Ioo c d \ E,
            deriv (fun z => g (G z)) (w y) ≠ 0) →
        ((w c).im / r ≤ δ₁ ∧ (Θ (w d)).im / r' ≤ δ₂ ∨ (Θ (w c)).im / r' ≤ δ₂ ∧ (w d).im / r ≤ δ₁) →
        1 ≤ ∫⁻ y in Ioo c d, ρ (G (w y)) * ENNReal.ofReal ‖v y‖ := by
  set P : ℂ → ℂ := fun z => g (G z) with hPdef
  have hq : 0 < 1 - δ₁ - δ₂ := by linarith
  set s : ℝ := 1 / (1 - δ₁ - δ₂) with hsdef
  have hs : 0 < s := by positivity
  -- the open set where `P` is locally invertible
  have hPc : ContinuousOn (deriv P) (S r) := (hP.deriv (isOpen_S r)).continuousOn
  set V : Set ℂ := S r ∩ deriv P ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V := hPc.isOpen_inter_preimage (isOpen_S r) isOpen_compl_singleton
  have hVS : V ⊆ S r := inter_subset_left
  set σ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (s * ‖deriv Ψ z‖) with hσ
  have hσm : Measurable σ := ((measurable_deriv Ψ).norm.const_mul s).ennreal_ofReal
  obtain ⟨ρ, hρm, hρa, hρl⟩ := Surf.push hVo (hP.mono hVS) (fun z hz => hz.2) (hG.mono hVS)
      (fun z _ => rfl) (fun w _ => hg w) hg0 hVo.measurableSet subset_rfl hW
    (fun z hz => hGW (hVS hz)) hσm
  refine ⟨ρ, hρm, ?_, ?_⟩
  · refine hρa.trans ((lintegral_mono_set hVS).trans ((flat_area hs.le q).trans (le_of_eq ?_)))
    congr 1; rw [hsdef]; field_simp
  · intro c d w f v E hcd hwc hwS he hf hE hE' hends
    have h1 := len_lift (ρ := fun z => ρ (G z)) hcd hs.le hP q.d' hwc hwS he hf hE hE' (fun z hz
        hz' => hρl z ⟨hz, hz'⟩)
    have hc0 := hwS c ⟨le_rfl, hcd⟩
    have hd0 := hwS d ⟨hcd, le_rfl⟩
    have hr := Cf.hh
    have hr' := Cf.hh'
    -- the vertical coordinate at the ends
    have hlo : ∀ z ∈ S r, z.im / r ≤ δ₁ → (Ψ z).im ≤ δ₁ := fun z hz h => (qu_im_le q hr hz).trans h
    have hhi : ∀ z ∈ S r, (Θ z).im / r' ≤ δ₂ → 1 - δ₂ ≤ (Ψ z).im := fun z hz h => by
      have := qu_high_strip q Cf L hJ (L.m hz)
      rw [L.l z hz] at this; linarith
    have h2 : 1 - δ₁ - δ₂ ≤ |(Ψ (w d)).im - (Ψ (w c)).im| := by
      rcases hends with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · have := hlo _ hc0 k1; have := hhi _ hd0 k2
        exact le_trans (by linarith) (le_abs_self _)
      · have := hhi _ hc0 k1; have := hlo _ hd0 k2
        exact le_trans (by linarith) (neg_le_abs _)
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hsdef, one_div, ← div_eq_inv_mul, le_div_iff₀ hq, one_mul]; exact h2

end MLC.AlignWeight
