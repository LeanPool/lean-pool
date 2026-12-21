/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.Average
public import LeanPool.LiYau.Oscillation
public import LeanPool.LiYau.Schur

/-!
# The local Poincaré inequality (paper, Lemma `ana-local-PI`)

For `B = B(o,r)` with `Λ r² ≤ 1`, `f ∈ 𝓕_loc(U)`, `U ⊇ \bar B(o, λr)`, `f ∈ L¹(B)` and
`1 ≤ p < ∞`:
`∫_B |f - f_B|^p dμ ≤ (C r)^p ∫_{λB} Γ(f)^{p/2} dμ`, `C = 4(1+2√A)/m₀`.
Step 4 of the paper (truncation) is not needed here: the test functions of Step 2 are bounded
for every `f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



section Jensen

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `(∫_s h)^p ≤ μ(s)^{p-1} ∫_s h^p` (Hölder with the constant `1`). -/
theorem lintegral_rpow_le_measure {s : Set α} {h : α → ℝ≥0∞} (hh : AEMeasurable h (μ.restrict s))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x in s, h x ∂μ) ^ p ≤ μ s ^ (p - 1) * ∫⁻ x in s, h x ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  set q : ℝ := (1 - p⁻¹)⁻¹ with hq
  have hp0 : 0 < p := by linarith
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hpq : q.HolderConjugate p := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [hq]; exact one_lt_inv₀ (by linarith) |>.mpr (by linarith [inv_pos.mpr hp0])
    · rw [hq, inv_inv]; ring
  have h1q : 1 / q = 1 - p⁻¹ := by rw [hq, one_div, inv_inv]
  have hpdq : 1 / q * p = p - 1 := by rw [h1q, sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hpq
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hh
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow] at hH
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ] at hH
  calc (∫⁻ x in s, h x ∂μ) ^ p
      ≤ (μ s ^ (1 / q) * (∫⁻ x in s, h x ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = μ s ^ (p - 1) * ∫⁻ x in s, h x ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hpdq, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

end Jensen

namespace PoincareKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : PoincareKernel X)

omit [ProperSpace X] [GeodesicSpace X] in
omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- `(t, x, z) ↦ H_t(x,z)` is continuous on `(0,∞) × X × X`. -/
lemma Hk_contOn3 (A Λ δ : ℝ) :
    ContinuousOn (fun q : ℝ × X × X => G.Hk A Λ δ q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hpos : ∀ q ∈ (Ioi (0:ℝ) ×ˢ (univ : Set (X × X))), G.p q.1 q.2.1 q.2.2 ≠ 0 :=
    fun q hq => (G.pos _ hq.1 _ _).ne'
  have htc : ContinuousOn (fun q : ℝ × X × X => q.1) (Ioi 0 ×ˢ univ) :=
    continuous_fst.continuousOn
  have htne : ∀ q ∈ (Ioi (0:ℝ) ×ˢ (univ : Set (X × X))), q.1 ≠ 0 := fun q hq => ne_of_gt hq.1
  change ContinuousOn (fun q : ℝ × X × X => Real.sqrt (G.p q.1 q.2.1 q.2.2 *
    (G.p q.1 q.2.1 q.2.2 * (δ * (G.p' q.1 q.2.1 q.2.2 / G.p q.1 q.2.1 q.2.2) + Λ + A / q.1)))) _
  exact (G.cont.mul (G.cont.mul (((continuousOn_const.mul (G.cont'.div G.cont hpos)).add
    continuousOn_const).add (continuousOn_const.div htc htne)))).sqrt

omit [ProperSpace X] [GeodesicSpace X] in
/-- Joint measurability of `K_T`. -/
lemma KT_meas (A Λ δ T : ℝ) : Measurable (uncurry (G.KT A Λ δ T)) := by
  classical
  set F : ℝ × X × X → ℝ := (Ioi (0:ℝ) ×ˢ (univ : Set (X × X))).piecewise
    (fun q => G.Hk A Λ δ q.1 q.2.1 q.2.2) (fun _ => 0) with hF
  have hFm : Measurable F := (G.Hk_contOn3 A Λ δ).measurable_piecewise continuousOn_const
    (measurableSet_Ioi.prod MeasurableSet.univ)
  have hG : Measurable fun y : X × X => ∫⁻ t in Ioc 0 T, ENNReal.ofReal (F (t, y)) :=
    (ENNReal.measurable_ofReal.comp hFm).lintegral_prod_left'
  have heq : uncurry (G.KT A Λ δ T) = fun y : X × X =>
      ∫⁻ t in Ioc 0 T, ENNReal.ofReal (F (t, y)) := by
    funext y
    change G.KT A Λ δ T y.1 y.2 = _
    unfold GradientKernel.KT
    refine setLIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    change ENNReal.ofReal (G.Hk A Λ δ t y.1 y.2) = ENNReal.ofReal (F (t, y))
    rw [hF, Set.piecewise_eq_of_mem _ _ _ (show (t, y) ∈ Ioi (0:ℝ) ×ˢ (univ : Set (X × X)) from
      ⟨ht.1, mem_univ _⟩)]
  rw [heq]; exact hG

/-- `Kg(x) = ∫ K_T(x,z) 1_{λB}(z) √Γ(f)(z) dμ(z)`. -/
noncomputable def Kg (A Λ δ : ℝ) (o : X) (r : ℝ) (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  ∫⁻ z, G.KT A Λ δ (r ^ 2) x z *
    ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z) ∂G.μ

/-- Step 3, first part: for almost every `x ∈ B`,
`(m₀/2) |f(x) - f_B| ≤ Kg(x) + μ(B)⁻¹ ∫_B Kg`. -/
theorem avg_bound {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lam A δ * r) ⊆ U) (hfB : IntegrableOn f (ball o r) G.μ) :
    ∀ᵐ x ∂G.μ.restrict (ball o r), ENNReal.ofReal (m0 A δ / 2 * |f x - ⨍ y in ball o r, f y ∂G.μ|) ≤
      G.Kg A Λ δ o r f x + (G.μ (ball o r))⁻¹ * ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have hm0 := m0_pos A δ
  have hgm : Measurable fun z =>
      ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z) :=
    ENNReal.measurable_ofReal.comp ((G.Γ_measurable f).sqrt.indicator measurableSet_ball)
  have hosc := G.pointwise_oscillation hA hΛ hδ hLY hr hΛr hfm hU hf hUB
  have hμ0 : G.μ (ball o r) ≠ 0 := (isOpen_ball.measure_pos G.μ (nonempty_ball.mpr hr)).ne'
  have hμT : G.μ (ball o r) ≠ ⊤ := (G.measure_ball_lt_top o r).ne
  have hmB : 0 < (G.μ (ball o r)).toReal := ENNReal.toReal_pos hμ0 hμT
  filter_upwards [ae_restrict_of_ae hosc, ae_restrict_mem measurableSet_ball] with x hx hxB
  have hy : ∀ᵐ y ∂G.μ.restrict (ball o r),
      ENNReal.ofReal (m0 A δ / 2 * |f x - f y|) ≤ G.Kg A Λ δ o r f x + G.Kg A Λ δ o r f y := by
    refine (ae_restrict_iff' measurableSet_ball).mpr (hx.mono fun y hy hyB => ?_)
    refine (hy hxB hyB).trans (le_of_eq ?_)
    unfold Kg
    have hAE : AEMeasurable (fun z => G.KT A Λ δ (r ^ 2) x z *
        ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z)) G.μ :=
      (G.KT_aemeas A Λ δ _ x).mul hgm.aemeasurable
    rw [← lintegral_add_left' hAE]
    refine lintegral_congr fun z => ?_
    ring
  -- real part
  have hfx : IntegrableOn (fun y => f x - f y) (ball o r) G.μ :=
    (integrableOn_const hμT).sub hfB
  have havg : f x - ⨍ y in ball o r, f y ∂G.μ =
      ((G.μ (ball o r)).toReal)⁻¹ * ∫ y in ball o r, (f x - f y) ∂G.μ := by
    rw [setAverage_eq, smul_eq_mul, integral_sub (integrableOn_const hμT) hfB,
      setIntegral_const, smul_eq_mul, measureReal_def, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hmB.ne', one_mul]
  have hreal : m0 A δ / 2 * |f x - ⨍ y in ball o r, f y ∂G.μ| ≤
      ((G.μ (ball o r)).toReal)⁻¹ * ∫ y in ball o r, m0 A δ / 2 * |f x - f y| ∂G.μ := by
    rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hmB), integral_const_mul]
    have := abs_integral_le_integral_abs (f := fun y => f x - f y) (μ := G.μ.restrict (ball o r))
    have h2 : 0 ≤ m0 A δ / 2 := by positivity
    calc m0 A δ / 2 * (((G.μ (ball o r)).toReal)⁻¹ * |∫ y in ball o r, (f x - f y) ∂G.μ|)
        ≤ m0 A δ / 2 * (((G.μ (ball o r)).toReal)⁻¹ * ∫ y in ball o r, |f x - f y| ∂G.μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this
            (inv_pos.mpr hmB).le) h2
      _ = _ := by ring
  have hI : Integrable (fun y => m0 A δ / 2 * |f x - f y|) (G.μ.restrict (ball o r)) :=
    hfx.abs.const_mul _
  calc ENNReal.ofReal (m0 A δ / 2 * |f x - ⨍ y in ball o r, f y ∂G.μ|)
      ≤ ENNReal.ofReal (((G.μ (ball o r)).toReal)⁻¹ *
          ∫ y in ball o r, m0 A δ / 2 * |f x - f y| ∂G.μ) := ENNReal.ofReal_le_ofReal hreal
    _ = (G.μ (ball o r))⁻¹ * ∫⁻ y in ball o r, ENNReal.ofReal (m0 A δ / 2 * |f x - f y|) ∂G.μ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmB.le), ENNReal.ofReal_inv_of_pos hmB,
          ENNReal.ofReal_toReal hμT, ofReal_integral_eq_lintegral_ofReal hI
            (Eventually.of_forall fun y => by positivity)]
    _ ≤ (G.μ (ball o r))⁻¹ * ∫⁻ y in ball o r,
          (G.Kg A Λ δ o r f x + G.Kg A Λ δ o r f y) ∂G.μ :=
        mul_le_mul' le_rfl (lintegral_mono_ae hy)
    _ = G.Kg A Λ δ o r f x + (G.μ (ball o r))⁻¹ * ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ∂G.μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, mul_add, mul_comm _ (G.μ _),
          ← mul_assoc, ENNReal.inv_mul_cancel hμ0 hμT, one_mul]

omit [ProperSpace X] [GeodesicSpace X] in
/-- (ana-K-bounds) at `T = r²`, `Λ r² ≤ 1`: `∫ K_T(w,z) dμ(z) ≤ (1+2√A) r`. -/
lemma KT_row {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1) (w : X) :
    ∫⁻ z, G.KT A Λ δ (r ^ 2) w z ∂G.μ ≤ ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) := by
  refine (G.KT_lintegral hA hΛ hδ hLY (by positivity) w).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsΛ : Real.sqrt Λ * r ≤ 1 := by
    have : Real.sqrt (Λ * r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; exact hΛr
    rwa [Real.sqrt_mul hΛ, Real.sqrt_sq hr.le] at this
  rw [Real.sqrt_mul hA.le, Real.sqrt_sq hr.le]
  nlinarith [mul_le_mul_of_nonneg_right hsΛ hr.le]

/-- Paper, Lemma `ana-local-PI`: for `B = B(o,r)` with `Λ r² ≤ 1`, `f ∈ 𝓕_loc(U)`,
`U ⊇ \bar B(o,λr)`, `f ∈ L¹(B)`, `1 ≤ p < ∞`,
`∫_B |f - f_B|^p ≤ (C r)^p ∫_{λB} Γ(f)^{p/2}`, `C = 4(1+2√A)/m₀`. -/
theorem local_PI {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {o : X} {r : ℝ} (hr : 0 < r) (hΛr : Λ * r ^ 2 ≤ 1)
    {f : X → ℝ} (hfm : Measurable f) {U : Set X} (hU : IsOpen U) (hf : G.Floc U f)
    (hUB : closedBall o (lam A δ * r) ⊆ U) (hfB : IntegrableOn f (ball o r) G.μ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ p ∂G.μ ≤
      ENNReal.ofReal (4 * (1 + 2 * Real.sqrt A) / m0 A δ * r) ^ p *
        ∫⁻ z in ball o (lam A δ * r), ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ p ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  have hm0 := m0_pos A δ
  have hp0 : 0 < p := by linarith
  have hμ0 : G.μ (ball o r) ≠ 0 := (isOpen_ball.measure_pos G.μ (nonempty_ball.mpr hr)).ne'
  have hμT : G.μ (ball o r) ≠ ⊤ := (G.measure_ball_lt_top o r).ne
  set c := (G.μ (ball o r))⁻¹ * ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ∂G.μ with hc
  set k := ENNReal.ofReal (2 / m0 A δ) with hk
  set gG : X → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((ball o (lam A δ * r)).indicator (fun z => Real.sqrt (G.Γ f z)) z) with hgG
  have hgm : Measurable gG :=
    ENNReal.measurable_ofReal.comp ((G.Γ_measurable f).sqrt.indicator measurableSet_ball)
  have hKgm : Measurable (G.Kg A Λ δ o r f) :=
    ((G.KT_meas A Λ δ (r ^ 2)).mul (hgm.comp measurable_snd)).lintegral_prod_right'
  -- pointwise bound
  have hpt : ∀ᵐ x ∂G.μ.restrict (ball o r),
      ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ p ≤
        k ^ p * (2 ^ (p - 1) * (G.Kg A Λ δ o r f x ^ p + c ^ p)) := by
    filter_upwards [G.avg_bound hA hΛ hδ hLY hr hΛr hfm hU hf hUB hfB] with x hx
    have e : ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| =
        k * ENNReal.ofReal (m0 A δ / 2 * |f x - ⨍ y in ball o r, f y ∂G.μ|) := by
      rw [hk, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
        show 2 / m0 A δ * (m0 A δ / 2) = 1 by field_simp, one_mul]
    rw [e, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (hx.trans le_rfl) hp0.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp))
  -- the average term
  have hJ := lintegral_rpow_le_measure (μ := G.μ) (s := ball o r) hKgm.aemeasurable hp
  have hcμ : c ^ p * G.μ (ball o r) ≤ ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ^ p ∂G.μ := by
    have hpos : G.μ (ball o r) ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hμ0) hμT).ne'
    have hfin : G.μ (ball o r) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hμT
    rw [hc, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow]
    calc ((G.μ (ball o r)) ^ p)⁻¹ * (∫⁻ y in ball o r, G.Kg A Λ δ o r f y ∂G.μ) ^ p *
          G.μ (ball o r)
        ≤ ((G.μ (ball o r)) ^ p)⁻¹ * (G.μ (ball o r) ^ (p - 1) *
            ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ^ p ∂G.μ) * G.μ (ball o r) :=
          mul_le_mul' (mul_le_mul' le_rfl hJ) le_rfl
      _ = ((G.μ (ball o r)) ^ p)⁻¹ * (G.μ (ball o r) ^ (p - 1) * G.μ (ball o r)) *
            ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ^ p ∂G.μ := by ring
      _ = ∫⁻ y in ball o r, G.Kg A Λ δ o r f y ^ p ∂G.μ := by
          rw [show G.μ (ball o r) ^ (p - 1) * G.μ (ball o r) = G.μ (ball o r) ^ p by
            conv_rhs => rw [show p = (p - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg (x := G.μ (ball o r)) (p - 1) 1 (by linarith)
              zero_le_one, ENNReal.rpow_one],
            ENNReal.inv_mul_cancel hpos hfin, one_mul]
  -- Schur
  have hrow : ∀ x, ∫⁻ z, G.KT A Λ δ (r ^ 2) x z ∂G.μ ≤ ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) :=
    G.KT_row hA hΛ hδ hLY hr hΛr
  have hcol : ∀ z, ∫⁻ x, G.KT A Λ δ (r ^ 2) x z ∂G.μ ≤
      ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) := fun z => by
    simp_rw [G.KT_symm A Λ δ (r ^ 2) _ z]; exact hrow z
  have hS := schur (μ := G.μ) (G.KT_meas A Λ δ (r ^ 2)) hgm hrow hcol hp
  have hind : ∫⁻ z, gG z ^ p ∂G.μ =
      ∫⁻ z in ball o (lam A δ * r), ENNReal.ofReal (Real.sqrt (G.Γ f z)) ^ p ∂G.μ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball o (lam A δ * r)
    · simp [hgG, hz]
    · simp [hgG, hz, ENNReal.zero_rpow_of_pos hp0]
  -- assembly
  have hk2 : k ^ p * 2 ^ (p - 1) * 2 * ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) ^ p =
      ENNReal.ofReal (4 * (1 + 2 * Real.sqrt A) / m0 A δ * r) ^ p := by
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg (x := 2) (p - 1) 1 (by linarith) zero_le_one,
        ENNReal.rpow_one]
    rw [mul_assoc (k ^ p), h2, hk, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  calc ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂G.μ| ^ p ∂G.μ
      ≤ ∫⁻ x in ball o r, k ^ p * (2 ^ (p - 1) * (G.Kg A Λ δ o r f x ^ p + c ^ p)) ∂G.μ :=
        lintegral_mono_ae hpt
    _ = k ^ p * (2 ^ (p - 1) * (∫⁻ x in ball o r, G.Kg A Λ δ o r f x ^ p ∂G.μ +
          c ^ p * G.μ (ball o r))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
          lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ k ^ p * (2 ^ (p - 1) * (2 * ∫⁻ x in ball o r, G.Kg A Λ δ o r f x ^ p ∂G.μ)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [two_mul]; exact add_le_add le_rfl hcμ
    _ ≤ k ^ p * (2 ^ (p - 1) * (2 * ∫⁻ x, G.Kg A Λ δ o r f x ^ p ∂G.μ)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)))
    _ ≤ k ^ p * (2 ^ (p - 1) * (2 * (ENNReal.ofReal ((1 + 2 * Real.sqrt A) * r) ^ p *
          ∫⁻ z, gG z ^ p ∂G.μ))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hS))
    _ = _ := by rw [hind, ← hk2]; ring

end PoincareKernel

end LiYau
