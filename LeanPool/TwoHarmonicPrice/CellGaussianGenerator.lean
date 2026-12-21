/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellBrownianShift

/-! # The generator limit on the actual, adapted Brownian step -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

private abbrev G : Measure ℝ :=
  gaussianReal 0 1

private theorem G_second : (∫ z : ℝ, z ^ 2 ∂G) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (measurable_id'.aemeasurable), integral_id_gaussianReal] at h
  simpa using h

private theorem G_first_integrable : Integrable (fun z : ℝ => z) G :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)

private theorem G_second_integrable : Integrable (fun z : ℝ => z ^ 2) G :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq

private theorem envelope_integrable (a c : ℝ) :
    Integrable (fun z : ℝ => (a + c * |z|) ^ 2) G := by
  have hZ : MemLp (fun z : ℝ => z) 2 G := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have h : MemLp (fun z : ℝ => a + c * |z|) 2 G :=
    (memLp_const a).add (by simpa only [Real.norm_eq_abs] using hZ.norm.const_mul c)
  exact h.integrable_sq

/-- The literal normalized quadratic part, after removing the centered linear Gaussian term.
-/
private def quadratic (f₂ : ℝ → ℂ) (m b h x z : ℝ) : ℂ :=
  (b * Real.sqrt h + Real.sqrt (2 * m) * z) ^ 2 •
    secondCoefficient f₂ x (displacement m b h z)

private theorem quadratic_bound {f₂ : ℝ → ℂ} {C : ℝ} (C0 : 0 ≤ C) (f₂b : ∀ x, ‖f₂ x‖ ≤ C)
    (m b x z : ℝ) {h : ℝ} (h1 : h ≤ 1) :
    ‖quadratic f₂ m b h x z‖ ≤ C * (|b| + Real.sqrt (2 * m) * |z|) ^ 2 := by
  let c := Real.sqrt (2 * m)
  have hroot : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  have hd : |b * Real.sqrt h + c * z| ≤ |b| + c * |z| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul b, abs_mul c, abs_of_nonneg (Real.sqrt_nonneg h),
      abs_of_nonneg (show 0 ≤ c from Real.sqrt_nonneg _)]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hroot (abs_nonneg b)) le_rfl
  have hs := sq_le_sq' (by have := abs_le.mp hd; exact this.1) (le_abs_self _ |>.trans hd)
  rw [quadratic, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm C]
  exact
    (mul_le_mul_of_nonneg_left (secondCoefficient_bound C0 f₂b x _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hs C0)

private theorem normalizedTaylor {f f₁ f₂ : ℝ → ℂ} (m b : ℝ) (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (f₂c : Continuous f₂) {h : ℝ} (hp : 0 < h) (x z : ℝ) :
    h⁻¹ • (f (x + displacement m b h z) - f x) =
      ((h⁻¹ * (Real.sqrt (2 * m) * Real.sqrt h)) * z) • f₁ x +
        (b • f₁ x + quadratic f₂ m b h x z) := by
  rw [cellTaylor hf hf₁ f₂c, smul_add, smul_smul, smul_smul]
  have hl : h⁻¹ * displacement m b h z = (h⁻¹ * (Real.sqrt (2 * m) * Real.sqrt h)) * z + b := by
    unfold displacement
    field_simp
    ring
  have hq : h⁻¹ * displacement m b h z ^ 2 = (b * Real.sqrt h + Real.sqrt (2 * m) * z) ^ 2 := by
    have split :
      displacement m b h z = Real.sqrt h * (b * Real.sqrt h + Real.sqrt (2 * m) * z) := by
      unfold displacement
      rw [show b * h = b * (Real.sqrt h * Real.sqrt h) by rw [Real.mul_self_sqrt hp.le]]
      ring
    rw [split, mul_pow, Real.sq_sqrt hp.le, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [hl, hq, add_smul, quadratic]
  abel

/-- Functional generator limit on the original path, with an arbitrary
bounded nonnegative weight measurable in that same path's past. -/
theorem nativeCellWeightedGenerator {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) {m b y : ℝ} (hm : 0 ≤ m) (s : ℝ≥0) {a : Ω → ℝ}
    (am : @Measurable Ω ℝ (past W s) _ a) (alo : ∀ ω, 0 ≤ a ω) (ahi : ∀ ω, a ω ≤ 1)
    {f f₁ f₂ : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (f₂c : Continuous f₂) {F C : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C)
    (f₂b : ∀ x, ‖f₂ x‖ ≤ C) :
    Tendsto
      (fun h : ℝ =>
        ∫ ω,
          a ω •
            (h⁻¹ •
              (f (position W m b y ((s : ℝ) + h) ω) - f (position W m b y (s : ℝ) ω))) ∂P)
      (𝓝[>] 0)
      (𝓝
        (∫ ω,
          a ω •
            (b • f₁ (position W m b y (s : ℝ) ω) +
              m • f₂ (position W m b y (s : ℝ) ω)) ∂P)) := by
  let X := position W m b y (s : ℝ)
  let bound (z : ℝ) := C * (|b| + Real.sqrt (2 * m) * |z|) ^ 2
  let R (h : ℝ) (x z : ℝ) := quadratic f₂ m b h x z
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have f₁c : Continuous f₁ := continuous_iff_continuousAt.mpr fun x => (hf₁ x).continuousAt
  have Rc : Continuous (fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2) := by
    have hc := continuous_secondCoefficient f₂c C0 f₂b
    unfold R quadratic displacement
    exact
      (by fun_prop :
            Continuous
              (fun p : ℝ × ℝ × ℝ => (b * Real.sqrt p.1 + Real.sqrt (2 * m) * p.2.2) ^ 2)).smul
        (hc.comp
          (by fun_prop :
            Continuous
              (fun p : ℝ × ℝ × ℝ =>
                (p.2.1, b * p.1 + Real.sqrt (2 * m) * Real.sqrt p.1 * p.2.2))))
  have Rm (h x : ℝ) : Measurable (fun z => R h x z) :=
    Rc.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hbI : Integrable bound G := (envelope_integrable |b| (Real.sqrt (2 * m))).const_mul C
  have hX : Measurable X := (measurable_past_position le_rfl m b y).mono (past_le Wm s) le_rfl
  have ha : Measurable a := am.mono (past_le Wm s) le_rfl
  have sqrtmSq := Real.sq_sqrt (show 0 ≤ 2 * m by positivity)
  have norm_a (ω : Ω) : ‖a ω‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (alo ω)] using ahi ω
  have withBound {u : Ω → ℂ} (um : Measurable u) {K : ℝ} (K0 : 0 ≤ K) (uk : ∀ ω, ‖u ω‖ ≤ K) :
    Integrable (fun ω => a ω • u ω) P := by
    refine
      (integrable_const K).mono' (ha.smul um).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
    rw [norm_smul]
    exact
      (mul_le_mul_of_nonneg_left (uk ω) (norm_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_right (norm_a ω) K0)
  have linear (x : ℝ) (h : ℝ) :
    (∫ z, ((h⁻¹ * (Real.sqrt (2 * m) * Real.sqrt h)) * z) • f₁ x ∂G) = 0 := by
    rw [integral_smul_const, integral_const_mul, integral_id_gaussianReal, mul_zero,
      zero_smul]
  have step (h : ℝ) (hp : 0 < h) (hs : h ≤ 1) :
    (∫ ω, a ω • (h⁻¹ • (f (position W m b y ((s : ℝ) + h) ω) - f (X ω))) ∂P) =
      ∫ ω, a ω • (b • f₁ (X ω) + ∫ z, R h (X ω) z ∂G) ∂P := by
    let T := position W m b y ((s : ℝ) + h)
    have Tm : Measurable T := measurable_const.add (measurable_const.mul (Wm _))
    have ip : Integrable (fun ω => a ω • f (T ω)) P :=
      withBound (fc.measurable.comp Tm) F0 (fun ω => fb (T ω))
    have ix : Integrable (fun ω => a ω • f (X ω)) P :=
      withBound (fc.measurable.comp hX) F0 (fun ω => fb (X ω))
    have hmW :=
      nativeCellWeightedGaussian B Wm m b y s h.toNNReal
        (by exact_mod_cast Real.toNNReal_pos.mpr hp) am alo ahi fc F0 fb
    rw [Real.coe_toNNReal h hp.le] at hmW
    have slopeForm (ω : Ω) :
      a ω • (h⁻¹ • (f (T ω) - f (X ω))) = h⁻¹ • (a ω • f (T ω) - a ω • f (X ω)) := by
      rw [smul_comm (a ω) h⁻¹, smul_sub]
    have ir : Integrable (fun ω => ∫ z, a ω • f (X ω + displacement m b h z) ∂G) P := by
      have meas : Measurable (fun p : Ω × ℝ => a p.1 • f (X p.1 + displacement m b h p.2)) := by
        unfold displacement
        exact
          (ha.comp measurable_fst).smul
            (fc.measurable.comp
              ((hX.comp measurable_fst).add
                (measurable_const.add (measurable_const.mul measurable_snd))))
      refine
        (integrable_const F).mono'
          meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := G) (C := F)
          (Eventually.of_forall fun z => by
            rw [norm_smul]
            exact
              (mul_le_mul_of_nonneg_left (fb _) (norm_nonneg _)).trans
                (by simpa using mul_le_mul_of_nonneg_right (norm_a ω) F0))
    simp_rw [show position W m b y ((s : ℝ) + h) = T from rfl, slopeForm]
    rw [integral_smul, integral_sub ip ix, hmW, ← integral_sub ir ix, ← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change
      h⁻¹ • ((∫ z, a ω • f (X ω + displacement m b h z) ∂G) - a ω • f (X ω)) =
        a ω • (b • f₁ (X ω) + ∫ z, R h (X ω) z ∂G)
    rw [integral_smul, ← smul_sub, smul_comm h⁻¹ (a ω)]
    congr 1
    have aux (x : ℝ) : Integrable (fun z => f (x + displacement m b h z)) G :=
      (integrable_const F).mono' (by unfold displacement; fun_prop)
        (Eventually.of_forall fun z => fb _)
    rw [← show (∫ _ : ℝ, f (X ω) ∂G) = f (X ω) by simp, ←
      integral_sub (aux (X ω)) (integrable_const _), ← integral_smul]
    simp_rw [normalizedTaylor m b hf hf₁ f₂c hp]
    have Ri : Integrable (fun z => R h (X ω) z) G :=
      hbI.mono' (Rm h (X ω)).aestronglyMeasurable
        (Eventually.of_forall fun z => quadratic_bound C0 f₂b m b (X ω) z hs)
    have Li :
      Integrable (fun z : ℝ => ((h⁻¹ * (Real.sqrt (2 * m) * Real.sqrt h)) * z) • f₁ (X ω))
        G :=
      (G_first_integrable.const_mul _).smul_const _
    have iConst : Integrable (fun _ : ℝ => b • f₁ (X ω)) G := integrable_const _
    have iSum : Integrable (fun z : ℝ => b • f₁ (X ω) + R h (X ω) z) G := iConst.add Ri
    change
      (∫ z : ℝ,
          ((h⁻¹ * (Real.sqrt (2 * m) * Real.sqrt h)) * z) • f₁ (X ω) +
            (b • f₁ (X ω) + R h (X ω) z) ∂G) =
        _
    rw [integral_add Li iSum, linear, integral_add iConst Ri]
    simp
  have small : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with h hh hs
    exact ⟨hh, hs.le⟩
  refine Tendsto.congr' (small.mono fun h hh => (step h hh.1 hh.2).symm) ?_
  have average_limit (x : ℝ) :
    Tendsto (fun h => ∫ z, R h x z ∂G) (𝓝[>] (0 : ℝ)) (𝓝 (m • f₂ x)) := by
    have dct :=
      tendsto_integral_filter_of_dominated_convergence (μ := G) bound (F := fun h z =>
        R h x z) (f := fun z => (m * z ^ 2) • f₂ x)
        (Eventually.of_forall fun h => (Rm h x).aestronglyMeasurable)
        (small.mono fun h hh =>
          Eventually.of_forall fun z => quadratic_bound C0 f₂b m b x z hh.2)
        hbI (Eventually.of_forall fun z => ?_)
    · simpa only [integral_smul_const, integral_const_mul, G_second, mul_one] using dct
    · have lim : Tendsto (fun h => R h x z) (𝓝[>] (0 : ℝ)) (𝓝 (R 0 x z)) :=
        ((Rc.comp (by fun_prop : Continuous (fun h : ℝ => (h, x, z)))).continuousAt (x :=
              0)).tendsto.mono_left
          nhdsWithin_le_nhds
      have base : R 0 x z = (m * z ^ 2) • f₂ x := by
        simp only [R, quadratic, displacement, Real.sqrt_zero, mul_zero, zero_add, add_zero,
          zero_mul, secondCoefficient_zero, smul_smul, mul_pow, sqrtmSq]
        congr 1
        ring
      simpa only [Function.comp_def, base] using lim
  have f₁Bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖f₁ x‖ ≤ K := by
    refine ⟨F + F + C, by positivity, fun x => ?_⟩
    have ht := cellTaylor hf hf₁ f₂c x 1
    simp only [one_pow, one_smul] at ht
    rw [← sub_eq_of_eq_add ht]
    exact
      (norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (fb _) (fb _)))
          (secondCoefficient_bound C0 f₂b _ _))
  obtain ⟨K, K0, hK⟩ := f₁Bound
  apply
    tendsto_integral_filter_of_dominated_convergence (μ := P) (bound := fun _ =>
      |b| * K + ∫ z, bound z ∂G)
  · refine Eventually.of_forall fun h => ?_
    have joint : Measurable (fun p : Ω × ℝ => R h (X p.1) p.2) :=
      Rc.measurable.comp
        (measurable_const.prodMk ((hX.comp measurable_fst).prodMk measurable_snd))
    have average : Measurable (fun ω => ∫ z, R h (X ω) z ∂G) :=
      (joint.stronglyMeasurable.integral_prod_right' (ν := G)).measurable
    exact (ha.smul (((f₁c.measurable.comp hX).const_smul b).add average)).aestronglyMeasurable
  · refine small.mono fun h hh => Eventually.of_forall fun ω => ?_
    rw [norm_smul]
    calc
      _ ≤ ‖b • f₁ (X ω) + ∫ z, R h (X ω) z ∂G‖ := by
        simpa using
          mul_le_mul_of_nonneg_right (norm_a ω)
            (norm_nonneg (b • f₁ (X ω) + ∫ z, R h (X ω) z ∂G))
      _ ≤ _ :=
        (norm_add_le _ _).trans
          (add_le_add (by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact hK _)
            (norm_integral_le_of_norm_le hbI
              (Eventually.of_forall fun z => quadratic_bound C0 f₂b m b (X ω) z hh.2)))
  · exact integrable_const _
  · exact
      Eventually.of_forall fun ω =>
        ((tendsto_const_nhds.add (average_limit (X ω))).const_smul (a ω))

end C201.AppendixB.CellKilling
