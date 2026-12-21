/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.Mixture
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.OrientedIntervalProperties
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # One jump localization aux -/

@[expose] public section

/-!
# Absolute profile estimates for one-jump localization

Deterministic integration ingredients for pinned ZH-E6 §7.7–§7.8,
equations (20)–(23).
-/

open MeasureTheory Filter
open scoped Topology

namespace GaussianAnalysis.OneJumpLocalization

/-- The primitive is continuous and bounded by one half; ZH-E6 (20). -/
theorem theta_properties (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) :
    Continuous (theta φ ε) ∧ (∀ u, |theta φ ε u| ≤ 1 / 2) ∧
    (∀ u, HasDerivAt (theta φ ε) (φ.rescale ε u) u) := by
  obtain ⟨hs, he, hn, _, hi, hm⟩ := φ.rescale_properties_provider ε
  have hp := even_probability_primitive hs he hn hi hm
  exact ⟨hp.2.1.continuous, hp.2.2.2.2.1, hp.2.2.2.1⟩

/-- Translated reflected mollifiers retain their integral and positivity;
ZH-E6 (20)–(21). -/
theorem slope_profile_properties (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (a : ℝ) :
    Integrable (fun z => φ.rescale ε (a - z)) ∧
    (∫ z, φ.rescale ε (a - z)) = 1 ∧ (∀ z, 0 ≤ φ.rescale ε (a - z)) := by
  have hp := φ.rescale_properties_provider ε
  exact ⟨hp.2.2.2.2.1.comp_sub_left a,
    (integral_sub_left_eq_self (φ.rescale ε) volume a).trans hp.2.2.2.2.2,
    fun z => hp.2.2.1 _⟩

/-- Both loading profiles are continuous and bounded by one, independently
of the endpoint; ZH-E6 (20). -/
theorem profile_properties (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x : ℝ) (i : Fin 2) :
    Continuous (fun p : ℝ × ℝ => profile φ ε x i p.1 p.2) ∧
    (∀ t z, |profile φ ε x i t z| ≤ 1) := by
  have hp := theta_properties φ ε
  have hc : Continuous (fun p : ℝ × ℝ => theta φ ε (x + p.1 - p.2)) :=
    hp.1.comp ((continuous_const.add continuous_fst).sub continuous_snd)
  have hb (a b : ℝ) : |theta φ ε a - theta φ ε b| ≤ 1 := by
    calc
      _ ≤ |theta φ ε a| + |theta φ ε b| := abs_sub _ _
      _ ≤ 1 := by linarith only [hp.2.1 a, hp.2.1 b]
  by_cases hi : i = 0
  · constructor
    · simpa only [profile, ite_eq_left hi, Pi.sub_apply, Function.comp_def] using!
        hc.sub (hp.1.comp (continuous_const.sub continuous_snd))
    · intro t z
      simpa only [profile, ite_eq_left hi] using hb (x + t - z) (x - z)
  · constructor
    · simpa only [profile, ite_eq_right hi, Pi.sub_apply, Pi.neg_apply, Function.comp_def]
        using! hc.sub (hp.1.comp continuous_snd.neg)
    · intro t z
      simpa only [profile, ite_eq_right hi] using hb (x + t - z) (-z)

/-- A probability integral of a bounded profile is integrable and bounded;
ZH-E6 (21), before centering. -/
theorem profile_probability_bound (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x : ℝ) (i : Fin 2) (z : ℝ) :
    Integrable (fun s => profile φ ε x i s z) q ∧
    |∫ s, profile φ ε x i s z ∂q| ≤ 1 := by
  have hp := profile_properties φ ε x i
  have hm : AEStronglyMeasurable (fun s => profile φ ε x i s z) q :=
    (hp.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  refine ⟨Integrable.mono' (integrable_const (1 : ℝ)) hm
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hp.2 s z), ?_⟩
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using!
    norm_integral_le_of_norm_le_const (μ := q) (f := fun s => profile φ ε x i s z) (C := 1)
      (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hp.2 s z)

/-- The spatial profiles have total absolute masses at most two and one;
ZH-E6 (20). -/
theorem spatial_profile_properties (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (x t : ℝ) (i : Fin 2) :
    Continuous (spatialProfile φ ε x i t) ∧
    Integrable (spatialProfile φ ε x i t) ∧
    (∫ z, |spatialProfile φ ε x i t z|) ≤ (if i = 0 then 2 else 1) := by
  have hc := (φ.rescale_properties_provider ε).1.continuous
  have ha := slope_profile_properties φ ε (x + t)
  have hb := slope_profile_properties φ ε x
  change Continuous (fun z => spatialProfile φ ε x i t z) ∧
    Integrable (fun z => spatialProfile φ ε x i t z) ∧ _
  by_cases hi : i = 0
  · simp only [spatialProfile, ite_eq_left hi]
    refine ⟨(hc.comp (continuous_const.sub continuous_id)).sub
      (hc.comp (continuous_const.sub continuous_id)), ?_, ?_⟩
    · simpa only [Pi.sub_apply] using! ha.1.sub hb.1
    · apply (integral_mono (ha.1.sub hb.1).abs (ha.1.add hb.1) (fun z => ?_)).trans
        (show (∫ z, φ.rescale ε (x + t - z) + φ.rescale ε (x - z)) = 2 by
          rw [integral_add ha.1 hb.1, ha.2.1, hb.2.1]; norm_num).le
      simpa only [Pi.sub_apply, Pi.add_apply,
        abs_of_nonneg (ha.2.2 z), abs_of_nonneg (hb.2.2 z)] using!
        abs_sub (φ.rescale ε (x + t - z)) (φ.rescale ε (x - z))
  · simp only [spatialProfile, ite_eq_right hi]
    refine ⟨hc.comp (continuous_const.sub continuous_id), ha.1, ?_⟩
    simp only [abs_of_nonneg (ha.2.2 _), ha.2.1, le_refl]

/-- A bounded measurable factor can be paired absolutely with an integrable
spatial profile; ZH-E6 (20)–(21). -/
theorem absolute_profile_bound {f h : ℝ → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (hh : Integrable h)
    (hb : ∀ z, |f z| ≤ C) :
    Integrable (fun z => |f z * h z|) ∧
    (∫ z, |f z * h z|) ≤ C * ∫ z, |h z| := by
  have hi : Integrable (fun z => f z * h z) :=
    hh.bdd_mul hf (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hb z)
  refine ⟨hi.abs, ?_⟩
  calc
    _ ≤ ∫ z, C * |h z| := integral_mono hi.abs (hh.abs.const_mul C)
      (fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _))
    _ = _ := integral_const_mul _ _

/-- Centering preserves measurability and costs at most two in absolute
value; ZH-E6 (21). -/
theorem centered_profile_properties (φ : RealMollifier) (ε : {r : ℝ // 0 < r})
    (q : Measure ℝ) [IsProbabilityMeasure q] (x t : ℝ) (i : Fin 2) :
    (∀ z, Integrable (fun s => profile φ ε x i s z) q) ∧
    AEStronglyMeasurable (fun z => profile φ ε x i t z -
      ∫ s, profile φ ε x i s z ∂q) volume ∧
    (∀ z, |profile φ ε x i t z - ∫ s, profile φ ε x i s z ∂q| ≤ 2) := by
  have hp := profile_properties φ ε x i
  have hj : StronglyMeasurable (fun p : ℝ × ℝ => profile φ ε x i p.2 p.1) :=
    (hp.1.comp continuous_swap).stronglyMeasurable
  have hm : StronglyMeasurable (fun z => ∫ s, profile φ ε x i s z ∂q) :=
    hj.integral_prod_right
  refine ⟨fun z => (profile_probability_bound φ ε q x i z).1,
    (hp.1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.sub
    hm.aestronglyMeasurable, fun z => ?_⟩
  calc
    _ ≤ |profile φ ε x i t z| + |∫ s, profile φ ε x i s z ∂q| := abs_sub _ _
    _ ≤ 2 := by linarith only [hp.2 t z, (profile_probability_bound φ ε q x i z).2]

/-- The primitive has opposite half-mass limits; ZH-E6 §7.8, boundary
values in the centered-density cancellation. -/
theorem theta_limits (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) :
    Tendsto (theta φ ε) atTop (𝓝 (1 / 2)) ∧
    Tendsto (theta φ ε) atBot (𝓝 (-(1 / 2))) := by
  obtain ⟨hs, he, hn, _, hi, hm⟩ := φ.rescale_properties_provider ε
  have hp := even_probability_primitive hs he hn hi hm
  have habs : (fun u => φ.rescale ε |u|) = φ.rescale ε := by
    funext u
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, he]
  have hhalf : (∫ u in Set.Ioi 0, φ.rescale ε u) = 1 / 2 := by
    have hh := integral_comp_abs (f := φ.rescale ε)
    rw [habs, hm] at hh
    linarith only [hh]
  have ht : Tendsto (theta φ ε) atTop (𝓝 (1 / 2)) := by
    change Tendsto (fun d => ∫ u in 0..d, φ.rescale ε u) atTop (𝓝 (1 / 2))
    simpa only [hhalf, id_eq] using
      intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id
  refine ⟨ht, ?_⟩
  have hb := (ht.comp tendsto_neg_atBot_atTop).neg
  have ho (u : ℝ) : theta φ ε (-u) = -theta φ ε u := hp.2.2.1 u
  simpa only [Function.comp_def, ho, neg_neg] using! hb

/-- A bounded continuous family paired with a fixed integrable function is
jointly integrable; ZH-E6 §7.8, the signed-Fubini justification. -/
theorem integrable_bounded_pairing (q : Measure ℝ) [IsProbabilityMeasure q]
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hb : ∀ s z, |f s z| ≤ 1) {h : ℝ → ℝ} (hh : Integrable h) :
    Integrable (fun p : ℝ × ℝ => f p.1 p.2 * h p.2) (q.prod volume) := by
  apply Integrable.mono' ((integrable_const (1 : ℝ) (μ := q)).mul_prod hh.abs)
    (hf.aestronglyMeasurable.mul (hh.aestronglyMeasurable.comp_snd))
  filter_upwards [] with p
  simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.uncurry, abs_mul, one_mul] using!
    mul_le_mul_of_nonneg_right (hb p.1 p.2) (abs_nonneg (h p.2))

/-- Equal product boundary values make the off-diagonal derivative pairings
antisymmetric; ZH-E6 §7.8, symmetrization after (23). -/
theorem pairing_antisymmetric_of_boundary {f h : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hb : ∀ s z, |f s z| ≤ 1)
    (hhi : ∀ t, Integrable (h t))
    (hd : ∀ t z, HasDerivAt (f t) (-h t z) z) {a b : ℝ}
    (hbot : ∀ t, Tendsto (f t) atBot (𝓝 a))
    (htop : ∀ t, Tendsto (f t) atTop (𝓝 b)) (hab : b * b = a * a) :
    ∀ s t, Integrable (fun z => f s z * h t z) ∧
      (∫ z, f s z * h t z) = -(∫ z, f t z * h s z) := by
  have hi (s t : ℝ) : Integrable (fun z => f s z * h t z) :=
    (hhi t).bdd_mul
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb s z)
  intro s t
  refine ⟨hi s t, ?_⟩
  have hder (z : ℝ) : HasDerivAt (fun z => f s z * f t z)
      (-(f s z * h t z + f t z * h s z)) z := by
    convert (hd s z).mul (hd t z) using 1; ring
  have hint : (∫ z, -(f s z * h t z + f t z * h s z)) = 0 := by
    have hi' : Integrable (fun z => -(f s z * h t z + f t z * h s z)) := by
      simpa only [Pi.neg_apply, Pi.add_apply] using! ((hi s t).add (hi t s)).neg
    have hFTC := integral_of_hasDerivAt_of_tendsto hder hi'
      ((hbot s).mul (hbot t)) ((htop s).mul (htop t))
    simpa only [hab, sub_self] using hFTC
  rw [integral_neg, integral_add (hi s t) (hi t s)] at hint
  linarith only [hint]

/-- Symmetrization of a bounded family whose pairings are antisymmetric;
ZH-E6 §7.8, the double-integral cancellation in (23). -/
theorem centered_pairing_cancellation (q : Measure ℝ) [IsProbabilityMeasure q]
    {f h : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) (hb : ∀ s z, |f s z| ≤ 1)
    (hhi : ∀ t, Integrable (h t)) (hbound : ∀ t, (∫ z, |h t z|) ≤ 2)
    (hanti : ∀ s t, Integrable (fun z => f s z * h t z) ∧
      (∫ z, f s z * h t z) = -(∫ z, f t z * h s z)) :
    (∀ z, Integrable (fun s => f s z) q) ∧
    (∀ t, Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z)) ∧
    Integrable (fun t => ∫ z, (f t z - ∫ s, f s z ∂q) * h t z) q ∧
    (∫ t, (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) ∂q) = 0 := by
  let K : ℝ → ℝ → ℝ := fun s t => ∫ z, f s z * h t z
  have hfi (z : ℝ) : Integrable (fun s => f s z) q :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hb s z)
  have havg (t : ℝ) : Integrable (fun z => (∫ s, f s z ∂q) * h t z) := by
    have hi := (integrable_bounded_pairing q hf hb (hhi t)).integral_prod_right
    simpa only [← integral_mul_const] using! hi
  have hci (t : ℝ) : Integrable (fun z => (f t z - ∫ s, f s z ∂q) * h t z) := by
    simpa only [sub_mul, Pi.sub_apply] using! ((hanti t t).1.sub (havg t))
  have hKbound (s t : ℝ) : |K s t| ≤ 2 := by
    have ha := absolute_profile_bound
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (hhi t) (hb s)
    exact abs_integral_le_integral_abs.trans
      (ha.2.trans (by simpa only [one_mul] using hbound t))
  have hKm : StronglyMeasurable (Function.uncurry K) := by
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.2 * h p.1.2 p.2) :=
      (hf.comp (continuous_fst.fst.prodMk continuous_snd)).mul
        (hh.comp (continuous_fst.snd.prodMk continuous_snd))
    exact hc.stronglyMeasurable.integral_prod_right
  have hKi : Integrable (Function.uncurry K) (q.prod q) :=
    Integrable.mono' (integrable_const (2 : ℝ)) hKm.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        simpa only [Real.norm_eq_abs, Function.uncurry] using hKbound p.1 p.2)
  -- Signed Fubini moves only the centered average, after absolute domination.
  have hcenter (t : ℝ) :
      (∫ z, (f t z - ∫ s, f s z ∂q) * h t z) = -∫ s, K s t ∂q := by
    have hp := integrable_bounded_pairing q hf hb (hhi t)
    have hd : K t t = 0 := by linarith only [(hanti t t).2]
    calc
      _ = K t t - ∫ z, (∫ s, f s z ∂q) * h t z := by
        simp_rw [sub_mul]
        exact integral_sub (hanti t t).1 (havg t)
      _ = -∫ s, K s t ∂q := by
        rw [hd, zero_sub]
        congr 1
        simp_rw [← integral_mul_const]
        exact integral_integral_swap hp.swap
  have hz : (∫ t, ∫ s, K s t ∂q ∂q) = 0 := by
    have hswap := integral_integral_swap hKi
    have hneg : (∫ s, ∫ t, K s t ∂q ∂q) = -(∫ t, ∫ s, K s t ∂q ∂q) := by
      calc
        _ = ∫ s, ∫ t, -K t s ∂q ∂q := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => integral_congr_ae
            (Eventually.of_forall fun t => (hanti s t).2)
        _ = _ := by simp only [integral_neg]
    linarith only [hswap, hneg]
  refine ⟨hfi, hci, ?_, ?_⟩
  · simpa only [hcenter, Function.uncurry, Pi.neg_apply] using! hKi.integral_prod_right.neg
  · simp_rw [hcenter]
    rw [integral_neg, hz, neg_zero]

/-- Spatial interval indicators vary continuously in L², with the Brownian
increment distance; [BI-3.1], [BI-7.1]; ZH-E6 §7.6, construction preceding (19). -/
theorem continuous_orientedIntervalTest : Continuous orientedIntervalTest :=
  GaussianAnalysis.continuous_orientedIntervalTest

end GaussianAnalysis.OneJumpLocalization
