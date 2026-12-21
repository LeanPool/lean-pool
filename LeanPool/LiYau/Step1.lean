/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanPool.LiYau.WeightedLocal

/-!
# Lemma `weighted-heat-Poincare`, Step 1

* `GradientKernel.hasDerivAt_int`: `∂ₛ ∫ p_s(x,·) h = ∫ ∂ₛp_s(x,·) h` for bounded measurable `h`
  with compact support (dominated differentiation; continuity of `∂ₛp`);
* `WKernel`: adds `wc_Fd` (bounded compactly supported elements of `𝓕_loc` lie in `𝓕`);
* `WKernel.test_W` (theorem): the test functions `h_ℓ = χ_ℓ |f-a|/W` of Step 1 lie in `𝓕`, with
  the bound on `√Γ(h_ℓ)` from the product, truncation and chain rules of `EnergyStructure` and
  Lemma `Lipschitz-calculus`(a);
* `step1_cut`: the inequality of Step 1 for a fixed cutoff `χ_ℓ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

/-- Differentiation under the integral sign for bounded measurable `h` with compact support. -/
theorem hasDerivAt_int {h : X → ℝ} (hm : Measurable h) {Mh : ℝ} (hb : ∀ z, |h z| ≤ Mh)
    (hc : HasCompactSupport h) (x : X) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => G.p' t x z * h z) G.μ ∧
    HasDerivAt (fun s => ∫ z, G.p s x z * h z ∂G.μ) (∫ z, G.p' t x z * h z ∂G.μ) t := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hK : IsCompact (tsupport h) := hc
  have hS : IsCompact (Icc (t / 2) (3 * t / 2) ×ˢ ({x} ×ˢ tsupport h)) :=
    isCompact_Icc.prod (isCompact_singleton.prod hK)
  have hcont : ContinuousOn (fun q : ℝ × X × X => G.p' q.1 q.2.1 q.2.2)
      (Icc (t / 2) (3 * t / 2) ×ˢ ({x} ×ˢ tsupport h)) :=
    G.cont'.mono (prod_mono (fun s hs => mem_Ioi.mpr (by linarith [hs.1])) (subset_univ _))
  obtain ⟨Cp, hCp⟩ := hS.exists_bound_of_continuousOn hcont
  have hzero : ∀ z, z ∉ tsupport h → h z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hhint : Integrable h G.μ := by
    have h1 : IntegrableOn h (tsupport h) G.μ :=
      (integrableOn_const (C := Mh) hK.measure_lt_top.ne).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
    exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport h)).mp h1
  have hbd : ∀ᵐ z ∂G.μ, ‖h z‖ ≤ Mh := Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact hb z
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun z => Cp * |h z|)
    (F := fun s z => G.p s x z * h z) (F' := fun s z => G.p' s x z * h z)
    (Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 3 * t / 2)) ?_
    ((G.integrable t ht x).mul_bdd hm.aestronglyMeasurable hbd)
    (show Measurable fun z => G.p' t x z * h z from
      (G.p'_cont ht x).measurable.mul hm).aestronglyMeasurable ?_ (hhint.abs.const_mul Cp) ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (show Measurable fun z => G.p s x z * h z from
      (G.p_cont hs x).measurable.mul hm).aestronglyMeasurable
  · refine Eventually.of_forall fun z s hs => ?_
    by_cases hz : z ∈ tsupport h
    · rw [norm_mul, Real.norm_eq_abs (h z)]
      exact mul_le_mul_of_nonneg_right
        (hCp (s, x, z) ⟨Ioo_subset_Icc_self hs, mem_singleton x, hz⟩) (abs_nonneg _)
    · rw [hzero z hz]; simp
  · refine Eventually.of_forall fun z s hs => ?_
    exact (G.hasDerivAt s (by linarith [hs.1]) x z).mul_const (h z)

end GradientKernel

/-- `ofReal (∫ |g|) ≤ ∫⁻ ofReal |g|` (both for integrable and non-integrable `g`). -/
theorem ofReal_integral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ENNReal.ofReal (∫ z, |g z| ∂μ) ≤ ∫⁻ z, ENNReal.ofReal |g z| ∂μ := by
  by_cases hg : Integrable (fun z => |g z|) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun z => abs_nonneg _)]
  · rw [integral_undef hg, ENNReal.ofReal_zero]; exact bot_le

/-- The inputs of Section 4 with the test functions of Lemma `weighted-heat-Poincare`. -/
structure WKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends BKernel X where

  /-- A bounded element of `𝓕_loc` with compact support belongs to `𝓕` (regularity of the
  form, [FOT, §3.2]). -/
  wc_Fd : ∀ u : X → ℝ, Floc univ u → (∃ M, ∀ z, |u z| ≤ M) → HasCompactSupport u → Fd u

/-- Pointwise algebra of Step 1 of Lemma `weighted-heat-Poincare`. -/
lemma pt_testW {c W gz sf sg sw sχ sφ sh s ℓ : ℝ} (hc0 : 0 ≤ c) (hW : 1 ≤ W) (hgz : 0 ≤ gz)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hsg : sg ≤ sf) (hsw : sw ≤ 1 / (s * W ^ 2)) (hsχ : sχ ≤ 1 / ℓ)
    (hsφ : sφ ≤ c * sw + W⁻¹ * sχ) (hsh : sh ≤ c * W⁻¹ * sg + gz * sφ) :
    sh ≤ c * sf / W + c * gz / (s * W ^ 2) + gz / (ℓ * W) := by
  have hW0 : 0 < W := by linarith
  have e1 : c * W⁻¹ * sg ≤ c * W⁻¹ * sf := mul_le_mul_of_nonneg_left hsg (by positivity)
  have e2 : sφ ≤ c * (1 / (s * W ^ 2)) + W⁻¹ * (1 / ℓ) := by
    have := mul_le_mul_of_nonneg_left hsw hc0
    have := mul_le_mul_of_nonneg_left hsχ (inv_nonneg.2 hW0.le)
    linarith
  have e3 : gz * sφ ≤ gz * (c * (1 / (s * W ^ 2)) + W⁻¹ * (1 / ℓ)) :=
    mul_le_mul_of_nonneg_left e2 hgz
  have e4 : c * W⁻¹ * sf + gz * (c * (1 / (s * W ^ 2)) + W⁻¹ * (1 / ℓ)) =
      c * sf / W + c * gz / (s * W ^ 2) + gz / (ℓ * W) := by
    field_simp; ring
  linarith

namespace WKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X] (G : WKernel X)

/-- Step 1 of Lemma `weighted-heat-Poincare`: for bounded `f ∈ 𝓕_loc`, `a ∈ ℝ`, `t > 0`,
the function `h = χ_ℓ |f - a|/W`, `W = 1 + d(x,·)/√t`, belongs to `𝓕` and
`√Γ(h) ≤ χ_ℓ √Γ(f)/W + χ_ℓ|f-a|/(√t W²) + |f-a|/(ℓW)`. Proof: product rule for
`(χ_ℓ W⁻¹)·|f-a|` and for `χ_ℓ · W⁻¹`, truncation rule, chain rule for `W⁻¹ = Φ(d(x,·))`,
`Φ(r) = (1 + r/√t)⁻¹`, and Lemma `Lipschitz-calculus`(a) for `d(x,·)` and `χ_ℓ`. -/
theorem test_W (f : X → ℝ) (hf : G.Floc univ f) (hb : ∃ M, ∀ z, |f z| ≤ M) (a : ℝ) (x : X)
    (t ℓ : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    G.Fd (fun z => cutoff x ℓ ℓ z * (|f z - a| / (1 + dist x z / Real.sqrt t))) ∧
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => cutoff x ℓ ℓ z *
        (|f z - a| / (1 + dist x z / Real.sqrt t))) z) ≤
      cutoff x ℓ ℓ z * Real.sqrt (G.Γ f z) / (1 + dist x z / Real.sqrt t) +
      cutoff x ℓ ℓ z * |f z - a| / (Real.sqrt t * (1 + dist x z / Real.sqrt t) ^ 2) +
      |f z - a| / (ℓ * (1 + dist x z / Real.sqrt t)) := by
  obtain ⟨M, hM⟩ := hb
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hW : ∀ z, 1 ≤ 1 + dist x z / Real.sqrt t := fun z => by
    have := div_nonneg (dist_nonneg (x := x) (y := z)) hs.le; linarith
  have heq : (fun z => cutoff x ℓ ℓ z * (|f z - a| / (1 + dist x z / Real.sqrt t))) =
      fun z => (cutoff x ℓ ℓ z * (1 + dist x z / Real.sqrt t)⁻¹) * |f z - a| := by
    funext z; rw [div_eq_mul_inv]; ring
  have hcs : HasCompactSupport
      (fun z => cutoff x ℓ ℓ z * (|f z - a| / (1 + dist x z / Real.sqrt t))) :=
    (hasCompactSupport_cutoff (o := x) hℓ hℓ).mul_right
  rw [heq] at hcs ⊢
  -- the distance function
  have hdl := G.lipschitz isOpen_univ (LipschitzWith.dist_right x).lipschitzOnWith
  rw [Measure.restrict_univ] at hdl
  -- the cutoff
  have hχl := G.lipschitz isOpen_univ (cutoff_lip (o := x) (r := ℓ) hℓ).lipschitzOnWith
  rw [Measure.restrict_univ] at hχl
  -- `W⁻¹` by the chain rule
  have hne : ∀ r ∈ Ioi (-Real.sqrt t), 1 + r / Real.sqrt t ≠ 0 := fun r hr => by
    have : -1 < r / Real.sqrt t := by
      rw [lt_div_iff₀ hs]; have := mem_Ioi.mp hr; linarith
    linarith
  have hder : ∀ r ∈ Ioi (-Real.sqrt t), HasDerivAt (fun r : ℝ => (1 + r / Real.sqrt t)⁻¹)
      (-(1 / Real.sqrt t) / (1 + r / Real.sqrt t) ^ 2) r := fun r hr => by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r / Real.sqrt t) (1 / Real.sqrt t) r :=
      ((hasDerivAt_id' r).div_const (Real.sqrt t)).const_add 1
    exact h1.fun_inv (hne r hr)
  have hcont : ContinuousOn (fun r : ℝ => -(1 / Real.sqrt t) / (1 + r / Real.sqrt t) ^ 2)
      (Ioi (-Real.sqrt t)) := by
    refine ContinuousOn.div continuousOn_const ?_ fun r hr => by
      change (1 + r / Real.sqrt t) ^ 2 ≠ 0; exact pow_ne_zero 2 (hne r hr)
    exact ((continuousOn_const.add (continuousOn_id.div_const _)).pow 2)
  have hdin : ∀ z, (fun z => dist x z) z ∈ Ioi (-Real.sqrt t) := fun z => by
    change -Real.sqrt t < dist x z; linarith [dist_nonneg (x := x) (y := z)]
  have hdc : Continuous (fun z => dist x z) := continuous_const.dist continuous_id
  obtain ⟨hwF, hwΓ⟩ := G.wc_chain (fun r => (1 + r / Real.sqrt t)⁻¹)
    (fun r => -(1 / Real.sqrt t) / (1 + r / Real.sqrt t) ^ 2) (Ioi (-Real.sqrt t))
    (fun z => dist x z) isOpen_Ioi hdin hder hcont hdc hdl.1
  have hwb : ∀ z, 0 < (1 + dist x z / Real.sqrt t)⁻¹ ∧ (1 + dist x z / Real.sqrt t)⁻¹ ≤ 1 :=
    fun z => ⟨inv_pos.2 (by linarith [hW z]), inv_le_one_of_one_le₀ (hW z)⟩
  -- the truncation
  obtain ⟨hgF, hgΓ⟩ := G.wc_abs f a hf
  -- the products
  obtain ⟨hφF, hφΓ⟩ := G.wc_mul (cutoff x ℓ ℓ) (fun z => (1 + dist x z / Real.sqrt t)⁻¹) hχl.1
    hwF ⟨1, fun z => by rw [abs_of_nonneg (cutoff_mem hℓ z).1]; exact (cutoff_mem hℓ z).2⟩
    ⟨1, fun z => by rw [abs_of_pos (hwb z).1]; exact (hwb z).2⟩
  have hgb : ∀ z, |(fun z => |f z - a|) z| ≤ M + |a| := fun z => by
    change |(|f z - a|)| ≤ M + |a|
    rw [abs_abs]; linarith [abs_sub (f z) a, hM z]
  obtain ⟨hhF, hhΓ⟩ := G.wc_mul (fun z => cutoff x ℓ ℓ z * (1 + dist x z / Real.sqrt t)⁻¹)
    (fun z => |f z - a|) hφF hgF
    ⟨1, fun z => by
      rw [abs_mul, abs_of_nonneg (cutoff_mem hℓ z).1, abs_of_pos (hwb z).1]
      exact (mul_le_of_le_one_left (hwb z).1.le (cutoff_mem hℓ z).2).trans (hwb z).2⟩ ⟨M + |a|, hgb⟩
  refine ⟨G.wc_Fd _ hhF ⟨1 * (M + |a|), fun z => ?_⟩ hcs, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_mem hℓ z).1, abs_of_pos (hwb z).1, abs_abs]
    have h1 : cutoff x ℓ ℓ z * (1 + dist x z / Real.sqrt t)⁻¹ ≤ 1 :=
      (mul_le_of_le_one_left (hwb z).1.le (cutoff_mem hℓ z).2).trans (hwb z).2
    have h2 : |f z - a| ≤ M + |a| := by linarith [abs_sub (f z) a, hM z]
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  filter_upwards [hdl.2, hχl.2, hwΓ, hgΓ, hφΓ, hhΓ] with z hd1 hχ1 hw1 hg1 hφ1 hh1
  have hc := cutoff_mem (o := x) (r := ℓ) hℓ z
  have hWz := hW z
  have hW0 : 0 < 1 + dist x z / Real.sqrt t := by linarith
  have hsw : Real.sqrt (G.Γ (fun z => (1 + dist x z / Real.sqrt t)⁻¹) z) ≤
      1 / (Real.sqrt t * (1 + dist x z / Real.sqrt t) ^ 2) := by
    rw [show 1 / (Real.sqrt t * (1 + dist x z / Real.sqrt t) ^ 2) =
      Real.sqrt ((1 / (Real.sqrt t * (1 + dist x z / Real.sqrt t) ^ 2)) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hd1' : G.Γ (fun z => dist x z) z ≤ 1 := by simpa using hd1
    calc G.Γ (fun z => (1 + dist x z / Real.sqrt t)⁻¹) z
        ≤ (-(1 / Real.sqrt t) / (1 + dist x z / Real.sqrt t) ^ 2) ^ 2 *
            G.Γ (fun z => dist x z) z := hw1
      _ ≤ (-(1 / Real.sqrt t) / (1 + dist x z / Real.sqrt t) ^ 2) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hd1' (sq_nonneg _)
      _ = (1 / (Real.sqrt t * (1 + dist x z / Real.sqrt t) ^ 2)) ^ 2 := by
          rw [mul_one, neg_div, neg_sq, div_div]
  have hsχ : Real.sqrt (G.Γ (cutoff x ℓ ℓ) z) ≤ 1 / ℓ := by
    rw [Real.coe_toNNReal _ (by positivity)] at hχ1
    calc Real.sqrt (G.Γ (cutoff x ℓ ℓ) z) ≤ Real.sqrt ((1 / ℓ) ^ 2) := Real.sqrt_le_sqrt hχ1
      _ = 1 / ℓ := Real.sqrt_sq (by positivity)
  have hsg : Real.sqrt (G.Γ (fun z => |f z - a|) z) ≤ Real.sqrt (G.Γ f z) := Real.sqrt_le_sqrt hg1
  rw [abs_of_nonneg hc.1, abs_of_pos (hwb z).1] at hφ1
  rw [abs_mul, abs_of_nonneg hc.1, abs_of_pos (hwb z).1] at hh1
  have hh1' := hh1
  simp only [abs_abs] at hh1'
  exact pt_testW hc.1 hWz (abs_nonneg _) hs hℓ hsg hsw hsχ hφ1 hh1'

end WKernel

/-- Pointwise form of the drift inequality tested against `h = χ φ / w`. -/
lemma pt_drift {w χ φ ρ q C0 δ t : ℝ} (hδ : 0 < δ) (hw : 1 ≤ w) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ)
    (hdrift : (w ^ 2 / (16 * δ) - C0) * ρ ≤ t * q) :
    1 / (16 * δ) * (χ * w * φ * ρ) ≤ t * (q * (χ * (φ / w))) + C0 * (ρ * (χ * (φ / w))) := by
  have hw0 : 0 < w := by linarith
  have hh : 0 ≤ χ * (φ / w) := mul_nonneg hχ (div_nonneg hφ hw0.le)
  have k := mul_le_mul_of_nonneg_right hdrift hh
  have e : 1 / (16 * δ) * (χ * w * φ * ρ) =
      (w ^ 2 / (16 * δ) - C0) * ρ * (χ * (φ / w)) + C0 * (ρ * (χ * (φ / w))) := by
    field_simp; ring
  rw [e]
  have e2 : t * q * (χ * (φ / w)) = t * (q * (χ * (φ / w))) := by ring
  linarith

/-- Pointwise form of the score part: `t |Γ(ρ,h)| ≤ √C √t ρ √Γf + √C φρ/w + √C √t/ℓ φρ`. -/
lemma pt_score {t ρ L gf gh χ φ w Cs ℓ b : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (_hL0 : 0 ≤ L)
    (hCs : 0 ≤ Cs) (hw : 1 ≤ w) (_hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hφ : 0 ≤ φ) (hgf : 0 ≤ gf)
    (hgh : 0 ≤ gh) (hℓ : 0 < ℓ)
    (hb : |b| ≤ ρ * Real.sqrt L * gh) (hL : t * L ≤ Cs * w ^ 2)
    (hh : gh ≤ χ * gf / w + χ * φ / (Real.sqrt t * w ^ 2) + φ / (ℓ * w)) :
    |t * b| ≤ Real.sqrt Cs * Real.sqrt t * (ρ * gf) + Real.sqrt Cs * (φ * ρ / w) +
      Real.sqrt Cs * Real.sqrt t / ℓ * (φ * ρ) := by
  have hw0 : 0 < w := by linarith
  have hS : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hSS : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hsC := Real.sqrt_nonneg Cs
  have hq := Real.sqrt_nonneg L
  have h1 : Real.sqrt t * Real.sqrt L ≤ Real.sqrt Cs * w := by
    have := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_mul ht.le, Real.sqrt_mul hCs, Real.sqrt_sq hw0.le] at this
  have h3 : w * gh ≤ gf + φ / (Real.sqrt t * w) + φ / ℓ := by
    have k := mul_le_mul_of_nonneg_left hh hw0.le
    have e : w * (χ * gf / w + χ * φ / (Real.sqrt t * w ^ 2) + φ / (ℓ * w)) =
        χ * gf + χ * (φ / (Real.sqrt t * w)) + φ / ℓ := by
      field_simp
    rw [e] at k
    have k1 : χ * gf ≤ gf := by nlinarith
    have hpos : 0 ≤ φ / (Real.sqrt t * w) := div_nonneg hφ (by positivity)
    have k2 : χ * (φ / (Real.sqrt t * w)) ≤ φ / (Real.sqrt t * w) := by nlinarith
    linarith
  have h2 : |t * b| ≤ t * (ρ * Real.sqrt L * gh) := by
    rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hb ht.le
  have h4 : t * (ρ * Real.sqrt L * gh) ≤ Real.sqrt t * ρ * Real.sqrt Cs * (w * gh) := by
    have e : t * (ρ * Real.sqrt L * gh) = Real.sqrt t * ρ * gh * (Real.sqrt t * Real.sqrt L) := by
      rw [show t * (ρ * Real.sqrt L * gh) = (Real.sqrt t * Real.sqrt t) * (ρ * Real.sqrt L * gh)
        by rw [hSS]]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt t * ρ * gh)
    nlinarith
  have h5 : Real.sqrt t * ρ * Real.sqrt Cs * (w * gh) ≤
      Real.sqrt t * ρ * Real.sqrt Cs * (gf + φ / (Real.sqrt t * w) + φ / ℓ) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e6 : Real.sqrt t * ρ * Real.sqrt Cs * (gf + φ / (Real.sqrt t * w) + φ / ℓ) =
      Real.sqrt Cs * Real.sqrt t * (ρ * gf) + Real.sqrt Cs * (φ * ρ / w) +
      Real.sqrt Cs * Real.sqrt t / ℓ * (φ * ρ) := by
    field_simp
  linarith

lemma Csc_nonneg {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    0 ≤ BKernel.Csc A δ θ := by
  unfold BKernel.Csc
  have ha0 : 0 ≤ A / δ := div_nonneg hA.le hδ.le
  have h1 : 0 ≤ A / δ * Real.log 2 := mul_nonneg ha0 (Real.log_nonneg (by norm_num))
  have h2 : A / δ * Real.log θ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha0 (Real.log_nonpos hθ.le hθ1)
  have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h4 : 0 < 1 / (4 * δ) := by positivity
  have h5 : 0 < 2 / δ := by positivity
  have hK : 0 ≤ 2 * (A / δ * Real.log 2 + 1 / (4 * δ) + δ) - 2 * (A / δ * Real.log θ) +
      2 * Real.log 4 + 2 / δ := by linarith
  have := mul_nonneg hδ.le hK
  nlinarith [sq_nonneg δ]

namespace WKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : WKernel X)

/-- **Step 1** of Lemma `weighted-heat-Poincare` for the cutoff `χ_ℓ`: with
`W = 1 + d(x,·)/√t`, `φ = |f - a|`, `ρ = p_t(x,·)`, `C₀ = 1/(8δ) + (5A+1)/δ`,
`(16δ)⁻¹ ∫ χ_ℓ W φ ρ ≤ √(C t) ∫ ρ √Γ(f) + (√C + C₀) ∫ φρ/W + (√(Ct)/ℓ) ∫ φρ`. -/
theorem step1_cut {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {x : X} {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) (a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ENNReal.ofReal (1 / (16 * δ)) * ∫⁻ z, ENNReal.ofReal (cutoff x ℓ ℓ z *
        (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) ∂G.μ ≤
      ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
          ∫⁻ z, ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) ∂G.μ +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) + (1 / (8 * δ) + (5 * A + 1) / δ)) *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ℓ) *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z) ∂G.μ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hW1 : ∀ z, 1 ≤ 1 + dist x z / Real.sqrt t := fun z => by
    have := div_nonneg (dist_nonneg (x := x) (y := z)) hs.le; linarith
  have hχ : ∀ z, 0 ≤ cutoff x ℓ ℓ z ∧ cutoff x ℓ ℓ z ≤ 1 := fun z => cutoff_mem hℓ z
  have hWm : Measurable fun z => 1 + dist x z / Real.sqrt t :=
    measurable_const.add ((continuous_const.dist continuous_id).measurable.div_const _)
  have hφm : Measurable fun z => |f z - a| := (hfm.sub_const a).abs
  set h : X → ℝ := fun z => cutoff x ℓ ℓ z * (|f z - a| / (1 + dist x z / Real.sqrt t)) with hhdef
  have hh0 : ∀ z, 0 ≤ h z := fun z =>
    mul_nonneg (hχ z).1 (div_nonneg (abs_nonneg _) (by linarith [hW1 z]))
  have hhφ : ∀ z, h z ≤ |f z - a| / (1 + dist x z / Real.sqrt t) := fun z =>
    mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (by linarith [hW1 z])) (hχ z).2
  have hhb : ∀ z, |h z| ≤ Mf + |a| := fun z => by
    rw [abs_of_nonneg (hh0 z)]
    have h1 := hhφ z
    have h2 : |f z - a| / (1 + dist x z / Real.sqrt t) ≤ |f z - a| :=
      div_le_self (abs_nonneg _) (hW1 z)
    have h3 : |f z - a| ≤ |f z| + |a| := abs_sub _ _
    linarith [hMf z]
  have hhm : Measurable h := (cutoff_continuous hℓ).measurable.mul (hφm.div hWm)
  have hhc : HasCompactSupport h := (hasCompactSupport_cutoff (o := x) hℓ hℓ).mul_right
  obtain ⟨hT, hFdb⟩ := G.test_W f hfF ⟨Mf, hMf⟩ a x t ℓ ht hℓ
  obtain ⟨hint', hderiv⟩ := G.toGradientKernel.hasDerivAt_int hhm hhb hhc x ht
  have hI := G.ibpF h hT x t ht
  have heq : ∫ z, G.p' t x z * h z ∂G.μ = -∫ z, G.Γb (G.p t x) h z ∂G.μ := hderiv.unique hI
  have hρh : Integrable (fun z => G.p t x z * h z) G.μ :=
    (G.integrable t ht x).mul_bdd hhm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hhb z)
  set C0 := 1 / (8 * δ) + (5 * A + 1) / δ with hC0
  have hC00 : 0 ≤ C0 := by
    have := div_pos one_pos (by linarith : (0:ℝ) < 8 * δ)
    have := div_pos (by linarith : (0:ℝ) < 5 * A + 1) hδ
    rw [hC0]; linarith
  have hgi : Integrable (fun z => t * (G.p' t x z * h z) + C0 * (G.p t x z * h z)) G.μ :=
    (hint'.const_mul t).add (hρh.const_mul C0)
  have hE1 : ∀ z, 1 / (16 * δ) * (cutoff x ℓ ℓ z * (1 + dist x z / Real.sqrt t) * |f z - a| *
      G.p t x z) ≤ t * (G.p' t x z * h z) + C0 * (G.p t x z * h z) := by
    intro z
    have kd := G.toBKernel.kernel_drift hA hΛ hδ hLY ht hΛt x z
    exact pt_drift hδ (hW1 z) (hχ z).1 (abs_nonneg _) (by rw [hC0]; linarith)
  have hE1' : ∀ z, 0 ≤ t * (G.p' t x z * h z) + C0 * (G.p t x z * h z) := fun z =>
    le_trans (mul_nonneg (div_nonneg zero_le_one (by linarith)) (mul_nonneg (mul_nonneg
      (mul_nonneg (hχ z).1 (by linarith [hW1 z])) (abs_nonneg _)) (G.pos t ht x z).le)) (hE1 z)
  -- the IBP term
  have hT1 : t * ∫ z, G.p' t x z * h z ∂G.μ ≤ ∫ z, |t * G.Γb (G.p t x) h z| ∂G.μ := by
    rw [heq]
    calc t * -∫ z, G.Γb (G.p t x) h z ∂G.μ = -∫ z, t * G.Γb (G.p t x) h z ∂G.μ := by
          rw [integral_const_mul]; ring
      _ ≤ |∫ z, t * G.Γb (G.p t x) h z ∂G.μ| := neg_le_abs _
      _ ≤ ∫ z, |t * G.Γb (G.p t x) h z| ∂G.μ := abs_integral_le_integral_abs
  have hCs := Csc_nonneg (A := A) hA hδ hθ (by linarith)
  have hE2 : ∀ᵐ z ∂G.μ, ENNReal.ofReal |t * G.Γb (G.p t x) h z| ≤
      ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
          ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ)) *
          ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ℓ) *
          ENNReal.ofReal (|f z - a| * G.p t x z) := by
    filter_upwards [G.cs (G.p t x) h, G.chain_log t ht x,
      G.toBKernel.kernel_score_W hA hΛ hδ hθ hθ4 hθA hLY ht hΛt x, hFdb] with z hcs hch hsc hfd
    have hρ := G.pos t ht x z
    have hb : |G.Γb (G.p t x) h z| ≤
        G.p t x z * Real.sqrt (G.Γ (fun y => Real.log (G.p t x y)) z) * Real.sqrt (G.Γ h z) := by
      refine hcs.trans (le_of_eq ?_)
      rw [hch, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]
    have key := pt_score (b := G.Γb (G.p t x) h z) ht hρ (G.Γ_nonneg _ _) hCs (hW1 z) (hχ z).1
      (hχ z).2 (abs_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hℓ hb hsc hfd
    have p1 : 0 ≤ Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t * (G.p t x z * Real.sqrt (G.Γ f z)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hρ.le (Real.sqrt_nonneg _))
    have p2 : 0 ≤ Real.sqrt (BKernel.Csc A δ θ) *
        (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (mul_nonneg (abs_nonneg _) hρ.le) (by linarith [hW1 z]))
    have p3 : 0 ≤ Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ℓ * (|f z - a| * G.p t x z) :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hℓ.le)
        (mul_nonneg (abs_nonneg _) hρ.le)
    rw [← ENNReal.ofReal_mul (p := Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul (p := Real.sqrt (BKernel.Csc A δ θ)) (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (p := Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ℓ)
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hℓ.le),
      ← ENNReal.ofReal_add p1 p2,
      ← ENNReal.ofReal_add (add_nonneg p1 p2) p3]
    exact ENNReal.ofReal_le_ofReal key
  -- measurability of the three integrands
  have m1 : Measurable fun z => ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
      ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((G.p_cont ht x).measurable.mul (G.Γ_measurable f).sqrt))
  have m2 : Measurable fun z => ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ)) *
      ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((hφm.mul (G.p_cont ht x).measurable).div hWm))
  have hρh' : ENNReal.ofReal (C0 * ∫ z, G.p t x z * h z ∂G.μ) ≤ ENNReal.ofReal C0 *
      ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ := by
    rw [ENNReal.ofReal_mul hC00, ofReal_integral_eq_lintegral_ofReal hρh
      (Eventually.of_forall fun z => mul_nonneg (G.pos t ht x z).le (hh0 z))]
    refine mul_le_mul' le_rfl (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
    have := mul_le_mul_of_nonneg_left (hhφ z) (G.pos t ht x z).le
    calc G.p t x z * h z ≤ G.p t x z * (|f z - a| / (1 + dist x z / Real.sqrt t)) := this
      _ = _ := by ring
  calc ENNReal.ofReal (1 / (16 * δ)) * ∫⁻ z, ENNReal.ofReal (cutoff x ℓ ℓ z *
        (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z) ∂G.μ
      = ∫⁻ z, ENNReal.ofReal (1 / (16 * δ) * (cutoff x ℓ ℓ z *
          (1 + dist x z / Real.sqrt t) * |f z - a| * G.p t x z)) ∂G.μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [ENNReal.ofReal_mul (div_nonneg zero_le_one (by linarith))]
    _ ≤ ∫⁻ z, ENNReal.ofReal (t * (G.p' t x z * h z) + C0 * (G.p t x z * h z)) ∂G.μ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hE1 z)
    _ = ENNReal.ofReal (t * ∫ z, G.p' t x z * h z ∂G.μ + C0 * ∫ z, G.p t x z * h z ∂G.μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hE1'),
          integral_add (hint'.const_mul t) (hρh.const_mul C0), integral_const_mul,
          integral_const_mul]
    _ ≤ ENNReal.ofReal (t * ∫ z, G.p' t x z * h z ∂G.μ) +
          ENNReal.ofReal (C0 * ∫ z, G.p t x z * h z ∂G.μ) := ENNReal.ofReal_add_le
    _ ≤ ∫⁻ z, ENNReal.ofReal |t * G.Γb (G.p t x) h z| ∂G.μ + ENNReal.ofReal C0 *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ :=
        add_le_add ((ENNReal.ofReal_le_ofReal hT1).trans (ofReal_integral_abs_le _)) hρh'
    _ ≤ ∫⁻ z, (ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
          ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ)) *
          ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) +
        ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t / ℓ) *
          ENNReal.ofReal (|f z - a| * G.p t x z)) ∂G.μ + ENNReal.ofReal C0 *
          ∫⁻ z, ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) ∂G.μ :=
        add_le_add (lintegral_mono_ae hE2) le_rfl
    _ = _ := by
        have m12 : Measurable fun z =>
            ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) * Real.sqrt t) *
              ENNReal.ofReal (G.p t x z * Real.sqrt (G.Γ f z)) +
            ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ)) *
              ENNReal.ofReal (|f z - a| * G.p t x z / (1 + dist x z / Real.sqrt t)) := m1.add m2
        rw [lintegral_add_left m12, lintegral_add_left m1,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_add (Real.sqrt_nonneg _) hC00]
        ring

end WKernel

end LiYau
