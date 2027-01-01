/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.PhiD
public import LeanPool.SolaUnique.Paper.Prelim.Strict.CompactUpperBound
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Decay: Closed Ball Limit -/

public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper

private theorem neg_eq_zero_of_positive_vague_limit {n : ℕ}
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (ms : ℕ → Radon.LocalSigned Q)
    (m : Radon.LocalSigned Q) (hms : ∀ j, (ms j).neg = 0)
    (hconv : ∀ φ : C_c(Q, ℝ),
      Tendsto (fun j => (∫ x, φ x ∂(ms j).pos) - ∫ x, φ x ∂(ms j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) :
    m.neg = 0 := by
  let : IsLocallyFiniteMeasure m.pos := m.pos_lf
  let : IsLocallyFiniteMeasure m.neg := m.neg_lf
  let F : C_c(Q, ℝ) →ₗ[ℝ] ℝ :=
    (CompactlySupportedContinuousMap.integralPositiveLinearMap m.pos).toLinearMap -
      (CompactlySupportedContinuousMap.integralPositiveLinearMap m.neg).toLinearMap
  have hF (φ : C_c(Q, ℝ)) (hφ : 0 ≤ φ) : 0 ≤ F φ := by
    refine ge_of_tendsto (hconv φ) (Eventually.of_forall fun j => ?_)
    rw [hms j, integral_zero_measure, sub_zero]
    exact integral_nonneg hφ
  let T := PositiveLinearMap.mk₀ F hF
  let μ := RealRMK.rieszMeasure T
  let : IsFiniteMeasureOnCompacts (μ + m.neg) :=
    ⟨fun K hK => by
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have heq : μ + m.neg = m.pos := by
    apply Radon.pos_ext_cc
    intro φ
    rw [integral_add_measure φ.integrable φ.integrable, Radon.riesz_integral]
    change ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg) + (∫ x, φ x ∂m.neg) = _
    exact sub_add_cancel _ _
  have hle : m.neg ≤ m.pos := by
    rw [← heq]
    exact le_add_of_nonneg_left bot_le
  exact Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (Measure.absolutelyContinuous_of_le hle) m.singular.symm

private theorem abs_average_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    |⨍ x, f x ∂μ| ≤ ⨍ x, |f x| ∂μ := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ) f)) (inv_nonneg.mpr measureReal_nonneg)

private theorem abs_excess_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NeZero μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    let a := ⨍ x, f x ∂μ
    let b := ⨍ x, g x ∂μ
    |(⨍ x, |f x - a| ∂μ) - (⨍ x, |g x - b| ∂μ)| ≤ 2 * ⨍ x, |f x - g x| ∂μ := by
  intro a b
  let u := fun x => |f x - a|
  let v := fun x => |g x - b|
  have hu : Integrable u μ := (hf.sub (integrable_const a)).abs
  have hv : Integrable v μ := (hg.sub (integrable_const b)).abs
  have hd : |a - b| ≤ ⨍ x, |f x - g x| ∂μ := by
    have hab : a - b = ⨍ x, (f - g) x ∂μ := (average_sub hf hg).symm
    rw [hab]
    exact abs_average_le μ (fun x => f x - g x)
  have he : |(⨍ x, u x ∂μ) - (⨍ x, v x ∂μ)| ≤ ⨍ x, |u x - v x| ∂μ := by
    rw [← average_sub hu hv]
    exact abs_average_le μ (fun x => u x - v x)
  have hfg : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have hc : Integrable (fun _ : X => |a - b|) μ := integrable_const _
  have hm : (⨍ x, |u x - v x| ∂μ) ≤ ⨍ x, (|f x - g x| + |a - b|) ∂μ := by
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (hu.sub hv).abs (hfg.add hc) ?_)
      (inv_nonneg.mpr measureReal_nonneg)
    refine Eventually.of_forall fun x => ?_
    change |(|f x - a| - |g x - b|)| ≤ |f x - g x| + |a - b|
    calc
      _ ≤ |(f x - a) - (g x - b)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(f x - g x) - (a - b)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (f x - g x) 0 (a - b)
  have hadd := average_add hfg hc
  simp only [Pi.add_apply, average_const] at hadd
  rw [hadd] at hm
  exact he.trans (hm.trans (by linarith only [hd]))

private theorem tendsto_excess_of_L1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NeZero μ] {fs : ℕ → X → ℝ} {f : X → ℝ}
    (hfs : ∀ j, Integrable (fs j) μ) (hf : Integrable f μ)
    (hc : Tendsto (fun j => eLpNorm (fs j - f) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ⨍ x, |fs j x - (⨍ y, fs j y ∂μ)| ∂μ)
      atTop (𝓝 (⨍ x, |f x - (⨍ y, f y ∂μ)| ∂μ)) := by
  have hnorm : Tendsto (fun j => lpNorm (fs j - f) 1 μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (by simpa only [mul_zero] using hnorm.const_mul (2 * (μ.real Set.univ)⁻¹))
  rw [Real.norm_eq_abs]
  refine (abs_excess_sub_le (hfs j) hf).trans_eq ?_
  rw [average_eq, smul_eq_mul,
    lpNorm_one_eq_integral_norm ((hfs j).sub hf).aestronglyMeasurable, mul_assoc]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

private theorem tendsto_lpNorm_of_eLpNorm_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {fs : ℕ → X → ℝ} {f : X → ℝ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (hfs : ∀ j, MemLp (fs j) s μ) (hf : MemLp f s μ)
    (hconv : Tendsto (fun j => eLpNorm (fs j - f) s μ) atTop (𝓝 0)) :
    Tendsto (fun j => lpNorm (fs j) s μ) atTop (𝓝 (lpNorm f s μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun j => lpNorm (fs j - f) s μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) ht
  rw [Real.norm_eq_abs, abs_le]
  have huv := lpNorm_le_lpNorm_add_lpNorm_sub' (f := fs j) hf hs
  have hvu := lpNorm_le_lpNorm_add_lpNorm_sub (f := f) (hfs j) hs
  exact ⟨by linarith only [hvu], by linarith only [huv]⟩

private theorem tendsto_gradient_moment {n : ℕ} {S : Set (Fin n → ℝ)} {s : ℝ} (hs : 1 ≤ s)
    {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Dv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ∀ j, MemLp (G j) (ENNReal.ofReal s) (volume.restrict S))
    (hDv : MemLp Dv (ENNReal.ofReal s) (volume.restrict S))
    (hconv : Tendsto (fun j =>
      eLpNorm (fun x => len (G j x - Dv x)) (ENNReal.ofReal s) (volume.restrict S))
      atTop (𝓝 0)) :
    Tendsto (fun j => (⨍ x in S, len (G j x) ^ s) ^ (1 / s))
      atTop (𝓝 ((⨍ x in S, len (Dv x) ^ s) ^ (1 / s))) := by
  let μ := volume.restrict S
  let t := ENNReal.ofReal s
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hGs (j : ℕ) : MemLp (fun x => len (G j x)) t μ := memLp_len (hG j)
  have hDs : MemLp (fun x => len (Dv x)) t μ := memLp_len hDv
  have hdiff : Tendsto (fun j => eLpNorm
      ((fun x => len (G j x)) - (fun x => len (Dv x))) t μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => bot_le) (fun j => ?_)
    refine eLpNorm_mono_real ((hGs j).sub hDs).aestronglyMeasurable (fun x => ?_)
    change |len (G j x) - len (Dv x)| ≤ len (G j x - Dv x)
    rw [← norm_symm_eq_len, ← norm_symm_eq_len, ← norm_symm_eq_len, map_sub]
    exact abs_norm_sub_norm_le _ _
  have ht := tendsto_lpNorm_of_eLpNorm_sub (ENNReal.one_le_ofReal.mpr hs) hGs hDs hdiff
  have hnorm {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : MemLp F t μ) :
      (⨍ x in S, len (F x) ^ s) ^ (1 / s) =
        ((volume.real S)⁻¹) ^ (1 / s) * lpNorm (fun x => len (F x)) t μ := by
    rw [setAverage_eq, smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg (fun x => Real.rpow_nonneg (len_nonneg (F x)) _)),
      lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hs₀).ne'
        ENNReal.ofReal_ne_top (memLp_len hF).aestronglyMeasurable]
    simp only [μ, ENNReal.toReal_ofReal hs₀.le, Real.norm_of_nonneg (len_nonneg _), one_div]
  simpa only [hnorm (hG _), hnorm hDv] using ht.const_mul (((volume.real S)⁻¹) ^ (1 / s))

private theorem limit_le_of_eventual_error {u w : ℕ → ℝ} {a b d : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    {err : ℕ → ℝ} {E : ℝ} (hd : 0 ≤ d)
    (hupper : ∀ z : ℝ, E < z → ∀ᶠ j in atTop, err j ≤ z)
    (hne : ∀ j, u j ≤ w j + d * err j) : a ≤ b + d * E := by
  have hz : ∀ z : ℝ, E < z → a ≤ b + d * z := by
    intro z hz
    refine le_of_tendsto_of_tendsto hu (hw.add tendsto_const_nhds) ?_
    filter_upwards [hupper z hz] with j hj
    exact (hne j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hd))
  have ht : Tendsto (fun z : ℝ => b + d * z) (𝓝[>] E) (𝓝 (b + d * E)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun _ hzmem => hz _ hzmem))

private theorem limsup_le_of_eventual_error {u : ℕ → ℝ} {A : ℝ}
    (hnonneg : ∀ j, 0 ≤ u j) (hu : ∀ z : ℝ, A < z → ∀ᶠ j in atTop, u j ≤ z) :
    atTop.limsup u ≤ A := by
  have hbelow : atTop.IsCoboundedUnder (· ≤ ·) u :=
    .of_frequently_ge (Frequently.of_forall hnonneg)
  have habove : atTop.IsBoundedUnder (· ≤ ·) u :=
    isBoundedUnder_of_eventually_le (hu (A + 1) (by linarith))
  exact (limsup_le_iff' hbelow habove).2 hu

/-- `lem:decay#closed-ball-limit`: the signed vague limit is positive,
the excesses and normalized gradient moments converge, and the limsup of the open-ball masses is
bounded by the mass of the closed ball. The approximant bounds carry over with the same constants.
The value and gradient convergence assumptions are the clauses of (L3) for the fixed index, with
its weak gradients given. The two estimates are the inputs proved at the approximant level. -/
theorem lem_decay.closed_ball_limit (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (c₁ β : ℝ) (cσ c₂ : ℝ → ℝ)
    (hcσ : ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → 0 ≤ cσ σ)
    (hc₂ : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn → 0 ≤ c₂ s)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (ms : ℕ → Radon.LocalSigned Q)
    (m : Radon.LocalSigned Q) (hms : ∀ j, (ms j).neg = 0)
    (hconv : ∀ φ : C_c(Q, ℝ),
      Tendsto (fun j => (∫ x, φ x ∂(ms j).pos) - ∫ x, φ x ∂(ms j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)))
    (vs : ℕ → (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ)
    (G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (Dv : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ∀ j, MemSobolevLoc Q p (by linarith) (vs j) (G j))
    (hlim : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q s hs v Dv ∧
      ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
        let μ := volume.restrict (V : Set (Fin n → ℝ))
        Tendsto (fun j => eLpNorm (vs j - v) (ENNReal.ofReal s) μ) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => len (G j x - Dv x)) (ENNReal.ofReal s) μ)
          atTop (𝓝 0))
    (x₀ : Q) (R : ℝ) (hR : 0 < R)
    (hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) :
    let B (r : ℝ) : Set (Fin n → ℝ) := euclidBall (x₀ : Fin n → ℝ) r
    let Φj (j : ℕ) (r : ℝ) := ⨍ x in B r, |vs j x - (⨍ y in B r, vs j y)|
    let Mj (j : ℕ) := ((ms j).pos.real (Subtype.val ⁻¹' B R) /
        R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
    (∀ j σ, 0 < σ → σ ≤ 1 / 4 → Φj j (σ * R) ≤ c₁ * σ ^ β * Φj j R + cσ σ * Mj j) →
    (∀ j s, 1 ≤ s → s < sStar n p hp hpn →
      R * (⨍ x in B (R / 2), len (G j x) ^ s) ^ (1 / s) ≤ c₂ s * (Φj j R + Mj j)) →
    let Φ (r : ℝ) := ⨍ x in B r, |v x - (⨍ y in B r, v y)|
    let M := (m.pos.real (Radon.closedBallIn Q x₀ R) / R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
    m.neg = 0 ∧
    (∀ r : ℝ, 0 < r → r ≤ R → IntegrableOn v (B r)) ∧
    Tendsto (fun j => Φj j R) atTop (𝓝 (Φ R)) ∧
    (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 →
      Tendsto (fun j => Φj j (σ * R)) atTop (𝓝 (Φ (σ * R)))) ∧
    (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      IntegrableOn (fun x => len (Dv x) ^ s) (B (R / 2)) ∧
      Tendsto (fun j => eLpNorm (fun x => len (G j x - Dv x)) (ENNReal.ofReal s)
          (volume.restrict (B (R / 2)))) atTop (𝓝 0) ∧
      Tendsto (fun j => (⨍ x in B (R / 2), len (G j x) ^ s) ^ (1 / s))
        atTop (𝓝 ((⨍ x in B (R / 2), len (Dv x) ^ s) ^ (1 / s)))) ∧
    atTop.limsup (fun j => (ms j).pos.real (Subtype.val ⁻¹' B R)) ≤
      atTop.limsup (fun j => (ms j).pos.real (Radon.closedBallIn Q x₀ R)) ∧
    atTop.limsup (fun j => (ms j).pos.real (Radon.closedBallIn Q x₀ R)) ≤
      m.pos.real (Radon.closedBallIn Q x₀ R) ∧
    atTop.limsup Mj ≤ M ∧
    (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → Φ (σ * R) ≤ c₁ * σ ^ β * Φ R + cσ σ * M) ∧
    (∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      R * (⨍ x in B (R / 2), len (Dv x) ^ s) ^ (1 / s) ≤ c₂ s * (Φ R + M)) := by
  intro B Φj Mj hosc hgrad Φ M
  let x : Fin n → ℝ := x₀
  let μ (r : ℝ) := volume.restrict (B r)
  have hp₁ : 1 ≤ p := by linarith
  have hone : 1 < sStar n p hp hpn := by
    have hn : (2 : ℝ) < n := hp.trans hpn
    rw [sStar, lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1), one_mul]
    have hprod := mul_pos (show (0 : ℝ) < n by linarith) (show 0 < p - 2 by linarith)
    nlinarith only [hprod]
  have hcl (r : ℝ) (hr : r ≤ R) : closure (B r) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Positive.Z3_closure_euclidBall_subset x r).trans
      (fun y hy => hBQ (show len (y - x) ≤ R from (show len (y - x) ≤ r from hy).trans hr))
  have hcpt (r : ℝ) : IsCompact (closure (B r)) :=
    Positive.Z3_isCompact_closure_euclidBall x r
  have hvint (r : ℝ) (_hr : 0 < r) (hrR : r ≤ R) : IntegrableOn v (B r) := by
    have hv := (hlim 1 le_rfl hone).1.1 (euclidBall x r) (hcpt r) (hcl r hrR)
    rw [ENNReal.ofReal_one] at hv
    exact memLp_one_iff_integrable.mp hv
  have hΦconv (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      Tendsto (fun j => Φj j r) atTop (𝓝 (⨍ z in B r, |v z - (⨍ y in B r, v y)|)) := by
    let : IsFiniteMeasure (μ r) := isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x r)
    let : NeZero (μ r) :=
      ⟨fun hzero => volume_euclidBall_ne_zero x hr (Measure.restrict_eq_zero.mp hzero)⟩
    have hvj (j : ℕ) : Integrable (vs j) (μ r) :=
      ((hG j).1 (euclidBall x r) (hcpt r) (hcl r hrR)).integrable (ENNReal.one_le_ofReal.mpr hp₁)
    have hval := ((hlim 1 le_rfl hone).2 (euclidBall x r) (hcpt r) (hcl r hrR)).1
    rw [ENNReal.ofReal_one] at hval
    exact tendsto_excess_of_L1 hvj (hvint r hr hrR) hval
  have hm0 := neg_eq_zero_of_positive_vague_limit Q ms m hms hconv
  refine ⟨hm0, hvint, ?_⟩
  let : ∀ j, IsLocallyFiniteMeasure (ms j).pos := fun j => (ms j).pos_lf
  let : IsLocallyFiniteMeasure m.pos := m.pos_lf
  let K := Radon.closedBallIn Q x₀ R
  let O : Set Q := Subtype.val ⁻¹' B R
  have hOK : O ⊆ K := fun y (hy : len ((y : Fin n → ℝ) - x) < R) => le_of_lt hy
  have hK : IsCompact K := isCompact_preimage Q x R hBQ
  have hKm : m.pos K ≠ ⊤ := (hK.measure_lt_top (μ := m.pos)).ne
  have hposconv (φ : C_c(Q, ℝ)) :
      Tendsto (fun j => ∫ y, φ y ∂(ms j).pos) atTop (𝓝 (∫ y, φ y ∂m.pos)) := by
    simpa only [hms, hm0, integral_zero_measure, sub_zero] using hconv φ
  have hmass : atTop.limsup (fun j => (ms j).pos K) ≤ m.pos K :=
    lem_strict.compact_upper_bound Q _ _ hposconv K hK
  have hmassUpper (z : ℝ) (hz : m.pos.real K < z) :
      ∀ᶠ j in atTop, (ms j).pos.real K ≤ z := by
    have hz₀ : 0 ≤ z := measureReal_nonneg.trans hz.le
    have hlt : m.pos K < ENNReal.ofReal z := (ENNReal.lt_ofReal_iff_toReal_lt hKm).2 hz
    filter_upwards [eventually_lt_of_limsup_lt (hmass.trans_lt hlt)] with j hj
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hj.le).trans_eq (ENNReal.toReal_ofReal hz₀)
  have hopen_le_closed (j : ℕ) : (ms j).pos.real O ≤ (ms j).pos.real K :=
    measureReal_mono hOK (hK.measure_lt_top (μ := (ms j).pos)).ne
  have hlopen :
      atTop.limsup (fun j => (ms j).pos.real O) ≤ atTop.limsup (fun j => (ms j).pos.real K) :=
    limsup_le_limsup (Eventually.of_forall hopen_le_closed)
      (.of_frequently_ge (Frequently.of_forall fun _ => measureReal_nonneg))
      (isBoundedUnder_of_eventually_le (hmassUpper (m.pos.real K + 1) (by linarith)))
  let d (z : ℝ) := (z / R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
  have hden : 0 < R ^ ((n : ℝ) - p) := Real.rpow_pos_of_pos hR _
  have hpow : 0 ≤ 1 / (p - 1) := by positivity
  have hd : Continuous d := (continuous_id.div_const _).rpow_const (fun _ => Or.inr hpow)
  have hMd : M = d (m.pos.real K) := rfl
  have hMUpper (z : ℝ) (hz : M < z) : ∀ᶠ j in atTop, Mj j ≤ z := by
    have ht : Tendsto d (𝓝[>] (m.pos.real K)) (𝓝 M) :=
      hMd ▸ hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hright : ∀ᶠ y in 𝓝[>] (m.pos.real K), y ∈ Set.Ioi (m.pos.real K) := self_mem_nhdsWithin
    have hmem := hright.and (ht.eventually_lt_const hz)
    obtain ⟨y, hy, hyd⟩ := hmem.exists
    filter_upwards [hmassUpper y hy] with j hj
    exact (Real.rpow_le_rpow (div_nonneg measureReal_nonneg hden.le)
      (div_le_div_of_nonneg_right ((hopen_le_closed j).trans hj) hden.le) hpow).trans hyd.le
  have hΦR : Tendsto (fun j => Φj j R) atTop (𝓝 (Φ R)) := hΦconv R hR le_rfl
  have hΦσ (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) :
      Tendsto (fun j => Φj j (σ * R)) atTop (𝓝 (Φ (σ * R))) :=
    hΦconv (σ * R) (mul_pos hσ hR) (mul_le_of_le_one_left hR.le (by linarith))
  have hgradConv (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
      IntegrableOn (fun x => len (Dv x) ^ s) (B (R / 2)) ∧
      Tendsto (fun j => eLpNorm (fun x => len (G j x - Dv x)) (ENNReal.ofReal s)
          (μ (R / 2))) atTop (𝓝 0) ∧
      Tendsto (fun j => (⨍ x in B (R / 2), len (G j x) ^ s) ^ (1 / s))
        atTop (𝓝 ((⨍ x in B (R / 2), len (Dv x) ^ s) ^ (1 / s))) := by
    let r := R / 2
    have hr : r ≤ R := by dsimp only [r]; linarith
    have hs₀ : 0 < s := zero_lt_one.trans_le hs
    have hsp : s ≤ p := by
      have hh : sStar n p hp hpn < p := by
        rw [sStar, div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
        linarith only [hpn]
      exact (hss.trans hh).le
    let : IsFiniteMeasure (μ r) := isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x r)
    have hDv := (hlim s hs hss).1.2.1 (euclidBall x r) (hcpt r) (hcl r hr)
    have hGj (j : ℕ) : MemLp (G j) (ENNReal.ofReal s) (μ r) :=
      ((hG j).2.1 (euclidBall x r) (hcpt r) (hcl r hr)).mono_exponent (ENNReal.ofReal_le_ofReal hsp)
    have hDs := (memLp_len hDv).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs₀).ne'
      ENNReal.ofReal_ne_top
    have hstrong := ((hlim s hs hss).2 (euclidBall x r) (hcpt r) (hcl r hr)).2
    refine ⟨?_, hstrong, tendsto_gradient_moment hs hGj hDv hstrong⟩
    change Integrable (fun x => len (Dv x) ^ s) (μ r)
    simpa only [ENNReal.toReal_ofReal hs₀.le, Real.norm_of_nonneg (len_nonneg _)] using hDs
  refine ⟨hΦR, hΦσ, hgradConv, hlopen,
    limsup_le_of_eventual_error (fun _ => measureReal_nonneg) hmassUpper,
    limsup_le_of_eventual_error (fun _ => Real.rpow_nonneg (div_nonneg measureReal_nonneg
        hden.le) _) hMUpper,
    ?_, ?_⟩
  · intro σ hσ hσ'
    exact limit_le_of_eventual_error (hΦσ σ hσ hσ') (hΦR.const_mul (c₁ * σ ^ β))
      (hcσ σ hσ hσ') hMUpper (fun j => hosc j σ hσ hσ')
  · intro s hs hss
    rw [mul_add]
    exact limit_le_of_eventual_error ((hgradConv s hs hss).2.2.const_mul R)
      (hΦR.const_mul (c₂ s)) (hc₂ s hs hss) hMUpper
      (fun j => by simpa only [mul_add] using hgrad j s hs hss)

end PLaplace.Paper

end
