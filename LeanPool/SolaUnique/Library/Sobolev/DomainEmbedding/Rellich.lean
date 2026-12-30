/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Endpoint
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Sobolev.RellichCompactness
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Rellich–Kondrachov with one subsequence for all subcritical exponents

On a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < n`, every bounded sequence in
`W^{1,s}(Ω)` has one strictly increasing subsequence converging a.e. on `Ω` and in `L^q(Ω)` for
every `1 ≤ q < s* = ns/(n-s)` to a limit in `L^{s*}(Ω)` (`exists_subseq_ae_all_subcritical`).

The argument:
* Compactness in `L¹`. Since `Ω` has finite measure, each `u ∈ W^{1,s}(Ω)` has an exponent-one
  copy in `W^{1,1}(Ω)` with norm at most a fixed multiple of `‖u‖`; the Lipschitz-domain extension
  at exponent
  one (`exists_reflection_extension`) sends it to `V ∈ W^{1,1}(ℝⁿ)` vanishing off a fixed compact
  set `K`, with uniform `L¹` bounds on `V` and on its weak gradient `G` (`DC2_extension_data`).
  For such `V` the weak-gradient identity turns the derivative of a mollification `V ⋆ ψ` into
  `G ⋆ ψ` (`DC2_weak_conv`), which gives the translation estimate
  `∫ |V(x - t) - V(x)| dx ≤ ‖t‖ ∑ᵢ ∫ |Gᵢ|`, first for `V ⋆ ψ` by the fundamental theorem of calculus
  along segments (`DC2_smooth_translation`), then for `V` by Fatou and a.e. convergence of
  mollifications (`DC2_translation`), hence `∫ |V ⋆ ψ - V| ≤ r ∑ᵢ ∫ |Gᵢ|` for a normed bump of
  radius `r` (`DC2_mollify`). The mollifications at a fixed radius are uniformly bounded,
  uniformly Lipschitz and vanish off a fixed compact set, so finitely many labels (rounded values
  on a finite net) split the sequence into classes of small `L¹` diameter
  (`discretize_L1_of_compactSupport`). The
  sequence is therefore totally bounded in `L¹(ℝⁿ)` and has a convergent subsequence
  (`exists_subseq_tendsto_L1_of_compactSupport`).
* A further subsequence converges a.e. on `Ω` (`TendstoInMeasure.exists_seq_tendsto_ae`).
* The endpoint Sobolev embedding (`exists_endpoint_embedding`) bounds the sequence uniformly in
  `L^{s*}(Ω)`; Fatou (`Lp.eLpNorm_lim_le_liminf_eLpNorm`) puts the limit in `L^{s*}(Ω)`.
* For `1 ≤ q < s*` the uniform `L^{s*}` bound gives uniform integrability in `L^q`
  (`DC2_unifIntegrable`), and Vitali's theorem (`tendstoInMeasure_iff_tendsto_Lp_finite`) turns
  a.e. convergence along the same subsequence into `L^q` convergence.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section DC2Helpers

open scoped Convolution ContDiff ENNReal Pointwise
open ContinuousLinearMap Metric Set

/-- A uniform `Lᵖ` bound gives uniform integrability in `L^q` for `1 ≤ q < p`. -/
theorem DC2_unifIntegrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p) (hf : ∀ j, StronglyMeasurable (f j))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    UnifIntegrable f (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := by linarith
  set r := p / q with hr_def
  have hr1 : 1 < r := by rw [hr_def, one_lt_div hq0]; exact hqp
  have hr0 : 0 < r := by linarith
  refine unifIntegrable_of (by simpa using ENNReal.ofReal_le_ofReal hq) ENNReal.ofReal_ne_top
    (fun j => (hf j).aestronglyMeasurable) ?_
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨0, fun j => hεtop ▸ le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hlim : Tendsto (fun Λ : ℝ => Λ ^ (-(r - 1)) * C ^ r) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)).mul_const (C ^ r)
  obtain ⟨Λ, hΛ, hΛ1⟩ := ((hlim.eventually (gt_mem_nhds hε')).and (eventually_ge_atTop 1)).exists
  have hΛ0 : 0 ≤ Λ := by linarith
  refine ⟨⟨Λ, hΛ0⟩, fun j => ?_⟩
  have hpt : ∀ x, ‖{x | (⟨Λ, hΛ0⟩ : NNReal) ≤ ‖f j x‖₊}.indicator (f j) x‖ ≤
      ‖Λ ^ (-(r - 1)) * ‖f j x‖ ^ r‖ := by
    intro x
    refine le_trans ?_ (Real.le_norm_self _)
    by_cases hx : x ∈ {x | (⟨Λ, hΛ0⟩ : NNReal) ≤ ‖f j x‖₊}
    · rw [indicator_of_mem hx]
      have hΛx : Λ ≤ ‖f j x‖ := NNReal.coe_le_coe.2 hx
      have hpos : 0 < ‖f j x‖ := by linarith
      calc ‖f j x‖ = ‖f j x‖ ^ (-(r - 1)) * ‖f j x‖ ^ r := by
            rw [← Real.rpow_add hpos]
            simp
        _ ≤ Λ ^ (-(r - 1)) * ‖f j x‖ ^ r :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < Λ) hΛx (by linarith))
              (by positivity)
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  calc eLpNorm ({x | (⟨Λ, hΛ0⟩ : NNReal) ≤ ‖f j x‖₊}.indicator (f j)) (ENNReal.ofReal q) μ
      ≤ eLpNorm (fun x => Λ ^ (-(r - 1)) * ‖f j x‖ ^ r) (ENNReal.ofReal q) μ :=
        eLpNorm_mono ((hf j).indicator (measurableSet_le measurable_const
          (hf j).measurable.nnNorm)).aestronglyMeasurable hpt
    _ = ‖Λ ^ (-(r - 1))‖ₑ * eLpNorm (fun x => ‖f j x‖ ^ r) (ENNReal.ofReal q) μ :=
        eLpNorm_const_smul (Λ ^ (-(r - 1))) (fun x => ‖f j x‖ ^ r) _ μ
    _ = ‖Λ ^ (-(r - 1))‖ₑ * eLpNorm (f j) (ENNReal.ofReal p) μ ^ r := by
        rw [eLpNorm_norm_rpow (f j) (hf j).aestronglyMeasurable hr0, ← ENNReal.ofReal_mul hq0.le,
          hr_def,
          mul_div_cancel₀ _ hq0.ne']
    _ ≤ ENNReal.ofReal (Λ ^ (-(r - 1))) * ENNReal.ofReal C ^ r := by
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hbd j
    _ ≤ ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC hr0.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_toReal hεtop]
        exact ENNReal.ofReal_le_ofReal hΛ.le

/-- Integrals over the whole space as the open set `⊤`. -/
theorem DC2_integral_top {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    ∫ x in ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)), g x = ∫ x, g x := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- The `L¹` seminorm over the open set `⊤` is the Lebesgue integral of the norm. -/
theorem DC2_eLpNorm_top {n : ℕ} {E : Type*} [NormedAddCommGroup E] {g : (Fin n → ℝ) → E}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm g (ENNReal.ofReal 1)
        (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) =
      ∫⁻ x, ‖g x‖ₑ := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, ENNReal.ofReal_one]
  exact eLpNorm_one_eq_lintegral_eNorm hg

/-- Integrability over the open set `⊤` is integrability on the whole space. -/
theorem DC2_integrable_top {n : ℕ} {E : Type*} [NormedAddCommGroup E] {g : (Fin n → ℝ) → E}
    (hg : Integrable g
      (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)))) :
    Integrable g volume := by
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hg

/-- The data of the Lipschitz-domain extension at exponent one of a bounded family in
`W^{1,s}(Ω)`: integrable
functions on `ℝⁿ` with integrable weak gradients, vanishing off one compact set, with uniform
`L¹` bounds, and equal a.e. on `Ω` to the original values. -/
theorem DC2_extension_data {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] (M : ℝ) :
    ∃ (K : Set (Fin n → ℝ)) (A : ℝ) (B : ℝ≥0∞), IsCompact K ∧ B ≠ ⊤ ∧
      ∀ u : SobolevSpace Ω s, ‖u‖ ≤ M →
      ∃ (V : (Fin n → ℝ) → ℝ) (G : Fin n → (Fin n → ℝ) → ℝ),
        Measurable V ∧ Integrable V volume ∧ (∀ i, Measurable (G i)) ∧
        (∀ i, Integrable (G i) volume) ∧
        (∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ x, V x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G i x * φ x) ∧
        (∀ x, x ∉ K → V x = 0) ∧ ∫ x, ‖V x‖ ≤ A ∧ ∑ i, ∫⁻ x, ‖G i x‖ₑ ≤ B ∧
        V =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value := by
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  have hfin : volume (Ω : Set (Fin n → ℝ)) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hs1 : (1 : ℝ) ≤ s := Fact.out
  have hexp : ENNReal.ofReal 1 ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs1
  have hcfin : volume.restrict (Ω : Set (Fin n → ℝ)) univ ^ (1 - 1 / s) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ hs1 (by linarith))
      (measure_ne_top _ univ)
  set c : ℝ := (volume.restrict (Ω : Set (Fin n → ℝ)) univ ^ (1 - 1 / s)).toReal with hc_def
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hcmp : ∀ {E : Type} [NormedAddCommGroup E]
      (g : Lp E (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))),
      (eLpNorm g (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤
        c * ‖g‖ := by
    intro E _ g
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hexp (Lp.aestronglyMeasurable g)
    rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by linarith), div_one] at h
    calc (eLpNorm g (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal
        ≤ (eLpNorm g (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) *
            volume.restrict (Ω : Set (Fin n → ℝ)) univ ^ (1 - 1 / s)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) hcfin) h
      _ = c * ‖g‖ := by rw [ENNReal.toReal_mul, Lp.norm_def, mul_comm]
  obtain ⟨E, K, hK, hE⟩ := exists_reflection_extension Ω hb hΩ 1
  set M1 : ℝ := ‖E‖ * (c * M + c * M) with hM1_def
  refine ⟨K, M1, (Fintype.card (Fin n) : ℝ≥0∞) * ENNReal.ofReal M1, hK,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, fun u hu => ?_⟩
  -- the exponent-one copy of `u`
  have h1 : MemLp (⇑u.value) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp u.value).mono_exponent hexp
  have h2 : MemLp (⇑u.grad) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp u.grad).mono_exponent hexp
  have hw : WithLp.toLp (ENNReal.ofReal 1) (h1.toLp (⇑u.value), h2.toLp (⇑u.grad)) ∈
      sobolevSubmodule Ω 1 := by
    change HasWeakGradient Ω _ _
    refine hasWeakGradient_congr_ae u.property ?_ ?_
    · exact (MemLp.coeFn_toLp h1).symm
    · filter_upwards [MemLp.coeFn_toLp h2] with x hx
      funext i
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hx).symm
  let w : SobolevSpace Ω 1 := ⟨_, hw⟩
  have hwv : w.value = h1.toLp (⇑u.value) := rfl
  have hwg : w.grad = h2.toLp (⇑u.grad) := rfl
  have hwn : ‖w‖ ≤ c * M + c * M := by
    have hsum : ‖w‖ = ‖h1.toLp (⇑u.value)‖ + ‖h2.toLp (⇑u.grad)‖ := by
      change ‖WithLp.toLp (ENNReal.ofReal 1) (h1.toLp (⇑u.value), h2.toLp (⇑u.grad))‖ = _
      rw [WithLp.prod_norm_eq_add (by simp)]
      simp
    have hv : ‖u.value‖ ≤ ‖u‖ := WithLp.norm_fst_le (x := (u : WithLp (ENNReal.ofReal s)
      (Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))
    have hg : ‖u.grad‖ ≤ ‖u‖ := WithLp.norm_snd_le (x := (u : WithLp (ENNReal.ofReal s)
      (Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s)
          (volume.restrict (Ω : Set (Fin n → ℝ))))))
    rw [hsum, Lp.norm_toLp, Lp.norm_toLp]
    have ha := hcmp u.value
    have hb' := hcmp u.grad
    have : c * ‖u.value‖ ≤ c * M := mul_le_mul_of_nonneg_left (hv.trans hu) hc0
    have : c * ‖u.grad‖ ≤ c * M := mul_le_mul_of_nonneg_left (hg.trans hu) hc0
    linarith
  -- the extension
  have hEw : ‖E w‖ ≤ M1 := (E.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwn E.opNorm_nonneg)
  obtain ⟨hEv, hEK, -⟩ := hE w
  have hEvn : ‖(E w).value‖ ≤ ‖E w‖ := WithLp.norm_fst_le (x := ((E w) : WithLp (ENNReal.ofReal 1)
      (Lp ℝ (ENNReal.ofReal 1) (volume.restrict
        ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal 1)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))))
  have hEgn : ‖(E w).grad‖ ≤ ‖E w‖ := WithLp.norm_snd_le (x := ((E w) : WithLp (ENNReal.ofReal 1)
      (Lp ℝ (ENNReal.ofReal 1) (volume.restrict
        ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal 1)
          (volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))))))
  have hvi : Integrable (⇑(E w).value) volume :=
    DC2_integrable_top (memLp_one_iff_integrable.1 (by simpa using Lp.memLp (E w).value))
  have hgi : Integrable (⇑(E w).grad) volume :=
    DC2_integrable_top (memLp_one_iff_integrable.1 (by simpa using Lp.memLp (E w).grad))
  let V : (Fin n → ℝ) → ℝ := K.indicator ⇑(E w).value
  have hVE : V =ᵐ[volume] ⇑(E w).value := by
    filter_upwards [hEK] with x hx
    by_cases hxK : x ∈ K
    · simp [V, indicator_of_mem hxK]
    · simp [V, indicator_of_notMem hxK, hx hxK]
  let G : Fin n → (Fin n → ℝ) → ℝ := fun i x => (E w).grad x i
  have hGm : ∀ i, Measurable (G i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.comp
      (Lp.stronglyMeasurable (E w).grad).measurable
  refine ⟨V, G, (Lp.stronglyMeasurable (E w).value).measurable.indicator hK.measurableSet,
    hvi.congr hVE.symm, hGm,
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integrable_comp hgi,
    ?_, fun x hx => indicator_of_notMem hx _, ?_, ?_, ?_⟩
  · -- the weak-gradient identity on `ℝⁿ`
    intro i φ hφ hc
    obtain ⟨-, -, h3⟩ := (E w).property i φ hφ hc (by simp)
    rw [DC2_integral_top, DC2_integral_top] at h3
    have hcongr : (fun x => V x * fderiv ℝ φ x (Pi.single i 1)) =ᵐ[volume]
        fun x => (E w).value x * fderiv ℝ φ x (Pi.single i 1) :=
      hVE.mono fun x hx => by simp only [hx]
    rw [integral_congr_ae hcongr]
    exact h3
  · -- the `L¹` bound of the value
    calc ∫ x, ‖V x‖ = ∫ x, ‖(E w).value x‖ :=
          integral_congr_ae (hVE.mono fun x hx => by simp only [hx])
      _ = (∫⁻ x, ‖(E w).value x‖ₑ).toReal :=
          integral_norm_eq_lintegral_eNorm hvi.aestronglyMeasurable
      _ = ‖(E w).value‖ := by rw [Lp.norm_def, DC2_eLpNorm_top hvi.aestronglyMeasurable]
      _ ≤ M1 := hEvn.trans hEw
  · -- the `L¹` bound of the gradient
    calc ∑ i, ∫⁻ x, ‖G i x‖ₑ ≤ ∑ _i : Fin n, ∫⁻ x, ‖(E w).grad x‖ₑ := by
          refine Finset.sum_le_sum fun i _ => lintegral_mono fun x => ?_
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ i)
      _ = (Fintype.card (Fin n) : ℝ≥0∞) * ‖(E w).grad‖ₑ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lp.eNorm_def,
            DC2_eLpNorm_top hgi.aestronglyMeasurable]
      _ ≤ (Fintype.card (Fin n) : ℝ≥0∞) * ENNReal.ofReal M1 := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hEgn.trans hEw)
  · -- agreement with `u` on `Ω`
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae hVE) (hEv.trans ?_)
    rw [hwv]
    exact MemLp.coeFn_toLp h1

end DC2Helpers

/-- Rellich–Kondrachov with one subsequence for all subcritical exponents: every bounded sequence
in `W^{1,s}(Ω)` has a strictly increasing subsequence and a limit `f ∈ L^{s*}(Ω)` such that the
subsequence converges to `f` a.e. on `Ω` and in `L^q(Ω)` for every `1 ≤ q < s*`. -/
theorem exists_subseq_ae_all_subcritical {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (hsn : s < (n : ℝ)) (u : ℕ → SobolevSpace Ω s) (hu : ∃ M : ℝ, ∀ j, ‖u j‖ ≤ M) :
    ∃ (k : ℕ → ℕ) (f : (Fin n → ℝ) → ℝ), StrictMono k ∧
      MemLp f (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        Tendsto (fun j => (u (k j)).value x) atTop (𝓝 (f x))) ∧
      ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) * s / ((n : ℝ) - s) →
        (∀ j, MemLp (⇑(u j).value) (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
        MemLp f (ENNReal.ofReal q) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Tendsto (fun j => eLpNorm (⇑(u (k j)).value - f) (ENNReal.ofReal q)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨K, A, B, hK, hB, hdata⟩ := DC2_extension_data Ω hb hΩ s M
  choose V G hVm hV hGm hGi hW hsupp hA hGB hVu using fun j => hdata (u j) (hM j)
  obtain ⟨k₁, g, hk₁, hlim⟩ := exists_subseq_tendsto_L1_of_compactSupport hK hVm hV hGm hGi hW
      hsupp hA hB hGB
  have hfin : volume (Ω : Set (Fin n → ℝ)) < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  -- an `L¹(Ω)`-convergent subsequence, then an a.e.-convergent one
  have hconv : Tendsto (fun j => eLpNorm (⇑(u (k₁ j)).value - ⇑g) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => zero_le)
      (fun j => ?_)
    calc eLpNorm (⇑(u (k₁ j)).value - ⇑g) 1 (volume.restrict (Ω : Set (Fin n → ℝ)))
        = eLpNorm (V (k₁ j) - ⇑g) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) :=
          eLpNorm_congr_ae ((hVu (k₁ j)).symm.sub (EventuallyEq.refl _ _))
      _ ≤ eLpNorm (V (k₁ j) - ⇑g) 1 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ∫⁻ x, ‖V (k₁ j) x - g x‖ₑ :=
          eLpNorm_one_eq_lintegral_eNorm ((hVm _).aestronglyMeasurable.sub
            (Lp.aestronglyMeasurable g))
  obtain ⟨k₂, hk₂, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconv).exists_seq_tendsto_ae
  -- the endpoint bound
  have hs1 : (1 : ℝ) ≤ s := Fact.out
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n - s := by linarith
  have hp1 : (1 : ℝ) ≤ n * s / (n - s) := by
    rw [le_div_iff₀ hn0]
    nlinarith
  have : Fact (1 ≤ ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s))) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hp1⟩
  obtain ⟨I, hI⟩ := exists_endpoint_embedding hn Ω hb hΩ s hsn
  have hbound : ∀ j, eLpNorm (⇑(u j).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (‖I‖ * M) := by
    intro j
    rw [← eLpNorm_congr_ae (hI (u j)), ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((I.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM j) I.opNorm_nonneg))
  have hmemj : ∀ j, MemLp (⇑(u j).value) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun j => (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2
      (div_pos (mul_pos (by linarith) (by linarith)) (sub_pos.2 hsn)))).2
        ((hbound j).trans_lt ENNReal.ofReal_lt_top)
  have hgae : AEStronglyMeasurable (⇑g) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.aestronglyMeasurable g).restrict
  have hmemf : MemLp (⇑g) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    change inhmgELpNorm _ _ _ < ⊤
    rw [inhmgELpNorm_eq_eLpNorm (Fact.out : 1 ≤ ENNReal.ofReal ((n : ℝ) * s / (n - s)))]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ‖I‖ * M))
    calc eLpNorm (⇑g) (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
          (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ atTop.liminf (fun j => eLpNorm (⇑(u (k₁ (k₂ j))).value)
            (ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)))
            (volume.restrict (Ω : Set (Fin n → ℝ)))) :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable _) _ hgae hae
      _ ≤ ENNReal.ofReal (‖I‖ * M) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun j => hbound _).frequently
  refine ⟨k₁ ∘ k₂, ⇑g, hk₁.comp hk₂, hmemf, hae, fun q hq hqp => ?_⟩
  have hqle : ENNReal.ofReal q ≤ ENNReal.ofReal ((n : ℝ) * s / ((n : ℝ) - s)) :=
    ENNReal.ofReal_le_ofReal hqp.le
  refine ⟨fun j => (hmemj j).mono_exponent hqle, hmemf.mono_exponent hqle, ?_⟩
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  refine (tendstoInMeasure_iff_tendsto_Lp_finite hq' ENNReal.ofReal_ne_top
    (fun j => (hmemj _).mono_exponent hqle) (hmemf.mono_exponent hqle)).1 ⟨?_, ?_⟩
  · exact tendstoInMeasure_of_tendsto_ae (fun j => Lp.aestronglyMeasurable _) hae
  · exact DC2_unifIntegrable hq hqp (fun j => Lp.stronglyMeasurable _)
      (mul_nonneg I.opNorm_nonneg hM0) (fun j => hbound _)

end PLaplace

end
