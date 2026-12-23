/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Exponents
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Lipschitz and bounded-product calculus of the boundary trace

On a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < ∞`, with `T` the trace operator:

* `trace_lipschitz_comp`: for a globally Lipschitz `F: ℝ → ℝ`, every class `w` whose value is
  a.e. `F ∘ u` has `T w = F ∘ T u` `σ`-a.e. (also when `F 0 ≠ 0`);
* `trace_bounded_mul`: for essentially bounded `u, v`, every class `w` whose value is a.e. `u v`
  has `T w = T u · T v` `σ`-a.e., also for `s = 1`.

Route. No weak compactness is used, so every `s ≥ 1` is covered.

* Essential bounds pass to the trace (`DT4_abs_le`): ambient smooth approximations `φ j` of `u`
  keep the bound `|φ j| ≤ b`; their traces are `φ j` `σ`-a.e. and converge to `T u` in `Lˢ(σ)`,
  so a subsequence converges `σ`-a.e. and `|T u| ≤ b`.
* `C¹` outer functions (`DT4_comp_C1`): for `G` Lipschitz with continuous `G'`, the Lipschitz
chain rule gives the class
  of `G ∘ u` with gradient `G'(u) ∇u` (`DT4_comp`). Along a subsequence with `φ j → u` a.e., the
  classes of `G ∘ φ j` converge to it in `W^{1,s}(Ω)`: the values by the Lipschitz bound, the
  gradients by `|G'| ≤ K` and dominated convergence for `(G'(φ j) - G'(u)) ∇u`
  (`DT4_tendsto_dom`). Their traces are `G ∘ φ j`, which tend to `G ∘ T u` in `σ`-measure
  (`DT4_inMeasure_comp`); limits in measure are unique a.e.
* Lipschitz outer functions (`DT4_trace_comp`): the Steklov average `G_ε x = ε⁻¹ ∫_x^{x+ε} G`
  (`DT4_stek`) is `K`-Lipschitz with continuous derivative and `|G_ε - G| ≤ K ε`. If `c` has value
  `G ∘ u` and `a` is the class of `G_ε ∘ u`, then `|c - a| ≤ K ε` a.e. on `Ω`, so
  `|T c - T a| ≤ K ε` `σ`-a.e. by the bound transfer, while `T a = G_ε ∘ T u`; hence
  `|T c - G ∘ T u| ≤ 2 K ε` for every `ε = 1 / (m + 1)`.
* Products: with `|u|, |v| ≤ M` a.e., also `|T u|, |T v| ≤ M` `σ`-a.e. The clamped square
  `DT4_sq M` is a Lipschitz extension of `t ↦ t²` from `[-2M, 2M]`; the composition rule for the
  classes of `DT4_sq M ∘ (u ± v)` and the polarization `uv = ((u + v)² - (u - v)²) / 4` give the
  trace of a class with value `u v`, and trace consistency across exponents
  (`trace_ae_eq_of_value_ae_eq`, one exponent) passes
  it to `w`.
-/

public section

open MeasureTheory
open scoped ContDiff NNReal

namespace PLaplace

section DT4Helpers

open Filter Topology
open scoped ENNReal

/-- A globally Lipschitz function of an `Lᵖ` function is in `Lᵖ` for a finite measure. -/
theorem DT4_memLp_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} {f : α → ℝ} (hf : MemLp f p μ) {K : ℝ≥0} {G : ℝ → ℝ}
    (hG : LipschitzWith K G) : MemLp (fun x => G (f x)) p μ := by
  have hg : MemLp (fun x => ‖G 0‖ + (K : ℝ) * ‖f x‖) p μ :=
    (memLp_const _).add (hf.norm.const_mul _)
  refine hg.of_le (hG.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h := hG.dist_le_mul (f x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  have h' := abs_sub_abs_le_abs_sub (G (f x)) (G 0)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (show (0 : ℝ) ≤ |G 0| + K * |f x| by positivity)]
  linarith

/-- The class of `G ∘ u` with gradient `G'(u) ∇u`, for a globally Lipschitz `G`. -/
theorem DT4_comp {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s : ℝ} [Fact (1 ≤ s)] {K : ℝ≥0}
    {G : ℝ → ℝ} (hG : LipschitzWith K G) (u : SobolevSpace Ω s) :
    ∃ c : SobolevSpace Ω s,
      c.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => G (u.value x)) ∧
      c.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => deriv G (u.value x) • u.grad x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hs : 1 ≤ s := Fact.out
  have hmem : MemSobolev Ω s hs (⇑u.value) (fun x i => u.grad x i) :=
    ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp'
      (Lp.memLp u.grad), u.2⟩
  have hv : MemLp (fun x => G (u.value x)) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DT4_memLp_comp (Lp.memLp u.value) hG
  have hj := lipschitz_comp_jet hs hmem hG hv
  have hg : MemLp (fun x => deriv G (u.value x) • u.grad x) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hj.2.1
    convert h using 1
    funext x
    rfl
  have hW : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    refine hasWeakGradient_congr_components hv.coeFn_toLp.symm (fun i => ?_) hj.2.2
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    rfl
  exact ⟨⟨WithLp.toLp (ENNReal.ofReal s) (hv.toLp _, hg.toLp _), hW⟩, hv.coeFn_toLp,
    hg.coeFn_toLp⟩

/-- Convergence in `W^{1,s}(Ω)` is convergence of the values and of the gradients. -/
theorem DT4_tendsto_iff {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {w : ℕ → SobolevSpace Ω s} {w₀ : SobolevSpace Ω s} :
    Tendsto w atTop (𝓝 w₀) ↔
      Tendsto (fun j => (w j).value) atTop (𝓝 w₀.value) ∧
        Tendsto (fun j => (w j).grad) atTop (𝓝 w₀.grad) := by
  rw [tendsto_subtype_rng, (WithLp.homeomorphProd _ _ _).isInducing.tendsto_nhds_iff,
    nhds_prod_eq, Filter.tendsto_prod_iff']
  rfl

/-- The values of `w ± v` and `c • w`. -/
theorem DT4_value_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (u v : SobolevSpace Ω s) :
    ⇑(u + v).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑u.value + ⇑v.value :=
  Lp.coeFn_add u.value v.value

theorem DT4_value_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (u v : SobolevSpace Ω s) :
    ⇑(u - v).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ⇑u.value - ⇑v.value :=
  Lp.coeFn_sub u.value v.value

theorem DT4_value_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (c : ℝ) (u : SobolevSpace Ω s) :
    ⇑(c • u).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] c • ⇑u.value :=
  Lp.coeFn_smul c u.value

/-- Composition with a Lipschitz function preserves convergence in measure. -/
theorem DT4_inMeasure_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ} {K : ℝ≥0} {G : ℝ → ℝ} (hG : LipschitzWith K G)
    (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ (fun k x => G (f k x)) atTop fun x => G (g x) := by
  intro ε hε
  have hK : (0 : ℝ≥0∞) < ε / ((K : ℝ≥0∞) + 1) :=
    ENNReal.div_pos hε.ne' (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ hK)
    (fun _ => zero_le) fun k => measure_mono fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  refine ENNReal.div_le_of_le_mul ?_
  calc ε ≤ edist (G (f k x)) (G (g x)) := hx
    _ ≤ K * edist (f k x) (g x) := hG.edist_le_mul _ _
    _ ≤ edist (f k x) (g x) * (K + 1) := by
        rw [mul_comm]
        gcongr
        exact le_self_add

/-- Dominated convergence for `g_k h` in `Lᵖ`, `p < ∞`, with `g_k` bounded and tending to `0`
a.e. -/
theorem DT4_tendsto_dom {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    {g : ℕ → α → ℝ} {h : α → E} {C : ℝ} (hh : MemLp h p μ)
    (hgm : ∀ k, AEStronglyMeasurable (g k) μ) (hgC : ∀ k, ∀ᵐ x ∂μ, ‖g k x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => g k x • h x) p μ) atTop (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hfin : ∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hh.eLpNorm_lt_top).ne
  have hI : Tendsto (fun k => ∫⁻ x, ‖g k x • h x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hD := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun k x => ‖g k x • h x‖ₑ ^ p.toReal) (f := fun _ => 0)
      (fun x => (ENNReal.ofReal C * ‖h x‖ₑ) ^ p.toReal)
      (fun k => (((hgm k).smul hh.aestronglyMeasurable).eNorm).pow_const _)
      (fun k => by
        filter_upwards [hgC k] with x hx
        rw [eNorm_smul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx)
      (by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hfin)
      (by
        filter_upwards [hlim] with x hx
        have h1 : Tendsto (fun k => ‖g k x • h x‖ₑ) atTop (𝓝 0) := by
          have := (hx.smul_const (h x)).eNorm
          rwa [zero_smul, eNorm_zero] at this
        have h2 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0 |>.comp h1
        rwa [ENNReal.zero_rpow_of_pos hq] at h2)
    simpa using hD
  have hR := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0 |>.comp hI
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hR
  refine hR.congr fun k => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (f := fun x => g k x • h x)
    ((hgm k).smul hh.aestronglyMeasurable)]
  rfl

/-- An essentially bounded function has an a.e. bound. -/
theorem DT4_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f ⊤ μ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |f x| ≤ M := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

/-- Essential bounds pass to the trace: `|u| ≤ b` a.e. on `Ω` gives `|T u| ≤ b` `σ`-a.e. -/
theorem DT4_abs_le {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) (u : SobolevSpace Ω s) {b : ℝ} (hb0 : 0 ≤ b)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |u.value x| ≤ b) :
    ∀ᵐ x ∂surfaceMeasure Ω, |T u x| ≤ b := by
  obtain ⟨φ, _, _, t, hφ, -, -, ht, hbd⟩ := exists_ambient_smooth_approx Ω hb hΩ s u
  have h1 : TendstoInMeasure (surfaceMeasure Ω) (fun j => ⇑(T (t j))) atTop ⇑(T u) :=
    tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp ht)
  have h2 := h1.congr_left fun j =>
    hT (t j) (φ j) (hφ j).1.continuous.continuousOn (hφ j).2.2.2.2.1
  obtain ⟨ns, -, hns⟩ := h2.exists_seq_tendsto_ae
  filter_upwards [hns] with x hx
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hx)
    (Eventually.of_forall fun k => hbd b hb0 hu (ns k) x)

/-- The trace commutes with a Lipschitz `G` whose derivative is continuous. -/
theorem DT4_comp_C1 {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) {K : ℝ≥0} {G : ℝ → ℝ} (hG : LipschitzWith K G)
    (hd : Continuous (deriv G)) (u c : SobolevSpace Ω s)
    (hcv : c.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => G (u.value x))
    (hcg : c.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => deriv G (u.value x) • u.grad x) :
    (T c : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => G (T u x) := by
  have hp0 : ENNReal.ofReal s ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by linarith [(Fact.out : (1 : ℝ) ≤ s)])).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := Fact.out
  obtain ⟨φ, _, _, t, hφ, -, -, ht, -⟩ := exists_ambient_smooth_approx Ω hb hΩ s u
  obtain ⟨hv, hg⟩ := DT4_tendsto_iff.1 ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
  choose a hav hag using fun k => DT4_comp hb hG (t (ns k))
  have ha : Tendsto a atTop (𝓝 c) := by
    refine DT4_tendsto_iff.2 ⟨?_, ?_⟩
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hv.comp hns')
      have hK := ENNReal.Tendsto.const_mul hv' (Or.inr ENNReal.ofReal_ne_top)
        (a := ENNReal.ofReal K)
      rw [mul_zero] at hK
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK
        (fun _ => zero_le) fun k => ?_
      have e : ⇑(a k).value - ⇑c.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          fun x => G ((t (ns k)).value x) - G (u.value x) := by
        filter_upwards [hav k, hcv] with x h1 h2
        simp only [Pi.sub_apply, h1, h2]
      rw [eLpNorm_congr_ae e]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) _
      · exact (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      · have h := hG.dist_le_mul ((t (ns k)).value x) (u.value x)
        rw [dist_eq_norm, dist_eq_norm] at h
        simpa only [Pi.sub_apply, Function.comp_apply] using h
    · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hg' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hg.comp hns')
      have hK := ENNReal.Tendsto.const_mul hg' (Or.inr ENNReal.ofReal_ne_top)
        (a := ENNReal.ofReal K)
      rw [mul_zero] at hK
      have hD := DT4_tendsto_dom hp0 ENNReal.ofReal_ne_top (C := 2 * K) (Lp.memLp u.grad)
        (g := fun k x => deriv G ((t (ns k)).value x) - deriv G (u.value x))
        (fun k => (hd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (hd.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)))
        (fun k => Eventually.of_forall fun x => by
          refine (norm_sub_le _ _).trans ?_
          linarith [norm_deriv_le_of_lipschitz (x₀ := (t (ns k)).value x) hG,
            norm_deriv_le_of_lipschitz (x₀ := u.value x) hG])
        (by
          filter_upwards [hae] with x hx
          have := ((hd.tendsto (u.value x)).comp hx).sub_const (deriv G (u.value x))
          rwa [sub_self] at this)
      have hsum := hK.add hD
      rw [zero_add] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ => zero_le) fun k => ?_
      have e : ⇑(a k).grad - ⇑c.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x => deriv G ((t (ns k)).value x) • ((t (ns k)).grad x - u.grad x)) +
            fun x => (deriv G ((t (ns k)).value x) - deriv G (u.value x)) • u.grad x := by
        filter_upwards [hag k, hcg] with x h1 h2
        simp only [Pi.sub_apply, Pi.add_apply, h1, h2, smul_sub, sub_smul]
        abel
      have m1 : AEStronglyMeasurable
          (fun x => deriv G ((t (ns k)).value x) • ((t (ns k)).grad x - u.grad x))
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (hd.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable.smul
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
      rw [eLpNorm_congr_ae e]
      refine (eLpNorm_add_le hp1).trans (add_le_add ?_ le_rfl)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul m1 (Eventually.of_forall fun x => ?_) _
      rw [norm_smul, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hG) (norm_nonneg _)
  have h1 : TendstoInMeasure (surfaceMeasure Ω) (fun k => ⇑(T (a k))) atTop ⇑(T c) :=
    tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto c).comp ha)
  have e1 : ∀ k, ⇑(T (a k)) =ᵐ[surfaceMeasure Ω] fun x => G (φ (ns k) x) := fun k =>
    hT (a k) _ (hG.continuous.comp (hφ (ns k)).1.continuous).continuousOn
      ((hav k).trans ((hφ (ns k)).2.2.2.2.1.fun_comp G))
  have h2 : TendstoInMeasure (surfaceMeasure Ω) (fun k => ⇑(T (t (ns k)))) atTop ⇑(T u) :=
    tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp (ht.comp hns'))
  have e2 : ∀ k, ⇑(T (t (ns k))) =ᵐ[surfaceMeasure Ω] φ (ns k) := fun k =>
    hT (t (ns k)) _ (hφ (ns k)).1.continuous.continuousOn (hφ (ns k)).2.2.2.2.1
  exact tendstoInMeasure_ae_unique (h1.congr_left e1)
    (DT4_inMeasure_comp hG (h2.congr_left e2))

/-- The Steklov average `x ↦ ε⁻¹ ∫_x^{x+ε} F`. -/
noncomputable def DT4_stek (F : ℝ → ℝ) (ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * ∫ t in x..x + ε, F t

theorem DT4_stek_hasDerivAt {F : ℝ → ℝ} (hF : Continuous F) (ε x : ℝ) :
    HasDerivAt (DT4_stek F ε) (ε⁻¹ * (F (x + ε) - F x)) x := by
  have hH : ∀ y, HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, F t) (F y) y := fun y =>
    (hF.integral_hasStrictDerivAt 0 y).hasDerivAt
  have e : DT4_stek F ε =
      fun z => ε⁻¹ * ((∫ t in (0 : ℝ)..z + ε, F t) - ∫ t in (0 : ℝ)..z, F t) := by
    funext z
    rw [DT4_stek, intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)]
  rw [e]
  exact (((hH (x + ε)).comp_add_const x ε).sub (hH x)).const_mul ε⁻¹

theorem DT4_stek_lip {K : ℝ≥0} {F : ℝ → ℝ} (hF : LipschitzWith K F) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith K (DT4_stek F ε) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x => (DT4_stek_hasDerivAt hF.continuous ε x).differentiableAt) fun x => ?_
  rw [(DT4_stek_hasDerivAt hF.continuous ε x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_mul,
    norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
  have h := hF.dist_le_mul (x + ε) x
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε] at h
  rw [inv_mul_le_iff₀ hε]
  linarith

theorem DT4_stek_deriv_cont {F : ℝ → ℝ} (hF : Continuous F) (ε : ℝ) :
    Continuous (deriv (DT4_stek F ε)) := by
  have e : deriv (DT4_stek F ε) = fun x => ε⁻¹ * (F (x + ε) - F x) :=
    funext fun x => (DT4_stek_hasDerivAt hF ε x).deriv
  rw [e]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub hF)

theorem DT4_stek_close {K : ℝ≥0} {F : ℝ → ℝ} (hF : LipschitzWith K F) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : |DT4_stek F ε x - F x| ≤ K * ε := by
  have e : DT4_stek F ε x - F x = ε⁻¹ * ∫ t in x..x + ε, (F t - F x) := by
    rw [intervalIntegral.integral_sub (hF.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, DT4_stek,
      add_sub_cancel_left, mul_sub, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hb : ‖∫ t in x..x + ε, (F t - F x)‖ ≤ (K * ε) * |x + ε - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    have h := hF.dist_le_mul t x
    rw [Real.dist_eq, Real.dist_eq] at h
    rw [Real.norm_eq_abs]
    have h' : |t - x| ≤ ε := by
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    exact h.trans (mul_le_mul_of_nonneg_left h' K.2)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hε] at hb
  rw [e, abs_mul, abs_inv, abs_of_pos hε, inv_mul_le_iff₀ hε]
  linarith

/-- The trace commutes with every globally Lipschitz `G`. -/
theorem DT4_trace_comp {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) {K : ℝ≥0} {G : ℝ → ℝ} (hG : LipschitzWith K G)
    (u c : SobolevSpace Ω s)
    (hc : c.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => G (u.value x)) :
    (T c : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => G (T u x) := by
  have key : ∀ m : ℕ, ∀ᵐ x ∂surfaceMeasure Ω,
      |T c x - G (T u x)| ≤ 2 * K * (1 / ((m : ℝ) + 1)) := by
    intro m
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((m : ℝ) + 1)
    obtain ⟨a, hav, hag⟩ := DT4_comp hb (DT4_stek_lip hG hε) u
    have hTa := DT4_comp_C1 hn Ω hb hΩ s T hT (DT4_stek_lip hG hε)
      (DT4_stek_deriv_cont hG.continuous ε) u a hav hag
    have hD : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |(c - a).value x| ≤ K * ε := by
      filter_upwards [DT4_value_sub c a, hc, hav] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, abs_sub_comm]
      exact DT4_stek_close hG hε _
    have hTD := DT4_abs_le hn Ω hb hΩ s T hT (c - a) (by positivity) hD
    rw [map_sub] at hTD
    filter_upwards [hTD, Lp.coeFn_sub (T c) (T a), hTa] with x h1 h2 h3
    rw [h2, Pi.sub_apply, h3] at h1
    have h4 := DT4_stek_close hG hε (T u x)
    calc |T c x - G (T u x)|
        = |(T c x - DT4_stek G ε (T u x)) + (DT4_stek G ε (T u x) - G (T u x))| := by
          ring_nf
      _ ≤ |T c x - DT4_stek G ε (T u x)| + |DT4_stek G ε (T u x) - G (T u x)| :=
          abs_add_le _ _
      _ ≤ K * ε + K * ε := add_le_add h1 h4
      _ = 2 * K * ε := by ring
  rw [← ae_all_iff] at key
  filter_upwards [key] with x hx
  have hlim : Tendsto (fun m : ℕ => 2 * (K : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (K : ℝ))
    rwa [mul_zero] at this
  have h0 : |T c x - G (T u x)| ≤ 0 := ge_of_tendsto' hlim hx
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- The clamped square `t ↦ (max (-2M) (min (2M) t))²`, a Lipschitz extension of `t²` from
`[-2M, 2M]`. -/
noncomputable def DT4_sq (M : ℝ) (t : ℝ) : ℝ :=
  (max (-(2 * M)) (min (2 * M) t)) ^ 2

theorem DT4_sq_lip {M : ℝ} (hM : 0 ≤ M) : LipschitzWith (Real.toNNReal (4 * M)) (DT4_sq M) := by
  have hc : LipschitzWith 1 fun t : ℝ => max (-(2 * M)) (min (2 * M) t) :=
    (LipschitzWith.id.const_min (2 * M)).const_max (-(2 * M))
  have hb : ∀ t, |max (-(2 * M)) (min (2 * M) t)| ≤ 2 * M := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, DT4_sq, DT4_sq,
    sq_sub_sq, abs_mul]
  have h1 := hc.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
  have h2 := (abs_add_le (max (-(2 * M)) (min (2 * M) x)) (max (-(2 * M)) (min (2 * M) y))).trans
    (add_le_add (hb x) (hb y))
  exact (mul_le_mul h2 h1 (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem DT4_sq_eq {M t : ℝ} (ht : |t| ≤ 2 * M) : DT4_sq M t = t ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [DT4_sq, min_eq_right h2, max_eq_right h1]

end DT4Helpers

/-- For a globally Lipschitz `F : ℝ → ℝ` and `u ∈ W^{1,s}(Ω)`, every class `w` with value
`F ∘ u` has trace `F ∘ Tr u` `σ`-a.e.. -/
theorem trace_lipschitz_comp {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) {K : ℝ≥0} {F : ℝ → ℝ} (hF : LipschitzWith K F)
    (u w : SobolevSpace Ω s)
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => F (u.value x)) :
    (T w : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => F (T u x) := by
  exact DT4_trace_comp hn Ω hb hΩ s T hT hF u w hw

/-- For bounded `u, v ∈ W^{1,s}(Ω)`, every class `w` with value `u v` has trace `Tr u · Tr v`
`σ`-a.e., including `s = 1`. -/
theorem trace_bounded_mul {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) (u v w : SobolevSpace Ω s)
    (hu : MemLp (⇑u.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hv : MemLp (⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => u.value x * v.value x) :
    (T w : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] fun x => T u x * T v x := by
  obtain ⟨Mu, hMu0, hMu⟩ := DT4_ae_bound hu
  obtain ⟨Mv, hMv0, hMv⟩ := DT4_ae_bound hv
  set M := max Mu Mv
  have hM0 : 0 ≤ M := le_max_of_le_left hMu0
  have hBu : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |u.value x| ≤ M := by
    filter_upwards [hMu] with x hx using hx.trans (le_max_left _ _)
  have hBv : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), |v.value x| ≤ M := by
    filter_upwards [hMv] with x hx using hx.trans (le_max_right _ _)
  have hTu := DT4_abs_le hn Ω hb hΩ s T hT u hM0 hBu
  have hTv := DT4_abs_le hn Ω hb hΩ s T hT v hM0 hBv
  have hq := DT4_sq_lip hM0
  obtain ⟨cp, hcp, -⟩ := DT4_comp hb hq (u + v)
  obtain ⟨cm, hcm, -⟩ := DT4_comp hb hq (u - v)
  have hTp := DT4_trace_comp hn Ω hb hΩ s T hT hq (u + v) cp hcp
  have hTm := DT4_trace_comp hn Ω hb hΩ s T hT hq (u - v) cm hcm
  set P : SobolevSpace Ω s := (1 / 4 : ℝ) • (cp - cm)
  have hP : P.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u.value x * v.value x := by
    filter_upwards [DT4_value_smul (1 / 4 : ℝ) (cp - cm), DT4_value_sub cp cm, hcp, hcm,
      DT4_value_add u v, DT4_value_sub u v, hBu, hBv] with x e1 e2 e3 e4 e5 e6 b1 b2
    rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4, e5, e6, Pi.add_apply, Pi.sub_apply,
      DT4_sq_eq, DT4_sq_eq, smul_eq_mul]
    · ring
    · exact (abs_sub _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)
  have hTw := trace_ae_eq_of_value_ae_eq hn Ω hb hΩ s s T hT T hT w P (hw.trans hP.symm)
  filter_upwards [hTw, Lp.coeFn_smul (1 / 4 : ℝ) (T (cp - cm)), Lp.coeFn_sub (T cp) (T cm),
    hTp, hTm, Lp.coeFn_add (T u) (T v), Lp.coeFn_sub (T u) (T v), hTu, hTv]
    with x e1 e2 e3 e4 e5 e6 e7 b1 b2
  rw [e1, map_smul, e2, Pi.smul_apply, map_sub, e3, Pi.sub_apply, e4, e5, map_add, map_sub, e6,
    e7, Pi.add_apply, Pi.sub_apply, DT4_sq_eq, DT4_sq_eq, smul_eq_mul]
  · ring
  · exact (abs_sub _ _).trans (by linarith)
  · exact (abs_add_le _ _).trans (by linarith)

end PLaplace

end
