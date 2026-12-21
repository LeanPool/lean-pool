/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity and probabilistic transfer for Kolmogorov–Chentsov

Tools for `thm:KC`: extend bounds from dense sets, deduce convergence in measure from
vanishing moments, identify continuous limits, and turn a power modulus into uniform
continuity. The limit-identification helper uses a subsequence and allows arbitrary measures.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Transfer an upper bound from the dense part of an open set by continuity
(`thm:KC`, off-diagonal transfer in `kolm-c-4`). -/
theorem le_of_continuousOn_of_dense {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : Dense D) {F : X → ℝ≥0∞} (hF : ContinuousOn F U) {c : ℝ≥0∞}
    (hc : ∀ x ∈ U ∩ D, F x ≤ c) {x : X} (hx : x ∈ U) : F x ≤ c := by
  have hcl : x ∈ closure (U ∩ D) := hD.open_subset_closure_inter hU hx
  have hcw : ContinuousWithinAt F (U ∩ D) x := (hF x hx).mono Set.inter_subset_left
  have hmem := hcw.mem_closure_image hcl
  have hsub : closure (F '' (U ∩ D)) ⊆ Set.Iic c :=
    closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy) isClosed_Iic
  exact hsub hmem

/-- Vanishing positive moments imply convergence in measure by Markov's inequality
(`thm:KC(b)`). -/
theorem tendstoInMeasure_of_lintegral_rpow {S Ω : Type*} [PseudoEMetricSpace S]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ℕ → Ω → S} {Z₀ : Ω → S}
    (hm : ∀ n, AEMeasurable (fun ω => edist (Z n ω) (Z₀ ω)) μ) {ν : ℝ} (hν : 0 < ν)
    (h : Tendsto (fun n => ∫⁻ ω, edist (Z n ω) (Z₀ ω) ^ ν ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ Z atTop Z₀ := by
  apply tendstoInMeasure_of_ne_top
  intro ε hε hεtop
  -- Markov bounds the tail by the moment divided by the fixed positive threshold power.
  have hp : ε ^ ν ≠ 0 := (ENNReal.rpow_pos hε hεtop).ne'
  have hpt : ε ^ ν ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hε.ne' hεtop
  have hd := ENNReal.Tendsto.div_const h (Or.inr hp)
  rw [ENNReal.zero_div] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => zero_le) ?_
  intro n
  exact (measure_mono (fun ω hω => ENNReal.rpow_le_rpow hω hν.le)).trans
    (meas_ge_le_lintegral_div ((hm n).pow_const ν) hp hpt)

/-- Identify a continuous limit with a limit in measure when the processes agree along
the approximating sequence (`thm:KC(b)`, general subsequence helper). -/
theorem ae_eq_of_tendstoInMeasure_of_continuous {T S Ω : Type*} [TopologicalSpace T]
    [MetricSpace S] [MeasurableSpace Ω] {μ : Measure Ω} {X Y : T → Ω → S}
    (hY : ∀ ω, Continuous fun t => Y t ω) {t : T} {u : ℕ → T}
    (hu : Tendsto u atTop (𝓝 t)) (hYX : ∀ n, ∀ᵐ ω ∂μ, Y (u n) ω = X (u n) ω)
    (hX : TendstoInMeasure μ (fun n => X (u n)) atTop (X t)) :
    ∀ᵐ ω ∂μ, Y t ω = X t ω := by
  -- Pass to an almost-surely convergent subsequence and intersect the countable agreement events.
  obtain ⟨ns, hns, hlim⟩ := hX.exists_seq_tendsto_ae
  have heq : ∀ᵐ ω ∂μ, ∀ n, Y (u n) ω = X (u n) ω := ae_all_iff.mpr hYX
  filter_upwards [heq, hlim] with ω hω hl
  -- Continuity gives the other limit along the same subsequence; metric limits are unique.
  have hy := (hY ω).continuousAt.tendsto.comp (hu.comp hns.tendsto_atTop)
  have hy' : Tendsto (fun n => X (u (ns n)) ω) atTop (𝓝 (Y t ω)) := by
    change Tendsto (fun n => Y (u (ns n)) ω) atTop (𝓝 (Y t ω)) at hy
    simp_rw [hω] at hy
    exact hy
  exact tendsto_nhds_unique hy' hl

/-- A power modulus of positive order implies uniform continuity
(`thm:KC(a)`, preparation for continuous extension). -/
theorem uniformContinuous_of_dist_le_mul_rpow {T S : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace S] {f : T → S} {K r : ℝ} (hr : 0 < r)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y ^ r) : UniformContinuous f := by
  -- Continuity of the scalar modulus at zero supplies a uniform distance threshold.
  have hg : ContinuousAt (fun a : ℝ => K * a ^ r) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 r (Or.inr hr.le))
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  have hd' := hd (x := dist x y) (by simpa only [Real.dist_eq, sub_zero,
    (abs_of_nonneg (dist_nonneg : 0 ≤ dist x y))] using hxy)
  rw [Real.zero_rpow hr.ne', mul_zero] at hd'
  simp only [Real.dist_eq, sub_zero] at hd'
  exact (h x y).trans_lt (lt_of_le_of_lt (le_abs_self _) hd')

end PathLaws

end
