/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Traces at two exponents

`trace_ae_eq_of_value_ae_eq`: on a bounded Lipschitz domain, traces at two finite exponents
`s, t ≥ 1` of Sobolev classes with a.e. equal values agree `σ`-a.e.

Route. By symmetry `s ≤ t` (`DT3_le`). Ambient smooth density gives smooth compactly supported `φ
j` whose graph
elements `w j` converge to `v` in `W^{1,t}(Ω)`. On the finite measure `volume.restrict Ω` each
`w j` defines a class `w' j ∈ W^{1,s}(Ω)` with the same value and gradient (`DT3_lower`), and
`w' j → u` in `W^{1,s}(Ω)` (`DT3_tendsto_Lp`, `DT3_tendsto_sobolev`), since `u` and `v` have the
same value and hence the same weak gradient (`DT3_grad_ae_eq`, by the closed Sobolev graph
theorem's `weakGradient_ae_eq`).
Both trace operators send `w' j`, `w j` to `φ j` `σ`-a.e., since `φ j` is continuous. Convergence
in `Lˢ(σ)` and in `Lᵗ(σ)` gives convergence in `σ`-measure, whose limits are unique a.e.; so no
finiteness of `σ` is needed.
-/

public section

open MeasureTheory
open scoped ContDiff NNReal

namespace PLaplace

section DT3Helpers

open Filter Topology
open scoped ENNReal

/-- Lebesgue measure restricted to a bounded set is finite. -/
theorem DT3_finite {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

/-- On a bounded `Ω`, a class of `W^{1,t}(Ω)` defines a class of `W^{1,s}(Ω)`, `s ≤ t`, with the
same value and gradient. -/
theorem DT3_lower {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s t : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    (hst : s ≤ t) (w : SobolevSpace Ω t) :
    ∃ w' : SobolevSpace Ω s, w'.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value ∧
      w'.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.grad := by
  have := DT3_finite hb
  have hle : ENNReal.ofReal s ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hst
  have hv : MemLp (⇑w.value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).mono_exponent hle
  have hg : MemLp (⇑w.grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp w.grad).mono_exponent hle
  have hw : HasWeakGradient Ω (⇑w.value) (fun x i => w.grad x i) := w.2
  have hW : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    refine hasWeakGradient_congr_components hv.coeFn_toLp.symm (fun i => ?_) hw
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  exact ⟨⟨WithLp.toLp (ENNReal.ofReal s) (hv.toLp _, hg.toLp _), hW⟩, hv.coeFn_toLp,
    hg.coeFn_toLp⟩

/-- On a finite measure, convergence in `Lᵠ` passes to a.e. equal classes in `Lᵖ`, `p ≤ q`. -/
theorem DT3_tendsto_Lp {n : ℕ} {E : Type*} [NormedAddCommGroup E] {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {a : ℕ → Lp E q μ} {b : Lp E q μ} {a' : ℕ → Lp E p μ} {b' : Lp E p μ}
    (ha : ∀ j, a' j =ᵐ[μ] a j) (hb : b' =ᵐ[μ] b) (h : Tendsto a atTop (𝓝 b)) :
    Tendsto a' atTop (𝓝 b') := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h ⊢
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hex : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with hq | hq
    · simp [hq]
    · have hp0 : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (ne_top_of_le_ne_top hq hpq)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono hq hpq)
  have hC : μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hex (measure_ne_top μ _)
  have hlim := ENNReal.Tendsto.mul_const h (Or.inr hC)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun j => ?_
  have he : (⇑(a' j) - ⇑b' : (Fin n → ℝ) → E) =ᵐ[μ] ⇑(a j) - ⇑b := by
    filter_upwards [ha j, hb] with x hx hx'
    simp only [Pi.sub_apply, hx, hx']
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    ((Lp.aestronglyMeasurable (a j)).sub (Lp.aestronglyMeasurable b))

/-- Convergence in `W^{1,s}(Ω)` from convergence of values and gradients. -/
theorem DT3_tendsto_sobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {w : ℕ → SobolevSpace Ω s} {w₀ : SobolevSpace Ω s}
    (hV : Tendsto (fun j => (w j).value) atTop (𝓝 w₀.value))
    (hG : Tendsto (fun j => (w j).grad) atTop (𝓝 w₀.grad)) :
    Tendsto w atTop (𝓝 w₀) := by
  rw [tendsto_subtype_rng]
  exact ((WithLp.prod_continuous_toLp (ENNReal.ofReal s) _ _).tendsto
    (w₀.value, w₀.grad)).comp (hV.prodMk_nhds hG)

/-- Convergence in `W^{1,s}(Ω)` gives convergence of the values. -/
theorem DT3_tendsto_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {w : ℕ → SobolevSpace Ω s} {w₀ : SobolevSpace Ω s}
    (h : Tendsto w atTop (𝓝 w₀)) : Tendsto (fun j => (w j).value) atTop (𝓝 w₀.value) :=
  ((continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _)).comp
    continuous_subtype_val).continuousAt.tendsto.comp h

/-- Convergence in `W^{1,s}(Ω)` gives convergence of the gradients. -/
theorem DT3_tendsto_grad {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {w : ℕ → SobolevSpace Ω s} {w₀ : SobolevSpace Ω s}
    (h : Tendsto w atTop (𝓝 w₀)) : Tendsto (fun j => (w j).grad) atTop (𝓝 w₀.grad) :=
  ((continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _)).comp
    continuous_subtype_val).continuousAt.tendsto.comp h

/-- Classes at two exponents with a.e. equal values have a.e. equal gradients. -/
theorem DT3_grad_ae_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s t : ℝ} [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    (u : SobolevSpace Ω s) (v : SobolevSpace Ω t)
    (h : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) :
    u.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.grad := by
  have := DT3_finite hb
  have hs : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := Fact.out
  have ht : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := Fact.out
  have hu : HasWeakGradient Ω (⇑u.value) (fun x i => u.grad x i) := u.2
  have hv : HasWeakGradient Ω (⇑v.value) (fun x i => v.grad x i) := v.2
  have hug : ∀ i, MemLp (fun x => u.grad x i) (ENNReal.ofReal s)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp u.grad)
  have hvg : ∀ i, MemLp (fun x => v.grad x i) (ENNReal.ofReal t)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp v.grad)
  have hG := weakGradient_ae_eq (Ω := Ω) (G := fun x i => u.grad x i)
    (H := fun x i => v.grad x i)
    (fun i => IntegrableOn.locallyIntegrableOn (MemLp.integrable hs (hug i)))
    (fun i => IntegrableOn.locallyIntegrableOn (MemLp.integrable ht (hvg i)))
    (fun i ψ hψ hψc hψΩ => by
      obtain ⟨-, -, e1⟩ := hu i ψ hψ hψc hψΩ
      obtain ⟨-, -, e2⟩ := hv i ψ hψ hψc hψΩ
      have e : ∫ x in (Ω : Set (Fin n → ℝ)), u.value x * fderiv ℝ ψ x (Pi.single i 1) =
          ∫ x in (Ω : Set (Fin n → ℝ)), v.value x * fderiv ℝ ψ x (Pi.single i 1) := by
        refine integral_congr_ae ?_
        filter_upwards [h] with x hx
        rw [hx]
      linarith)
  filter_upwards [hG] with x hx
  exact PiLp.ext fun i => congrFun hx i

/-- The statement for `s ≤ t`. -/
theorem DT3_le {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s t : ℝ) [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T)
    (T' : SobolevSpace Ω t →L[ℝ] Lp ℝ (ENNReal.ofReal t) (surfaceMeasure Ω))
    (hT' : IsTraceOperator hn Ω hb hΩ t T') (hst : s ≤ t) (u : SobolevSpace Ω s)
    (v : SobolevSpace Ω t)
    (h : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) :
    (T u : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] T' v := by
  have := DT3_finite hb
  have hle : ENNReal.ofReal s ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hst
  obtain ⟨φ, _, _, w, hφ, -, -, hw, -⟩ := exists_ambient_smooth_approx Ω hb hΩ t v
  choose w' hw'v hw'g using fun j => DT3_lower hb hst (w j)
  have hU : Tendsto w' atTop (𝓝 u) :=
    DT3_tendsto_sobolev (DT3_tendsto_Lp hle hw'v h (DT3_tendsto_value hw))
      (DT3_tendsto_Lp hle hw'g (DT3_grad_ae_eq hb u v h) (DT3_tendsto_grad hw))
  have h1 : TendstoInMeasure (surfaceMeasure Ω) (fun j => ⇑(T (w' j))) atTop ⇑(T u) :=
    tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto u).comp hU)
  have h2 : TendstoInMeasure (surfaceMeasure Ω) (fun j => ⇑(T' (w j))) atTop ⇑(T' v) :=
    tendstoInMeasure_of_tendsto_Lp ((T'.continuous.tendsto v).comp hw)
  have e : ∀ j, ⇑(T (w' j)) =ᵐ[surfaceMeasure Ω] ⇑(T' (w j)) := fun j => by
    have hc : ContinuousOn (φ j) (closure (Ω : Set (Fin n → ℝ))) :=
      (hφ j).1.continuous.continuousOn
    exact (hT (w' j) (φ j) hc ((hw'v j).trans (hφ j).2.2.2.2.1)).trans
      (hT' (w j) (φ j) hc (hφ j).2.2.2.2.1).symm
  exact tendstoInMeasure_ae_unique (h1.congr_left e) h2

end DT3Helpers

/-- Traces at two finite exponents `s, t ≥ 1` of classes with a.e. equal values agree
`σ`-a.e.. -/
theorem trace_ae_eq_of_value_ae_eq {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s t : ℝ) [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T)
    (T' : SobolevSpace Ω t →L[ℝ] Lp ℝ (ENNReal.ofReal t) (surfaceMeasure Ω))
    (hT' : IsTraceOperator hn Ω hb hΩ t T') (u : SobolevSpace Ω s) (v : SobolevSpace Ω t)
    (h : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value) :
    (T u : (Fin n → ℝ) → ℝ) =ᵐ[surfaceMeasure Ω] T' v := by
  rcases le_total s t with hst | hts
  · exact DT3_le hn Ω hb hΩ s t T hT T' hT' hst u v h
  · exact (DT3_le hn Ω hb hΩ t s T' hT' T hT hts v u h.symm).symm

end PLaplace

end
