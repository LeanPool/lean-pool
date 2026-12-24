/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Initial traces by positive functionals on compactly supported tests

One strictly positive continuous weight with bounded moments suffices for
vague subsequential compactness in the form of an ultrafilter limit.
A second weight controls escape of mass for a noncompact test function.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped CompactlySupported

namespace LiYau.InitialTrace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] {μ : Measure X} {ι : Type*} {u : ι → X → ℝ}


/-- Pair a time slice with a test function, using the reference measure. -/
noncomputable def test (μ : Measure X) (u : ι → X → ℝ) (f : X → ℝ) (i : ι) :=
  ∫ z, f z * u i z ∂μ

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
lemma dominated {p : X → ℝ} (hc : Continuous p) (hp : ∀ z, 0 < p z)
    (f : C_c(X, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C * p z := by
  have supportCompact : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨B, hB⟩ := supportCompact.exists_bound_of_continuousOn
    (f.continuous.div hc (fun z => (hp z).ne')).continuousOn
  refine ⟨|B|,abs_nonneg _,fun z => ?_⟩
  by_cases hz : f z = 0
  · rw [hz,abs_zero]; exact mul_nonneg (abs_nonneg _) (hp z).le
  have h := hB z (subset_tsupport _ hz)
  rw [Real.norm_eq_abs,Pi.div_apply,abs_div,abs_of_pos (hp z)] at h
  exact (div_le_iff₀ (hp z)).mp (h.trans (le_abs_self _))

theorem extract (F : Ultrafilter ι) {p : X → ℝ} (hc : Continuous p) (hp : ∀ z, 0 < p z)
    (hu : ∀ᶠ i in F.toFilter, Measurable (u i) ∧ ∀ z, 0 ≤ u i z)
    (hi : ∀ᶠ i in F.toFilter, Integrable (fun z => p z * u i z) μ)
    {b : ℝ} (hb : ∀ᶠ i in F.toFilter, test μ u p i ≤ b) :
    ∃ ν : Measure X, ν.Regular ∧ ∀ f : C_c(X, ℝ),
      (∀ᶠ i in F.toFilter, Integrable (fun z => f z * u i z) μ) ∧
      Tendsto (test μ u f) F.toFilter (𝓝 (∫ z, f z ∂ν)) := by
  let L := fun f : C_c(X, ℝ) => limUnder F.toFilter (test μ u f)
  have aux (f : C_c(X, ℝ)) :
      (∀ᶠ i in F.toFilter, Integrable (fun z => f z * u i z) μ) ∧
      Tendsto (test μ u f) F.toFilter (𝓝 (L f)) := by
    obtain ⟨C,hC0,hC⟩ := dominated hc hp f
    have h : ∀ᶠ i in F.toFilter, Integrable (fun z => f z * u i z) μ ∧
        |test μ u f i| ≤ C*b := by
      filter_upwards [hu,hi,hb] with i hui hii hbi
      have hd : ∀ z, ‖f z * u i z‖ ≤ C * (p z * u i z) := fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hui.2 z), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC z) (hui.2 z)
      have hint := (hii.const_mul C).mono' (f.continuous.measurable.mul hui.1).aestronglyMeasurable
        (Eventually.of_forall hd)
      refine ⟨hint,?_⟩
      rw [← Real.norm_eq_abs, test]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono hint.norm (hii.const_mul C) hd).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hbi (by positivity)
    have hm : (F.map (test μ u f)).toFilter ≤ 𝓟 (Icc (-(C*b)) (C*b)) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact h.mono fun i h' => abs_le.mp h'.2
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
    exact ⟨h.mono fun _ h' => h'.1, tendsto_nhds_limUnder ⟨a,ha⟩⟩
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (aux (f+g)).2
      refine ((aux f).2.add (aux g).2).congr' ?_
      filter_upwards [(aux f).1,(aux g).1] with i hf hg
      simp only [test, CompactlySupportedContinuousMap.add_apply, add_mul, integral_add hf hg]
    map_smul' := by
      intro c f
      simp only [RingHom.id_apply, smul_eq_mul]
      apply tendsto_nhds_unique (aux (c • f)).2
      refine ((aux f).2.const_mul c).congr' (Eventually.of_forall fun i => ?_)
      simp [test, mul_assoc, integral_const_mul]
    monotone' := by
      intro f g h
      refine le_of_tendsto_of_tendsto (aux f).2 (aux g).2 ?_
      filter_upwards [hu,(aux f).1,(aux g).1] with i hi' hf hg
      exact integral_mono hf hg fun z => mul_le_mul_of_nonneg_right (h z) (hi'.2 z)
  }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance,fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact aux f

omit [ProperSpace X] in
/-- The noncompact test p is recovered using compact tests (p - εq)₊.
This also proves integrability, so a divergent Bochner integral cannot be
mistaken for a zero moment. -/
theorem recover {F : Filter ι} [F.NeBot] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (htrace : ∀ f : C_c(X, ℝ), (∀ᶠ i in F, Integrable (fun z => f z * u i z) μ) ∧
      Tendsto (test μ u f) F (𝓝 (∫ z, f z ∂ν)))
    (hu : ∀ᶠ i in F, ∀ z, 0 ≤ u i z)
    {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z)
    (hc : ∀ ε : ℝ, 0 < ε → HasCompactSupport (fun z => max (p z - ε*q z) 0))
    (hi : ∀ᶠ i in F, Integrable (fun z => p z * u i z) μ)
    (hj : ∀ᶠ i in F, Integrable (fun z => q z * u i z) μ)
    {a b : ℝ} (ha : Tendsto (test μ u p) F (𝓝 a)) (hb : Tendsto (test μ u q) F (𝓝 b)) :
    Integrable p ν ∧ (∫ z, p z ∂ν) = a := by
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he0 (n : ℕ) : 0 < e n := by unfold e; positivity
  let f : ℕ → C_c(X, ℝ) := fun n =>
    ⟨⟨fun z => max (p z - e n*q z) 0, by fun_prop⟩, hc _ (he0 n)⟩
  have hf0 (n : ℕ) (z : X) : 0 ≤ f n z := le_max_right _ _
  have hfp (n : ℕ) (z : X) : f n z ≤ p z :=
    max_le (sub_le_self _ (mul_nonneg (he0 n).le (hq0 z))) (hp0 z)
  have hlim (z : X) : Tendsto (fun n => f n z) atTop (𝓝 (p z)) := by
    have hh := (tendsto_const_nhds (x := p z) |>.sub (he.mul_const (q z))).max
      (tendsto_const_nhds (x := (0:ℝ)))
    change Tendsto (fun n => max (p z - e n*q z) 0) atTop (𝓝 (p z))
    simpa! only [zero_mul,sub_zero,max_eq_left (hp0 z)] using hh
  have hupper (n : ℕ) : (∫ z, f n z ∂ν) ≤ a := by
    refine le_of_tendsto_of_tendsto (htrace (f n)).2 ha ?_
    filter_upwards [hu,hi,(htrace (f n)).1] with i hui hii hfi
    exact integral_mono hfi hii fun z => mul_le_mul_of_nonneg_right (hfp n z) (hui z)
  have hbound : (∫⁻ z, ENNReal.ofReal (p z) ∂ν) ≤ ENNReal.ofReal a := by
    have hl (z : X) : ENNReal.ofReal (p z) = liminf (fun n => ENNReal.ofReal (f n z)) atTop :=
      (ENNReal.tendsto_ofReal (hlim z)).liminf_eq.symm
    simp_rw [hl]
    refine (lintegral_liminf_le (μ := ν) (u := atTop)
      (f := fun n z => ENNReal.ofReal (f n z))
      (fun n => ENNReal.measurable_ofReal.comp (f n).continuous.measurable)).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro r hr
    obtain ⟨n,hn⟩ := hr.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (f n).integrable
      (Eventually.of_forall (hf0 n))]
    exact ENNReal.ofReal_le_ofReal (hupper n)
  have hint : Integrable p ν :=
    ⟨hp.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp0)).mpr
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have ht : Tendsto (fun n => ∫ z, f n z ∂ν) atTop (𝓝 (∫ z, p z ∂ν)) :=
    tendsto_integral_of_dominated_convergence p
      (fun n => (f n).continuous.aestronglyMeasurable) hint
      (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hf0 n z)]; exact hfp n z)
      (Eventually.of_forall hlim)
  refine ⟨hint,le_antisymm (le_of_tendsto' ht hupper) ?_⟩
  have low (n : ℕ) : a - e n*b ≤ ∫ z, f n z ∂ν := by
    refine le_of_tendsto_of_tendsto (ha.sub (hb.const_mul (e n))) (htrace (f n)).2 ?_
    filter_upwards [hu,hi,hj,(htrace (f n)).1] with i hui hii hji hfi
    simp only [test]
    rw [← integral_const_mul, ← integral_sub hii (hji.const_mul _)]
    refine integral_mono (hii.sub' (hji.const_mul _)) hfi fun z => ?_
    dsimp only
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hui z)
  simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (he.mul_const b)) ht low

end LiYau.InitialTrace
