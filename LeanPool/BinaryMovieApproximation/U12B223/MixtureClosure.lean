/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.EndpointMixture
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Exact sequential compact extraction of the exponential overlap
under genuine weak convergence of the dominated finite observed law.
It removes both compactification modes using the true endpoint masses. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem test_integrable (H : FiniteMeasure ℝ≥0∞) (g : ℝ≥0∞ →ᵇ ℝ) :
    Integrable g (H : Measure ℝ≥0∞) :=
  (integrable_const ‖g‖).mono' g.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun s=>g.norm_coe_le_norm s))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem measure_le_of_positive_tests {A B : FiniteMeasure ℝ≥0∞}
    (test : ∀ g : ℝ≥0∞ →ᵇ ℝ, (∀ s,0≤g s)→
      (∫ s,g s ∂(A:Measure ℝ≥0∞))≤∫ s,g s ∂(B:Measure ℝ≥0∞)) :
    (A : Measure ℝ≥0∞)≤(B : Measure ℝ≥0∞) := by
  let μ : Measure ℝ≥0∞ := A
  let ν : Measure ℝ≥0∞ := B
  have Kbound (K : Set ℝ≥0∞) (k : IsCompact K) : μ K≤ν K := by
    refine ENNReal.le_of_forall_pos_le_add (fun ε ep _ht=>?_ )
    obtain ⟨O,inc,op,en⟩:=exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr ep))
    obtain ⟨f,hK,_suppk,hO,hf⟩:=exists_continuousMap_one_of_isCompact_subset_isOpen k op inc
    let g := BoundedContinuousFunction.mkOfCompact f
    have h₁ : ∀ x,K.indicator (fun _=>(1:ℝ)) x≤g x := by
      intro x
      by_cases hx : x∈K
      · rw [indicator_of_mem hx]
        exact (hK hx).symm.le
      · rw [indicator_of_notMem hx]
        exact (hf x).1
    have h₂ : ∀ x,g x≤O.indicator (fun _=>(1:ℝ)) x := by
      intro x
      by_cases hx : x∈O
      · rw [indicator_of_mem hx]
        exact (hf x).2
      · have z : x∉tsupport f := fun zz=>hx (hO zz)
        have y := image_eq_zero_of_notMem_tsupport z
        rw [indicator_of_notMem hx]
        exact y.le
    have q := calc
      μ.real K = ∫ x,K.indicator (fun _=>(1:ℝ)) x ∂μ :=
        (integral_indicator_one k.measurableSet).symm
      _≤∫ x,g x ∂μ := integral_mono (integrable_const _ |>.indicator k.measurableSet)
        (test_integrable A g) h₁
      _≤∫ x,g x ∂ν := test g (fun _=>(hf _).1)
      _≤∫ x,O.indicator (fun _=>(1:ℝ)) x ∂ν :=
        integral_mono (test_integrable B g) (integrable_const _ |>.indicator op.measurableSet) h₂
      _=ν.real O := integral_indicator_one op.measurableSet
    have p : μ K≤ν O := (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp q
    exact p.trans en
  apply Measure.le_iff.mpr
  intro D mD
  rw [mD.measure_eq_iSup_isCompact μ]
  exact iSup_le (fun K=>iSup_le (fun h=>iSup_le (fun k=>(Kbound K k).trans (measure_mono h))))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem weak_domination_pass {An Bn : ℕ → FiniteMeasure ℝ≥0∞} {A B : FiniteMeasure ℝ≥0∞}
    (a : Tendsto An atTop (𝓝 A)) (b : Tendsto Bn atTop (𝓝 B))
    (dom : ∀ᶠ n in atTop, (An n : Measure ℝ≥0∞) ≤ (Bn n : Measure ℝ≥0∞)) :
    (A:Measure ℝ≥0∞)≤(B:Measure ℝ≥0∞) := by
  apply measure_le_of_positive_tests
  intro g gn
  exact le_of_tendsto_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp a g)
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp b g)
    (dom.mono (fun n d=>integral_mono_measure d (Eventually.of_forall gn) (test_integrable
      (Bn n) g)))

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- A genuine selected-overlap compactification step: if the observed
selected measures converge weakly, find a limiting exponential
mixture with domination and proper positive rate support. -/
theorem proper_mixture_subsequence (F : ℕ → FiniteMeasure ℝ≥0∞) (Fl : FiniteMeasure ℝ≥0∞)
    (W : ℕ → FiniteMeasure ℝ≥0∞)
    (conv : Tendsto F atTop (𝓝 Fl)) (mass : ∀ n, (W n).mass ≤ 1)
    (dom : ∀ n, (compactMixture (W n) : Measure ℝ≥0∞) ≤ (F n : Measure ℝ≥0∞))
    (F0 : (Fl : Measure ℝ≥0∞) {0} = 0) (Ft : (Fl : Measure ℝ≥0∞) {∞} = 0) :
    ∃ Wl : FiniteMeasure ℝ≥0∞, Wl.mass≤1 ∧
      (Wl:Measure ℝ≥0∞) {0}=0 ∧ (Wl:Measure ℝ≥0∞) {∞}=0 ∧
      (compactMixture Wl:Measure ℝ≥0∞)≤(Fl:Measure ℝ≥0∞) ∧
      ∃ sub : ℕ→ℕ,StrictMono sub ∧ Tendsto (W∘sub) atTop (𝓝 Wl) ∧
        Tendsto (compactMixture∘W∘sub) atTop (𝓝 (compactMixture Wl)) := by
  let Z (n : ℕ) := ((W n).mass,(W n).normalize)
  let box := (Icc (0:ℝ≥0) 1) ×ˢ (univ : Set (ProbabilityMeasure ℝ≥0∞))
  have BX : IsCompact box := isCompact_Icc.prod isCompact_univ
  have M (n : ℕ) : Z n∈box := ⟨⟨bot_le,mass n⟩,mem_univ _⟩
  obtain ⟨pair,pm,sub,mono,L⟩:=BX.tendsto_subseq M
  let P := pair.1 • pair.2.toFiniteMeasure
  have first := continuous_fst.continuousAt.tendsto.comp L
  have second := (ProbabilityMeasure.toFiniteMeasure_continuous.comp
    continuous_snd).continuousAt.tendsto.comp L
  have convg := first.smul second
  have cp : Tendsto (W∘sub) atTop (𝓝 P) := by
    apply convg.congr
    intro n
    exact (W (sub n)).self_eq_mass_smul_normalize.symm
  have pm' : P.mass≤1 := by
    change (pair.1 • pair.2.toFiniteMeasure) univ ≤ 1
    rw [_root_.smul_apply]
    change pair.1 * pair.2.toFiniteMeasure.mass≤1
    rw [ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
    exact pm.1.2
  have C : Tendsto (compactMixture∘W∘sub) atTop (𝓝 (compactMixture P)) :=
    compactMixture_continuous.continuousAt.tendsto.comp cp
  have D := weak_domination_pass C (conv.comp mono.tendsto_atTop)
    (Eventually.of_forall (fun n=>dom (sub n)))
  have e := proper_dominance_excludes_rates P Fl D F0 Ft
  exact ⟨P,pm',e.1,e.2,D,sub,mono,cp,C⟩

end
end U12B223
