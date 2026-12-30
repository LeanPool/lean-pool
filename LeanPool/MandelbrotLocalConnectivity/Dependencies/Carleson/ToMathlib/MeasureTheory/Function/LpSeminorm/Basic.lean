/-
Copyright (c) 2026 Carleson project contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carleson project contributors
-/
-- Adapted from the Carleson project via Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.Carleson.ToMathlib.Misc

/-! # Estimates for extended Lp seminorms -/

public section -- for iSup_rpow

-- Upstreaming status: lemmas seem useful (mostly minor modifications of mathlib),
-- a lot is ready to go already

open MeasureTheory Set
open scoped ENNReal

variable {α ε E F G : Type*} {m m0 : MeasurableSpace α} {p : ℝ≥0∞} {q : ℝ} {μ ν : Measure α}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [ENorm ε]

namespace MeasureTheory

section Zero

variable {ε : Type*} [TopologicalSpace ε]

lemma eLpNorm_zero_of_ae_zero' [ESeminormedAddMonoid ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (h : eNorm ∘ f =ᵐ[μ] 0) :
    eLpNorm f p μ = 0 :=
  eLpNorm_zero_of_ae_eNorm_zero' hf h

lemma eLpNorm_zero_of_ae_zero [ENormedAddMonoid ε] {f : α → ε} (h : f =ᵐ[μ] 0) :
    eLpNorm f p μ = 0 := by
  rw [eLpNorm_congr_ae h, eLpNorm_zero]

end Zero

section MapMeasure

variable {β : Type*} {mβ : MeasurableSpace β} {f : α → β} {g : β → E}

-- replace the unprimed mathlib version
theorem eLpNormEssSup_map_measure' [MeasurableSpace E] [OpensMeasurableSpace E]
    (hg : AEMeasurable g (Measure.map f μ)) (hf : AEMeasurable f μ) :
    eLpNormEssSup g (Measure.map f μ) = eLpNormEssSup (g ∘ f) μ :=
  essSup_map_measure hg.eNorm hf

-- replace the unprimed mathlib version
theorem eLpNorm_map_measure' [MeasurableSpace E] [OpensMeasurableSpace E]
    (hg : AEMeasurable g (Measure.map f μ)) (hf : AEMeasurable f μ) :
    eLpNorm g p (Measure.map f μ) = eLpNorm (g ∘ f) p μ := by
  by_cases hgs : AEStronglyMeasurable g (Measure.map f μ)
  · exact eLpNorm_map_measure hgs hf
  · rw [eLpNorm_of_not_aestronglyMeasurable hgs, eLpNorm_of_not_aestronglyMeasurable]
    -- a separable a.e. range of `g ∘ f` gives a separable a.e. range of `g`
    intro hgf
    apply hgs
    obtain ⟨t, ht, hgt⟩ := hgf.isSeparable_ae_range
    have hclos : MeasurableSet (closure t) := isClosed_closure.measurableSet
    have h1 : ∀ᵐ y ∂(Measure.map f μ), g y ∈ closure t := by
      rw [ae_iff]
      have hn : NullMeasurableSet {y | g y ∉ closure t} (Measure.map f μ) :=
        hg.nullMeasurable hclos.compl
      rw [Measure.map_apply₀ hf hn, ← nonpos_iff_eq_zero]
      refine (measure_mono_null (t := {x | (g ∘ f) x ∉ t}) (fun x hx hxt ↦ ?_) hgt).le
      exact hx (subset_closure hxt)
    have hb : @AEMeasurable β E (borel E) mβ g (Measure.map f μ) :=
      ⟨hg.mk g, hg.measurable_mk.mono le_rfl OpensMeasurableSpace.borel_le, hg.ae_eq_mk⟩
    exact (@aestronglyMeasurable_iff_aemeasurable_separable β E _ mβ (Measure.map f μ) g _
      (borel E) (@BorelSpace.mk E _ (borel E) rfl)).2 ⟨hb, closure t, ht.closure, h1⟩

-- replace the unprimed version
theorem eLpNorm_comp_measurePreserving' {ν : Measure β} [MeasurableSpace E]
    [OpensMeasurableSpace E] (hg : AEMeasurable g ν) (hf : MeasurePreserving f μ ν) :
    eLpNorm (g ∘ f) p μ = eLpNorm g p ν :=
  Eq.symm <| hf.map_eq ▸ eLpNorm_map_measure' (hf.map_eq ▸ hg) hf.aemeasurable

end MapMeasure

section Suprema

theorem eLpNormEssSup_iSup {α : Type*} {ι : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} (f : ι → α → ℝ≥0∞) :
    eLpNormEssSup (fun x => ⨆ n, f n x) μ = ⨆ n, eLpNormEssSup (f n) μ := by
  simp_rw [eLpNormEssSup, essSup_eq_sInf, eNorm_eq_self]
  apply le_antisymm
  · apply sInf_le
    simp only [mem_ofPred_eq]
    apply nonpos_iff_eq_zero.mp
    calc
    _ ≤ μ (⋃ i, {x | ⨆ n, sInf {a | μ {x | a < f n x} = 0} < f i x}) := by
      refine measure_mono fun x hx ↦ mem_iUnion.mpr ?_
      simp only [mem_ofPred_eq] at hx
      exact lt_iSup_iff.mp hx
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' i, μ {x | sInf {a | μ {x | a < f i x} = 0} < f i x} := by
      gcongr with i; apply le_iSup _ i
    _ ≤ ∑' i, μ {x | eLpNormEssSup (f i) μ < ‖f i x‖ₑ} := by
      gcongr with i
      · rw [eLpNormEssSup, essSup_eq_sInf]; rfl
      · simp
    _ = ∑' i, 0 := by congr with i; exact meas_eLpNormEssSup_lt
    _ = 0 := by simp
  · refine iSup_le fun i ↦ le_sInf fun b hb ↦ sInf_le ?_
    simp only [mem_ofPred_eq] at hb ⊢
    exact nonpos_iff_eq_zero.mp <|le_of_le_of_eq
        (measure_mono fun ⦃x⦄ h ↦ lt_of_lt_of_le h (le_iSup (fun i ↦ f i x) i)) hb

-- XXX: why does the lemma before assume a countable indexing type and this work with ℕ?
-- make consistent!
/-- Monotone convergence applied to eLpNorms. AEMeasurable variant.
  Possibly imperfect hypotheses, particularly on `p`. Note that for `p = ∞` the stronger
  statement in `eLpNormEssSup_iSup` holds. -/
theorem eLpNorm_iSup' {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (h_mono : ∀ᵐ x ∂μ, Monotone fun n => f n x) :
    eLpNorm (fun x => ⨆ n, f n x) p μ = ⨆ n, eLpNorm (f n) p μ :=
  by
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ := (hf n).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun x => ⨆ n, f n x) μ :=
    (AEMeasurable.iSup hf).aestronglyMeasurable
  simp only [eLpNorm, hm, hm', ite_true]
  split_ifs with hp hp'
  · simp
  · apply eLpNormEssSup_iSup
  · unfold eLpNorm'
    have := ENNReal.toReal_pos hp hp'
    rw [← iSup_rpow (by positivity), ← lintegral_iSup']
    · congr 2 with a; rw [← iSup_rpow (by positivity)]; simp
    · fun_prop
    · filter_upwards [h_mono] with a ha m n hmn
      beta_reduce; gcongr; simp only [eNorm_eq_self]; apply ha hmn

end Suprema

section Indicator

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
  {c : ε} {s : Set α}
  {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε']

--complements the mathlib lemma eLpNormEssSup_indicator_const_eq
lemma eLpNormEssSup_indicator_const_eq' {s : Set α} {c : ε} (hμs : μ s = 0) :
    eLpNormEssSup (s.indicator fun _ : α => c) μ = 0 := by
  apply ENNReal.essSup_eq_zero_iff.2
  rw [← compl_compl s, ← mem_ae_iff] at hμs
  filter_upwards [hμs]
  intro a ha
  rw [Set.indicator_of_notMem ha, eNorm_zero, Pi.zero_apply]

end Indicator

section ENormSMulClass

open Filter

variable {𝕜 : Type*} --[NormedRing 𝕜]
  {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [SMul NNReal ε] [ENorm 𝕜]
  [ENormSMulClass NNReal ε]
  {c : NNReal} {f : α → ε}

theorem eLpNorm'_const_smul_le'' (hq : 0 < q) : eLpNorm' (c • f) q μ ≤ ‖c‖ₑ * eLpNorm' f q μ :=
  eLpNorm'_le_nnreal_smul_eLpNorm'_of_ae_le_mul'
    (Eventually.of_forall fun _ ↦ le_of_eq (eNorm_smul ..)) hq

theorem eLpNormEssSup_const_smul_le'' : eLpNormEssSup (c • f) μ ≤ ‖c‖ₑ * eLpNormEssSup f μ :=
  eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul'
    (Eventually.of_forall fun _ => by simp [eNorm_smul])

theorem eLpNorm_const_smul_le'' [ContinuousConstSMul NNReal ε] (hf : AEStronglyMeasurable f μ) :
    eLpNorm (c • f) p μ ≤ ‖c‖ₑ * eLpNorm f p μ :=
  eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (hf.const_smul c)
    (Eventually.of_forall fun _ => le_of_eq (eNorm_smul ..)) _

theorem MemLp.const_smul'' [ContinuousConstSMul NNReal ε] (hf : MemLp f p μ) :
    MemLp (c • f) p μ :=
  hf.of_eNorm_le_mul (c := c) (hf.aestronglyMeasurable.const_smul c)
    (Eventually.of_forall fun _ => le_of_eq (eNorm_smul ..))

theorem MemLp.const_mul'' [ContinuousConstSMul NNReal ε] (hf : MemLp f p μ) :
    MemLp (fun x => c • f x) p μ :=
  hf.const_smul''

end ENormSMulClass

section Lp

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

lemma MemLp.eLpNormEssSup_lt_top {f : α → ε} (hu : MemLp f ⊤ μ) :
    eLpNormEssSup f μ < ⊤ := by
  exact eLpNormEssSup_le_eLpNorm_top.trans_lt hu.eLpNorm_lt_top

end Lp

end MeasureTheory
