/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini, Aristotle
-/

module

public import Mathlib.Tactic.FunProp
public import LeanPool.ConcentrationInequalities.BennettBernstein

/-!
# Freedman / Bernstein inequality for martingales (adapted sums of sub-gamma increments)

The variance-based (Freedman) martingale tail: a finite adapted sum of conditionally sub-gamma
increments satisfies `P(∑ Yᵢ ≥ ε) ≤ exp(−ε²/(2(∑Vᵢ + cε)))`. Mathlib has Azuma (sub-Gaussian
martingales) but not the sub-gamma / Freedman version. Built on the sub-gamma MGF and Bernstein tail
of `Contrib.BennettBernstein`, with kernel-level tower additivity of the variance factors.

* `Contrib.Freedman.subgamma_bernstein_tail` — the Freedman/Bernstein upper tail.
* The maximal and anytime forms control a crossing at some prefix, with no horizon factor.
* `Contrib.Freedman.Kernel.HasSubgammaMGF` (+ `add_compProd`, `add_of_indep`) — kernel-valued
  sub-gamma MGF with tower additivity.
* `Contrib.Freedman.MeasureSubgammaMGF`, `Contrib.Freedman.HasCondSubgammaMGF` — the measure- and
  conditional-level analogues, and the summation lemma over an adapted sequence.

Sorry-free and axiom-clean `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Contrib.Bennett
open scoped ENNReal NNReal Topology

namespace Contrib.Freedman

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {ν : Measure Ω'} {κ : Kernel Ω' Ω} {X : Ω → ℝ} {V c : ℝ≥0}

/-- Kernel-valued sub-gamma MGF bound.  Integrability is required for every real
parameter (rather than only the effective domain of the estimate), as in Mathlib's
kernel-valued sub-Gaussian definition; this is what makes the tower argument composable. -/
structure Kernel.HasSubgammaMGF (X : Ω → ℝ) (V c : ℝ≥0)
    (κ : Kernel Ω' Ω) (ν : Measure Ω' := by volume_tac) : Prop where
  integrable_exp_mul : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) (κ ∘ₘ ν)
  mgf_le : ∀ᵐ ω' ∂ν, ∀ t, 0 ≤ t → (c : ℝ) * t < 1 →
    mgf X (κ ω') t ≤ exp ((V : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))

namespace Kernel.HasSubgammaMGF

lemma ae_integrable_exp_mul (h : Kernel.HasSubgammaMGF X V c κ ν) (t : ℝ) :
    ∀ᵐ ω' ∂ν, Integrable (fun y ↦ exp (t * X y)) (κ ω') :=
  Measure.ae_integrable_of_integrable_comp (h.integrable_exp_mul t)

lemma ae_forall_integrable_exp_mul (h : Kernel.HasSubgammaMGF X V c κ ν) :
    ∀ᵐ ω' ∂ν, ∀ t, Integrable (fun ω ↦ exp (t * X ω)) (κ ω') := by
  have hi (n : ℤ) : ∀ᵐ ω' ∂ν, Integrable (fun ω ↦ exp (n * X ω)) (κ ω') :=
    h.ae_integrable_exp_mul _
  rw [← ae_all_iff] at hi
  filter_upwards [hi] with ω' hi t
  exact integrable_exp_mul_of_le_of_le (hi _) (hi _) (Int.floor_le t) (Int.le_ceil t)

lemma memLp_exp_mul (h : Kernel.HasSubgammaMGF X V c κ ν) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ exp (t * X ω)) p (κ ∘ₘ ν) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hfin : IsFiniteMeasure (κ ∘ₘ ν) := by
      simpa [integrable_const_iff] using h.integrable_exp_mul 0
    let _ := hfin
    simpa using (h.integrable_exp_mul t).1
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (mod_cast hp0) (by simp)
    (h.integrable_exp_mul t).aestronglyMeasurable]
  simp only [ENNReal.coe_toReal]
  have hi := (h.integrable_exp_mul (p * t)).2
  rw [hasFiniteIntegral_def] at hi
  convert hi using 3 with ω
  rw [eNorm_eq_ofReal (by positivity), eNorm_eq_ofReal (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity), ← exp_mul, mul_comm, ← mul_assoc]
  positivity

@[simp] lemma fun_zero [IsFiniteMeasure ν] [IsZeroOrMarkovKernel κ] :
    Kernel.HasSubgammaMGF (fun _ ↦ 0) 0 c κ ν where
  integrable_exp_mul := by simp
  mgf_le := by
    filter_upwards with ω
    intro t ht htc
    simp [mgf, measureReal_le_one]

@[simp] lemma zero_measure : Kernel.HasSubgammaMGF X V c κ (0 : Measure Ω') := ⟨by simp, by simp⟩

@[simp] lemma zero [IsFiniteMeasure ν] [IsZeroOrMarkovKernel κ] :
    Kernel.HasSubgammaMGF 0 0 c κ ν := fun_zero

lemma congr {Y : Ω → ℝ} (h : Kernel.HasSubgammaMGF X V c κ ν) (h' : X =ᵐ[κ ∘ₘ ν] Y) :
    Kernel.HasSubgammaMGF Y V c κ ν where
  integrable_exp_mul t := by
    refine (integrable_congr ?_).mpr (h.integrable_exp_mul t)
    filter_upwards [h'] with ω hω using by rw [hω]
  mgf_le := by
    have h'' := Measure.ae_ae_of_ae_comp h'
    filter_upwards [h.mgf_le, h''] with ω' hm heq t ht htc
    rw [mgf_congr (Filter.EventuallyEq.symm heq)]
    exact hm t ht htc

variable {Ω'' : Type*} {mΩ'' : MeasurableSpace Ω''} {Y : Ω'' → ℝ} {W : ℝ≥0}

lemma prodMkLeft_compProd {η : Kernel Ω Ω''} (h : Kernel.HasSubgammaMGF Y W c η (κ ∘ₘ ν)) :
    Kernel.HasSubgammaMGF Y W c (Kernel.prodMkLeft Ω' η) (ν ⊗ₘ κ) := by
  by_cases hν : SFinite ν
  swap; · simp [hν]
  by_cases hκ : IsSFiniteKernel κ
  swap; · simp [hκ]
  constructor
  · simpa using h.integrable_exp_mul
  · have h2 := h.mgf_le
    rw [← Measure.snd_compProd, Measure.snd] at h2
    exact ae_of_ae_map (by fun_prop) h2

variable [SFinite ν]

lemma integrable_exp_add_compProd {η : Kernel (Ω' × Ω) Ω''} [IsZeroOrMarkovKernel η]
    (hX : Kernel.HasSubgammaMGF X V c κ ν) (hY : Kernel.HasSubgammaMGF Y W c η (ν ⊗ₘ κ)) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (X ω.1 + Y ω.2))) ((κ ⊗ₖ η) ∘ₘ ν) := by
  by_cases hκ : IsSFiniteKernel κ
  swap; · simp [hκ]
  rcases eq_zero_or_isMarkovKernel η with rfl | hη
  · simp
  simp_rw [mul_add, exp_add]
  refine MemLp.integrable_mul (p := 2) (q := 2) ?_ ?_
  · have hp := hX.memLp_exp_mul t 2
    simp only [ENNReal.coe_ofNat] at hp
    have heq : κ ∘ₘ ν = ((κ ⊗ₖ η) ∘ₘ ν).map Prod.fst := by
      rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_compProd]
    rwa [heq, memLp_map_measure_iff hp.aestronglyMeasurable measurable_fst.aemeasurable] at hp
  · have hp := hY.memLp_exp_mul t 2
    rwa [ENNReal.coe_ofNat, Measure.comp_compProd_comm, Measure.snd,
      memLp_map_measure_iff hp.aestronglyMeasurable measurable_snd.aemeasurable] at hp

/-- Multiplying two compatible sub-gamma estimates adds their variance factors. -/
private lemma mgf_mul_exp_le_add {a t : ℝ}
    (ha : a ≤ exp ((V : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))) :
    a * exp ((W : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) ≤
      exp (((V + W : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
  calc
    a * exp ((W : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) ≤
        exp ((V : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) *
          exp ((W : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by gcongr
    _ = _ := by rw [← exp_add, NNReal.coe_add]; congr 1; ring

/-- Additivity for an `s`-finite first kernel. -/
private lemma add_compProd_of_isSFiniteKernel {η : Kernel (Ω' × Ω) Ω''}
    [IsZeroOrMarkovKernel η] [IsSFiniteKernel κ]
    (hX : Kernel.HasSubgammaMGF X V c κ ν) (hY : Kernel.HasSubgammaMGF Y W c η (ν ⊗ₘ κ)) :
    Kernel.HasSubgammaMGF (fun p ↦ X p.1 + Y p.2) (V + W) c (κ ⊗ₖ η) ν := by
  let hsum_int := integrable_exp_add_compProd hX hY
  refine ⟨hsum_int, ?_⟩
  have hsum_ae : ∀ᵐ ω' ∂ν, ∀ t,
      Integrable (fun p ↦ exp (t * (X p.1 + Y p.2))) ((κ ⊗ₖ η) ω') := by
    have h (n : ℤ) := Measure.ae_integrable_of_integrable_comp (hsum_int n)
    rw [← ae_all_iff] at h
    filter_upwards [h] with ω' hi t
    exact integrable_exp_mul_of_le_of_le (hi _) (hi _) (Int.floor_le t) (Int.le_ceil t)
  filter_upwards [hX.mgf_le, hX.ae_forall_integrable_exp_mul,
    Measure.ae_ae_of_ae_compProd hY.mgf_le, hsum_ae]
    with ω' hX_mgf hX_int hY_mgf hsum_int'
  intro t ht htc
  calc mgf (fun p ↦ X p.1 + Y p.2) ((κ ⊗ₖ η) ω') t
  _ = ∫ x, exp (t * X x) * ∫ y, exp (t * Y y) ∂(η (ω', x)) ∂(κ ω') := by
    have hi := hsum_int' t
    simp_rw [mgf, mul_add, exp_add] at hi ⊢
    simp_rw [integral_compProd hi, integral_const_mul]
  _ ≤ ∫ x, exp (t * X x) *
      exp ((W : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) ∂(κ ω') := by
    refine integral_mono_of_nonneg ?_ ((hX_int t).mul_const _) ?_
    · exact ae_of_all _ fun _ ↦ mul_nonneg (by positivity)
        (integral_nonneg (fun _ ↦ by positivity))
    · have hy : ∀ᵐ x ∂κ ω', mgf Y (η (ω', x)) t ≤
          exp ((W : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
        filter_upwards [hY_mgf] with x hx
        exact hx t ht htc
      filter_upwards [hy] with x hx
      exact mul_le_mul_of_nonneg_left hx (by positivity)
  _ ≤ exp (((V + W : ℝ≥0) : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
    rw [integral_mul_const]
    exact mgf_mul_exp_le_add (hX_mgf t ht htc)

/-- Tower-property additivity of variance factors for two consecutive kernel increments. -/
lemma add_compProd {η : Kernel (Ω' × Ω) Ω''} [IsZeroOrMarkovKernel η]
    (hX : Kernel.HasSubgammaMGF X V c κ ν) (hY : Kernel.HasSubgammaMGF Y W c η (ν ⊗ₘ κ)) :
    Kernel.HasSubgammaMGF (fun p ↦ X p.1 + Y p.2) (V + W) c (κ ⊗ₖ η) ν := by
  by_cases hκ : IsSFiniteKernel κ
  · let _ := hκ
    exact add_compProd_of_isSFiniteKernel hX hY
  · rw [Kernel.compProd_of_not_isSFiniteKernel_left _ _ hκ]
    refine ⟨by simp, ?_⟩
    filter_upwards with ω t ht htc
    simpa [mgf] using exp_nonneg ((V + W : ℝ≥0) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))

/-- Additivity in the usual sequential-kernel formulation. -/
lemma add_of_indep {η : Kernel Ω Ω''} [IsZeroOrMarkovKernel η]
    (hX : Kernel.HasSubgammaMGF X V c κ ν) (hY : Kernel.HasSubgammaMGF Y W c η (κ ∘ₘ ν)) :
    Kernel.HasSubgammaMGF (fun p ↦ X p.1 + Y p.2) (V + W) c
      (κ ⊗ₖ Kernel.prodMkLeft Ω' η) ν :=
  hX.add_compProd hY.prodMkLeft_compProd

end Kernel.HasSubgammaMGF

end Contrib.Freedman

namespace Contrib.Freedman

section Conditional
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {V c : ℝ≥0}
  {hm : m ≤ mΩ} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

variable (m) (hm) in
/-- Conditional sub-gamma MGF, expressed using the conditional-expectation kernel. -/
def HasCondSubgammaMGF (X : Ω → ℝ) (V c : ℝ≥0)
    (μ : Measure Ω := by volume_tac) [IsFiniteMeasure μ] : Prop :=
  Contrib.Freedman.Kernel.HasSubgammaMGF X V c (condExpKernel μ m) (μ.trim hm)

namespace HasCondSubgammaMGF

lemma integrable_exp_mul (h : HasCondSubgammaMGF m hm X V c μ) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ :=
  condExpKernel_comp_trim (μ := μ) hm ▸
    Contrib.Freedman.Kernel.HasSubgammaMGF.integrable_exp_mul h t

lemma ae_condExp_le (h : HasCondSubgammaMGF m hm X V c μ) {t : ℝ}
    (ht : 0 ≤ t) (htc : (c : ℝ) * t < 1) :
    ∀ᵐ ω ∂μ, (μ[fun x ↦ exp (t * X x) | m]) ω ≤
      exp ((V : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
  have heq := condExp_ae_eq_trim_integral_condExpKernel hm
    (Contrib.Freedman.Kernel.HasSubgammaMGF.integrable_exp_mul h t)
  simp_rw [condExpKernel_comp_trim] at heq
  have hb := Contrib.Freedman.Kernel.HasSubgammaMGF.mgf_le h
  apply ae_of_ae_trim hm
  filter_upwards [heq, hb] with ω heq hb
  rw [heq]
  exact hb t ht htc

end HasCondSubgammaMGF

end Conditional

end Contrib.Freedman


namespace Contrib.Freedman

section MeasureLevel

variable {Ω Ω' : Type*} {m mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {X : Ω → ℝ} {V W c : ℝ≥0}

/-- Measure-valued sub-gamma MGF bound, including exponential integrability. -/
structure MeasureSubgammaMGF (X : Ω → ℝ) (V c : ℝ≥0)
    (μ : Measure Ω := by volume_tac) : Prop where
  integrable_exp_mul : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) μ
  mgf_le : ∀ t : ℝ, 0 ≤ t → (c : ℝ) * t < 1 →
    mgf X μ t ≤ exp ((V : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))

lemma measureSubgammaMGF_iff_kernel :
    MeasureSubgammaMGF X V c μ ↔
      Kernel.HasSubgammaMGF X V c (Kernel.const Unit μ) (Measure.dirac ()) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa, by
      filter_upwards with u
      intro t ht htc
      simpa only [Kernel.const_apply] using h2 t ht htc⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simpa using h1, by
      simpa only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply] using h2⟩⟩

namespace MeasureSubgammaMGF

@[simp] lemma fun_zero [IsZeroOrProbabilityMeasure μ] :
    MeasureSubgammaMGF (fun _ ↦ 0) 0 c μ := by
  simp [measureSubgammaMGF_iff_kernel]

@[simp] lemma zero [IsZeroOrProbabilityMeasure μ] : MeasureSubgammaMGF 0 0 c μ := fun_zero

lemma of_map {μ : Measure Ω'} {Y : Ω' → Ω} (hY : AEMeasurable Y μ)
    (h : MeasureSubgammaMGF X V c (μ.map Y)) : MeasureSubgammaMGF (X ∘ Y) V c μ where
  integrable_exp_mul t := by
    have h1 := h.integrable_exp_mul t
    rwa [integrable_map_measure h1.aestronglyMeasurable (by fun_prop)] at h1
  mgf_le t ht htc := by
    convert h.mgf_le t ht htc using 1
    rw [mgf_map hY (h.integrable_exp_mul t).1]

lemma trim (hm : m ≤ mΩ) (hXm : Measurable[m] X) (hX : MeasureSubgammaMGF X V c μ) :
    MeasureSubgammaMGF X V c (μ.trim hm) where
  integrable_exp_mul t := by
    refine (hX.integrable_exp_mul t).trim hm ?_
    exact Measurable.stronglyMeasurable <| by fun_prop
  mgf_le t ht htc := by
    rw [mgf, ← integral_trim]
    · exact hX.mgf_le t ht htc
    · exact Measurable.stronglyMeasurable <| by fun_prop

end MeasureSubgammaMGF

end MeasureLevel

section Martingale

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : Ω → ℝ} [StandardBorelSpace Ω]

lemma MeasureSubgammaMGF.add_of_hasCondSubgammaMGF [IsFiniteMeasure μ]
    {Y : Ω → ℝ} {V W c : ℝ≥0} (hm : m ≤ mΩ)
    (hX : MeasureSubgammaMGF X V c (μ.trim hm))
    (hY : HasCondSubgammaMGF m hm Y W c μ) :
    MeasureSubgammaMGF (X + Y) (V + W) c μ := by
  suffices MeasureSubgammaMGF (fun p ↦ X p.1 + Y p.2) (V + W) c
      (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) (fun ω ↦ (id ω, id ω)) μ) by
    have h_eq : X + Y = (fun p ↦ X p.1 + Y p.2) ∘ (fun ω ↦ (id ω, id ω)) := rfl
    rw [h_eq]
    refine MeasureSubgammaMGF.of_map ?_ this
    exact @Measurable.aemeasurable _ _ _ (m.prod mΩ) _ _
      ((measurable_id'' hm).prodMk measurable_id)
  rw [measureSubgammaMGF_iff_kernel] at hX ⊢
  have hY' : Kernel.HasSubgammaMGF Y W c (condExpKernel μ m)
      (Kernel.const Unit (μ.trim hm) ∘ₘ Measure.dirac ()) := by simpa
  convert hX.add_of_indep hY'
  ext
  rw [Kernel.const_apply, ← Measure.compProd, compProd_trim_condExpKernel]
  apply Measure.map_congr
  filter_upwards with ω
  rfl

variable {Y : ℕ → Ω → ℝ} {V : ℕ → ℝ≥0} {c : ℝ≥0} {ℱ : Filtration ℕ mΩ}

lemma MeasureSubgammaMGF.sum_of_hasCondSubgammaMGF [IsZeroOrProbabilityMeasure μ]
    (h_adapted : StronglyAdapted ℱ Y) (h0 : MeasureSubgammaMGF (Y 0) (V 0) c μ) (n : ℕ)
    (h_subG : ∀ i < n - 1,
      HasCondSubgammaMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (V (i + 1)) c μ) :
    MeasureSubgammaMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (∑ i ∈ Finset.range n, V i) c μ := by
  induction n with
  | zero => simp
  | succ n hn =>
    induction n with
    | zero => simp [h0]
    | succ n =>
      specialize hn fun i hi ↦ h_subG i (by lia)
      simp_rw [Finset.sum_range_succ _ (n + 1)]
      refine MeasureSubgammaMGF.add_of_hasCondSubgammaMGF (ℱ.le n) ?_
        (h_subG n (by lia))
      refine MeasureSubgammaMGF.trim (ℱ.le n) ?_ hn
      refine Finset.measurable_fun_sum (Finset.range (n + 1)) fun k hk ↦
        ((h_adapted k).mono (ℱ.mono ?_)).measurable
      simp only [Finset.mem_range] at hk
      lia

/-- Freedman/Bernstein upper tail for a finite adapted sum of conditionally sub-gamma increments. -/
theorem subgamma_bernstein_tail [IsZeroOrProbabilityMeasure μ]
    (h_adapted : StronglyAdapted ℱ Y) (h0 : MeasureSubgammaMGF (Y 0) (V 0) c μ) (n : ℕ)
    (h_subG : ∀ i < n - 1,
      HasCondSubgammaMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (V (i + 1)) c μ)
    {ε : ℝ} (hV : 0 < (∑ i ∈ Finset.range n, V i : ℝ≥0)) (hc : 0 < c) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-ε ^ 2 /
        (2 * (((∑ i ∈ Finset.range n, V i : ℝ≥0) : ℝ) + (c : ℝ) * ε))) := by
  let hsum := MeasureSubgammaMGF.sum_of_hasCondSubgammaMGF h_adapted h0 n h_subG
  apply subgamma_tail (h := hsum.mgf_le) (mod_cast hV) (mod_cast hc) hε
  exact hsum.integrable_exp_mul _

end Martingale

/-!
## Crossing probabilities

Stop the increments after the first crossing. The choice to include an increment
is measurable before it is observed, so the conditional bound still holds.
The resulting terminal sum witnesses every crossing of the original path.

The maximal and anytime extensions were formalized with Codex (OpenAI GPT-6).
-/

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} {hm : m ≤ mΩ} {X : Ω → ℝ} {v c : ℝ≥0}

private lemma ae_mem_iff_of_condExpKernel [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet[m] s)
    (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂μ.trim hm, ∀ᵐ z ∂condExpKernel μ m ω, ω ∈ s ↔ z ∈ s := by
  apply Measure.ae_ae_of_ae_compProd (p := fun p ↦ p.1 ∈ s ↔ p.2 ∈ s)
  rw [compProd_trim_condExpKernel hm]
  let : MeasurableSpace (Ω × Ω) := m.prod mΩ
  have hdiag : Measurable (Function.diag : Ω → Ω × Ω) :=
    (measurable_id'' hm).prodMk measurable_id
  have hfst := (@measurable_fst Ω Ω m mΩ) hs
  have hsnd := (@measurable_snd Ω Ω m mΩ) (hm s hs)
  exact (ae_map_iff hdiag.aemeasurable (hfst.iff hsnd)).2 <|
    Filter.Eventually.of_forall fun _ ↦ Iff.rfl

/-- A predictable decision to skip an increment preserves its variance budget. -/
lemma HasCondSubgammaMGF.indicator [IsFiniteMeasure μ] (h : HasCondSubgammaMGF m hm X v c μ)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    HasCondSubgammaMGF m hm (s.indicator X) v c μ := by
  constructor
  · intro t
    rw [condExpKernel_comp_trim hm]
    have hs' : MeasurableSet s := hm s hs
    classical
    refine (Integrable.piecewise hs'.nullMeasurableSet (h.integrable_exp_mul t).integrableOn
      (integrable_const (1 : ℝ)).integrableOn).congr ?_
    filter_upwards with ω
    by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
  · filter_upwards [Kernel.HasSubgammaMGF.mgf_le h, ae_mem_iff_of_condExpKernel (μ := μ) hs hm]
      with ω hmgf hmem
    intro t ht htc
    by_cases hω : ω ∈ s
    · have hEq : s.indicator X =ᵐ[condExpKernel μ m ω] X := by
        filter_upwards [hmem] with z hz
        exact Set.indicator_of_mem (hz.mp hω) _
      rw [mgf_congr hEq]
      exact hmgf t ht htc
    · have hEq : s.indicator X =ᵐ[condExpKernel μ m ω] 0 := by
        filter_upwards [hmem] with z hz
        exact Set.indicator_of_notMem (mt hz.mpr hω) _
      rw [mgf_congr hEq, mgf_zero_fun, probReal_univ]
      exact Real.one_le_exp (div_nonneg (by positivity)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr htc.le)))

variable {Y : ℕ → Ω → ℝ} {V : ℕ → ℝ≥0} {ℱ : Filtration ℕ mΩ}

/-- The paths that have not reached the threshold before increment `i`. -/
private def below (Y : ℕ → Ω → ℝ) (ε : ℝ) (i : ℕ) : Set Ω :=
  {ω | ∀ k < i, ∑ j ∈ Finset.range (k + 1), Y j ω < ε}

omit [StandardBorelSpace Ω] in
private lemma below_measurable (ha : StronglyAdapted ℱ Y) (ε : ℝ) (i : ℕ) :
    MeasurableSet[ℱ i] (below Y ε (i + 1)) := by
  have he : below Y ε (i + 1) =
      ⋂ k : ℕ, ⋂ (_ : k < i + 1), {ω | ∑ j ∈ Finset.range (k + 1), Y j ω < ε} := by
    ext ω
    simp [below]
  rw [he]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦ ?_
  refine measurableSet_lt (Finset.measurable_fun_sum _ fun j hj ↦ ?_) measurable_const
  exact ((ha j).mono (ℱ.mono (by simp only [Finset.mem_range] at hj; omega))).measurable

private lemma first_crossing {n : ℕ} {ε : ℝ} :
    {ω | ∃ k < n, ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω} ⊆
      {ω | ε ≤ ∑ j ∈ Finset.range n, (below Y ε j).indicator (Y j) ω} := by
  classical
  rintro ω ⟨i, hi, hε⟩
  have hex : ∃ k, ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω := ⟨i, hε⟩
  let k := Nat.find hex
  have hk : k < n := lt_of_le_of_lt (Nat.find_min' hex hε) hi
  have hcross : ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω := Nat.find_spec hex
  change ε ≤ ∑ j ∈ Finset.range n, (below Y ε j).indicator (Y j) ω
  refine hcross.trans_eq (Eq.trans ?_ (Finset.sum_subset (Finset.range_mono hk) ?_))
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    apply (Set.indicator_of_mem _ _).symm
    intro l hl
    have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact lt_of_not_ge (Nat.find_min hex (hl.trans_le hle))
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro h
    exact (not_lt_of_ge hcross) (h k (by simp only [Finset.mem_range] at hj; omega))

variable [IsZeroOrProbabilityMeasure μ]

/-- Freedman–Bernstein bound for reaching a level at any nonempty prefix through
time `n`. The deterministic budget `B` bounds the sum of the variance factors. -/
theorem subgamma_bernstein_maximal (ha : StronglyAdapted ℱ Y)
    (h0 : MeasureSubgammaMGF (Y 0) (V 0) c μ) (n : ℕ)
    (hsub : ∀ i < n - 1, HasCondSubgammaMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (V (i + 1)) c μ)
    {B : ℝ≥0} (hV : ∑ i ∈ Finset.range n, V i ≤ B) (hB : 0 < B)
    (hc : 0 < c) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k < n, ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω} ≤
      Real.exp (-ε ^ 2 / (2 * ((B : ℝ) + (c : ℝ) * ε))) := by
  let Z := fun i ↦ (below Y ε i).indicator (Y i)
  have hZ0 : Z 0 = Y 0 := by
    ext ω
    simp [Z, below]
  have hZa : StronglyAdapted ℱ Z := by
    intro i
    cases i with
    | zero => rw [hZ0]; exact ha 0
    | succ i =>
      exact (ha _).indicator (ℱ.mono (Nat.le_succ i) _ (below_measurable ha ε i))
  have hs := MeasureSubgammaMGF.sum_of_hasCondSubgammaMGF hZa
    (show MeasureSubgammaMGF (Z 0) (V 0) c μ by rw [hZ0]; exact h0) n
    (V := V) (fun i hi ↦ (hsub i hi).indicator (below_measurable ha ε i))
  refine (measureReal_mono (first_crossing (Y := Y) (ε := ε) (n := n))).trans ?_
  apply Contrib.Bennett.subgamma_tail (V := B) (c := c) _ (by exact_mod_cast hB)
    (by exact_mod_cast hc) hε (hs.integrable_exp_mul _)
  intro t ht htc
  refine (hs.mgf_le t ht htc).trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (sq_nonneg t))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr htc.le))

/-- An anytime Freedman–Bernstein bound. A shared deterministic budget controls
the probability of ever crossing, even if the observation time is not bounded. -/
theorem subgamma_bernstein_anytime (ha : StronglyAdapted ℱ Y)
    (h0 : MeasureSubgammaMGF (Y 0) (V 0) c μ)
    (hsub : ∀ i, HasCondSubgammaMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (V (i + 1)) c μ)
    {B : ℝ≥0} (hV : ∀ n, ∑ i ∈ Finset.range n, V i ≤ B) (hB : 0 < B)
    (hc : 0 < c) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k : ℕ, ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω} ≤
      Real.exp (-ε ^ 2 / (2 * ((B : ℝ) + (c : ℝ) * ε))) := by
  let A := fun k : ℕ ↦ {ω | ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω}
  rw [← Set.iUnion_ofPred, measureReal_def]
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
    (tendsto_measure_iUnion_accumulate (μ := μ) (s := A))
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
  have hacc : Set.accumulate A n = {ω | ∃ k < n + 1, ε ≤ ∑ j ∈ Finset.range (k + 1), Y j ω} := by
    ext ω
    simp [A, Set.mem_accumulate]
  change μ.real (Set.accumulate A n) ≤ _
  rw [hacc]
  exact subgamma_bernstein_maximal ha h0 (n + 1) (fun i _ ↦ hsub i) (hV (n + 1)) hB hc hε

end Contrib.Freedman
