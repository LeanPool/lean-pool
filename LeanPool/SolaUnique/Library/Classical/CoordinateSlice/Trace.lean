/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.CoordinateSlice.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The continuous `L¹`-valued slice

Points of `ℝ^{m+1}` are split as `(r, y)`, with `I = (a, b)`, `B = ∏ᵢ (lᵢ, hᵢ)` and
`νQ = νI.prod νB`. If `g ∈ L¹(νQ)` is the weak first partial of `u ∈ L¹(νQ)`, then

* `weak_first_curry_test`: testing with `η(r) ζ(y)` and Fubini give, for each test `η` on `I`,
  `∫ η' u(·, y) = -∫ η g(·, y)` for a.e. `y`;
* `exists_unique_continuous_slice`: the slices `u(r, ·) ∈ L¹(νB)` have a unique continuous
  representative `U` on `[a, b]`; it is absolutely continuous, `U t - U s` is the class of
  `y ↦ ∫_s^t g(r, y) dr`, and `‖U t‖ ≤ ‖u‖₁ / (b - a) + ‖g‖₁`.

The curry isometry `L¹(νQ) → L¹(νI; L¹(νB))` is not used. The proof is scalar. With a fixed bump
`θ` of integral one, every test `φ` on `I` gives the test `η = ∫ₐ (φ - (∫ φ) θ)` with
`η' = φ - (∫ φ) θ`. Combined with the curried identity and integration by parts for the
absolutely continuous primitive `V(r, y) = ∫_{(a, r]} g(·, y)`, this shows that
`u - V - c` has vanishing integrals against all tensor tests, where `c(y) = ∫ θ (u - V)(·, y)`;
a π-system argument on rectangles then gives `u = c + V` a.e. `S1_slice_repr`.
`U t` is the class of `c + V(t, ·)`, and `‖U t - U s‖ ≤ Φ t - Φ s` for the absolutely continuous
`Φ t = ∫ₐᵗ ‖g(r, ·)‖₁ dr` (`S1_main`).
-/

public section

section S1Helpers

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace PLaplace

/-- The first partial of a tensor test `η(r) ζ(y)`. -/
theorem S1_tensor_fderiv {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {η : ℝ → ℝ} {ζ : β → ℝ} (hη : Differentiable ℝ η) (hζ : Differentiable ℝ ζ)
    (z : ℝ × β) :
    fderiv ℝ (fun z : ℝ × β => η z.1 * ζ z.2) z (1, 0) = deriv η z.1 * ζ z.2 := by
  have h1 : HasFDerivAt (fun z : ℝ × β => η z.1)
      ((fderiv ℝ η z.1).comp (ContinuousLinearMap.fst ℝ ℝ β)) z :=
    (hη z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × β => ζ z.2)
      ((fderiv ℝ ζ z.2).comp (ContinuousLinearMap.snd ℝ ℝ β)) z :=
    (hζ z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : ℝ × β => η z.1 * ζ z.2) _ z := h1.mul h2
  rw [h3.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    map_zero, smul_eq_mul, mul_zero, zero_add, fderiv_apply_one_eq_deriv]
  ring

/-- The topological support of a tensor test lies in the product of the supports. -/
theorem S1_tsupport_tensor_subset {β : Type*} [TopologicalSpace β] (η : ℝ → ℝ) (ζ : β → ℝ) :
    tsupport (fun z : ℝ × β => η z.1 * ζ z.2) ⊆ tsupport η ×ˢ tsupport ζ := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz
  exact ⟨subset_tsupport _ hz.1, subset_tsupport _ hz.2⟩

/-- A smooth bump with compact support in `(a, b)` and integral one. -/
theorem S1_exists_bump {a b : ℝ} (hab : a < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a b ∧
      ∫ x, θ x = 1 := by
  let f : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed (n := ⊤), f.hasCompactSupport_normed, ?_,
    f.integral_normed⟩
  have hr : f.rOut = (b - a) / 4 := rfl
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc, hr]
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A compact subset of `(a, b)` lies in a smaller open interval. -/
theorem S1_compact_subset_Ioo {a b : ℝ} (hab : a < b) {K : Set ℝ} (hK : IsCompact K)
    (hKs : K ⊆ Ioo a b) : ∃ α β, a < α ∧ α < β ∧ β < b ∧ K ⊆ Ioo α β := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith,
      empty_subset _⟩
  · have h1 := hKs (hK.sInf_mem hne)
    have h2 := hKs (hK.sSup_mem hne)
    have h3 : sInf K ≤ sSup K :=
      (csInf_le hK.bddBelow hne.some_mem).trans (le_csSup hK.bddAbove hne.some_mem)
    refine ⟨(a + sInf K) / 2, (sSup K + b) / 2, by linarith [h1.1], by linarith [h1.1, h2.2],
      by linarith [h2.2], ?_⟩
    intro x hx
    have := csInf_le hK.bddBelow hx
    have := le_csSup hK.bddAbove hx
    constructor <;> linarith [h1.1, h2.2]

/-- The primitive of `φ - (∫ φ) θ` is a smooth test with compact support in `(a, b)`. -/
theorem S1_primitive_test {a b : ℝ} (hab : a < b) {θ φ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ioo a b)
    (hθ1 : ∫ x, θ x = 1)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..x, (φ t - (∫ s, φ s) * θ t)) ∧
      HasCompactSupport (fun x => ∫ t in a..x, (φ t - (∫ s, φ s) * θ t)) ∧
      tsupport (fun x => ∫ t in a..x, (φ t - (∫ s, φ s) * θ t)) ⊆ Ioo a b ∧
      deriv (fun x => ∫ t in a..x, (φ t - (∫ s, φ s) * θ t)) =
        fun x => φ x - (∫ s, φ s) * θ x := by
  set C := ∫ s, φ s with hC
  have hkd : ContDiff ℝ ∞ (fun x => φ x - C * θ x) := hφ.sub (contDiff_const.mul hθ)
  have hk : Continuous (fun x => φ x - C * θ x) := hkd.continuous
  have hder : deriv (fun x => ∫ t in a..x, (φ t - C * θ t)) = fun x => φ x - C * θ x :=
    funext fun x => hk.deriv_integral _ a x
  have hdiff : Differentiable ℝ (fun x => ∫ t in a..x, (φ t - C * θ t)) := fun x =>
    (hk.integral_hasStrictDerivAt a x).hasDerivAt.differentiableAt
  have hφint : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hθint : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  obtain ⟨α, β, haα, hαβ, hβb, hK⟩ :=
    S1_compact_subset_Ioo hab (hφc.union hθc) (union_subset hφs hθs)
  have hsupp : ∀ x, x ∉ Ioo α β → φ x - C * θ x = 0 := by
    intro x hx
    have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hK (Or.inl h'))
    have h2 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hK (Or.inr h'))
    simp [h1, h2]
  have hsub : Function.support (fun x => ∫ t in a..x, (φ t - C * θ t)) ⊆ Icc α β := by
    intro x hx
    by_contra hxn
    apply hx
    change ∫ t in a..x, (φ t - C * θ t) = 0
    rcases lt_or_ge x α with hxα | hxα
    · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
      · simp
      intro t ht
      apply hsupp
      intro htm
      rcases Set.mem_uIcc.1 ht with h' | h' <;> linarith [htm.1, h'.2]
    · have hxβ : β < x := by
        by_contra h'
        exact hxn ⟨hxα, not_lt.1 h'⟩
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      · rw [integral_sub hφint (hθint.const_mul C), integral_const_mul, hθ1, mul_one, hC,
          sub_self]
      · intro t ht
        by_contra h'
        apply ht
        apply hsupp
        intro htm
        exact h' ⟨by linarith [htm.1], by linarith [htm.2]⟩
  have hts : tsupport (fun x => ∫ t in a..x, (φ t - C * θ t)) ⊆ Icc α β :=
    closure_minimal hsub isClosed_Icc
  refine ⟨contDiff_infty_iff_deriv.2 ⟨hdiff, by rw [hder]; exact hkd⟩,
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hts,
    hts.trans (Icc_subset_Ioo haα hβb), hder⟩

/-- Integration by parts against the primitive of an integrable function. -/
theorem S1_ibp_primitive {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo a b))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo a b) :
    ∫ r in Ioo a b, deriv η r * (∫ s in a..r, G s) = -∫ r in Ioo a b, η r * G r := by
  have hGi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hG
  have hV := hGi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hηAC : AbsolutelyContinuousOnInterval η a b :=
    ((hη.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have hibp := hV.integral_mul_deriv_eq_deriv_mul hηAC
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl a (hηs h').1
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport fun h' => lt_irrefl b (hηs h').2
  simp only [hηa, hηb, mul_zero, sub_zero, zero_sub] at hibp
  have hder : ∫ x in a..b, deriv (fun x => ∫ v in a..x, G v) x * η x =
      ∫ x in a..b, G x * η x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hGi.ae_hasDerivAt_integral] with x hx hxI
    rw [(hx (uIoc_subset_uIcc hxI) a left_mem_uIcc).deriv]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  calc ∫ r in a..b, deriv η r * ∫ s in a..r, G s
      = ∫ r in a..b, (∫ s in a..r, G s) * deriv η r :=
        intervalIntegral.integral_congr fun r _ => mul_comm _ _
    _ = -∫ x in a..b, G x * η x := by rw [hibp, hder]
    _ = -∫ r in a..b, η r * G r := by
        rw [intervalIntegral.integral_congr fun r _ => mul_comm (G r) (η r)]

/-- Integrating `(Iic t).indicator F` over `(a, b)` gives the interval integral from `a`. -/
theorem S1_integral_indicator_Iic {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) (F : ℝ → ℝ) :
    ∫ s, (Iic t).indicator F s ∂volume.restrict (Ioo a b) = ∫ s in a..t, F s := by
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null (t := {t}) _ (measure_singleton t)
    intro x hx
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioo, not_and, not_lt] at hx
    exact le_antisymm hx.1.1 (hx.2 hx.1.2.1)
  · rw [sdiff_eq_empty.2]
    · simp
    intro x hx
    exact ⟨hx.2.le, hx.1, hx.2.trans_le htb⟩

/-- The primitive `(t, y) ↦ ∫ (Iic t).indicator g(·, y)` is jointly strongly measurable. -/
theorem S1_stronglyMeasurable_prim {β : Type*} [MeasurableSpace β] {μ : Measure ℝ} [SFinite μ]
    {g : ℝ × β → ℝ} (hg : StronglyMeasurable g) :
    StronglyMeasurable
      (fun p : ℝ × β => ∫ s, (Iic p.1).indicator (fun s => g (s, p.2)) s ∂μ) := by
  have hS : MeasurableSet {q : (ℝ × β) × ℝ | q.2 ≤ q.1.1} :=
    measurableSet_le measurable_snd measurable_fst.fst
  have h1 : StronglyMeasurable (fun q : (ℝ × β) × ℝ =>
      {q : (ℝ × β) × ℝ | q.2 ≤ q.1.1}.indicator (fun q => g (q.2, q.1.2)) q) :=
    (hg.comp_measurable (measurable_snd.prodMk measurable_fst.snd)).indicator hS
  have : (fun p : ℝ × β => ∫ s, (Iic p.1).indicator (fun s => g (s, p.2)) s ∂μ) =
      fun p => ∫ s, {q : (ℝ × β) × ℝ | q.2 ≤ q.1.1}.indicator
        (fun q => g (q.2, q.1.2)) (p, s) ∂μ := by
    funext p
    congr 1
  rw [this]
  exact h1.integral_prod_right'

/-- A function on `(a, b) × β` whose integrals against all tensor tests vanish is null. -/
theorem S1_ae_zero_of_tensor {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν]
    {a b : ℝ} {f : ℝ × β → ℝ} (hf : Integrable f ((volume.restrict (Ioo a b)).prod ν))
    (H : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      ∀ᵐ y ∂ν, ∫ r, φ r * f (r, y) ∂volume.restrict (Ioo a b) = 0) :
    f =ᵐ[(volume.restrict (Ioo a b)).prod ν] 0 := by
  have hbasic : ∀ A C, MeasurableSet A → MeasurableSet C →
      ∫ z in A ×ˢ C, f z ∂((volume.restrict (Ioo a b)).prod ν) = 0 := by
    intro A C hA hC
    have hfC : Integrable f ((volume.restrict (Ioo a b)).prod (ν.restrict C)) := by
      have : (volume.restrict (Ioo a b)).prod (ν.restrict C) =
          ((volume.restrict (Ioo a b)).prod ν).restrict (univ ×ˢ C) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [this]
      exact hf.restrict
    have hkint : Integrable (fun r => ∫ y, f (r, y) ∂ν.restrict C)
        (volume.restrict (Ioo a b)) := hfC.integral_prod_left
    have hk0 : ∀ᵐ r ∂volume.restrict (Ioo a b), ∫ y, f (r, y) ∂ν.restrict C = 0 := by
      have := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
        (f := fun r => ∫ y, f (r, y) ∂ν.restrict C)
        (show IntegrableOn (fun r => ∫ y, f (r, y) ∂ν.restrict C) (Ioo a b) volume from
          hkint).locallyIntegrableOn ?_
      · exact (ae_restrict_iff' measurableSet_Ioo).2 this
      intro φ hφ hφc hφs
      obtain ⟨D, hD⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hint : Integrable (Function.uncurry fun r y => φ r * f (r, y))
          ((volume.restrict (Ioo a b)).prod (ν.restrict C)) :=
        hfC.bdd_mul (hφ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
          (ae_of_all _ fun z => hD z.1)
      calc ∫ r, φ r • ∫ y, f (r, y) ∂ν.restrict C
          = ∫ r in Ioo a b, φ r • ∫ y, f (r, y) ∂ν.restrict C := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
            rw [image_eq_zero_of_notMem_tsupport (fun hr' => hr (hφs hr')), zero_smul]
        _ = ∫ r in Ioo a b, ∫ y, φ r * f (r, y) ∂ν.restrict C := by
            refine integral_congr_ae (ae_of_all _ fun r => ?_)
            simp only [smul_eq_mul]
            rw [integral_const_mul]
        _ = ∫ y, (∫ r in Ioo a b, φ r * f (r, y)) ∂ν.restrict C :=
            integral_integral_swap hint
        _ = 0 := integral_eq_zero_of_ae (ae_restrict_of_ae (H φ hφ hφc hφs))
    have hfAC : Integrable f (((volume.restrict (Ioo a b)).restrict A).prod (ν.restrict C)) := by
      rw [Measure.prod_restrict]
      exact hf.restrict
    rw [← Measure.prod_restrict, integral_prod _ hfAC]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hk0)
  have huniv : ∫ z, f z ∂((volume.restrict (Ioo a b)).prod ν) = 0 := by
    have := hbasic univ univ MeasurableSet.univ MeasurableSet.univ
    rwa [univ_prod_univ, setIntegral_univ] at this
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ => ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => ∫ z in S, f z ∂((volume.restrict (Ioo a b)).prod ν) = 0)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ S hS
  · simp
  · intro t ht
    obtain ⟨A, hA, C, hC, rfl⟩ := ht
    exact hbasic A C hA hC
  · intro t htm ih
    rw [setIntegral_compl htm hf, ih, huniv, sub_zero]
  · intro F hd hm ih
    rw [integral_iUnion hm hd hf.integrableOn]
    simp [ih]

/-- Pointwise, `‖1_{≤t} F - 1_{≤s} F‖ ≤ ‖F‖`. -/
theorem S1_norm_indicator_sub_le (F : ℝ → ℝ) (s t r : ℝ) :
    ‖(Iic t).indicator F r - (Iic s).indicator F r‖ ≤ ‖F r‖ := by
  by_cases h1 : r ≤ t <;> by_cases h2 : r ≤ s <;> simp [Set.indicator, h1, h2]

/-- Pointwise, for `s ≤ t`, `‖1_{≤t} F - 1_{≤s} F‖ = 1_{≤t} ‖F‖ - 1_{≤s} ‖F‖`. -/
theorem S1_norm_indicator_sub_eq {s t : ℝ} (hst : s ≤ t) (F : ℝ → ℝ) (r : ℝ) :
    ‖(Iic t).indicator F r - (Iic s).indicator F r‖ =
      (Iic t).indicator (fun r => ‖F r‖) r - (Iic s).indicator (fun r => ‖F r‖) r := by
  by_cases h2 : r ≤ s
  · simp [Set.indicator, h2, h2.trans hst]
  · by_cases h1 : r ≤ t <;> simp [Set.indicator, h1, h2]

/-- The scalar slice representation: if `g` is the weak first partial of `u` on `(a, b) × β`,
then `u(r, y) = c(y) + ∫_{(a, r]} g(·, y)` for a.e. `(r, y)`, with `c` integrable. -/
theorem S1_slice_repr {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν]
    {a b : ℝ} (hab : a < b) {u g : ℝ × β → ℝ}
    (hu : Integrable u ((volume.restrict (Ioo a b)).prod ν))
    (hg_sm : StronglyMeasurable g) (hg : Integrable g ((volume.restrict (Ioo a b)).prod ν))
    (HW : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      ∀ᵐ y ∂ν, ∫ r, deriv η r * u (r, y) ∂volume.restrict (Ioo a b) =
        -∫ r, η r * g (r, y) ∂volume.restrict (Ioo a b)) :
    ∃ c : β → ℝ, Integrable c ν ∧ ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod ν,
      u z = c z.2 +
        ∫ s, (Iic z.1).indicator (fun s => g (s, z.2)) s ∂volume.restrict (Ioo a b) := by
  obtain ⟨θ, hθ, hθc, hθs, hθ1⟩ := S1_exists_bump hab
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  set V : ℝ × β → ℝ := fun p =>
    ∫ s, (Iic p.1).indicator (fun s => g (s, p.2)) s ∂volume.restrict (Ioo a b) with hV_def
  have hV_sm : StronglyMeasurable V := S1_stronglyMeasurable_prim hg_sm
  have hgood := hg.prod_left_ae
  have hVb : ∀ y, Integrable (fun s => g (s, y)) (volume.restrict (Ioo a b)) → ∀ t,
      ‖V (t, y)‖ ≤ ∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b) := by
    intro y hy t
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun s => norm_nonneg _) hy.norm
        (ae_of_all _ fun s => norm_indicator_le_norm_self _ _))
  have hGQ : Integrable (fun z : ℝ × β => ∫ s, ‖g (s, z.2)‖ ∂volume.restrict (Ioo a b))
      ((volume.restrict (Ioo a b)).prod ν) :=
    hg.norm.integral_prod_right.comp_snd _
  have hV_int : Integrable V ((volume.restrict (Ioo a b)).prod ν) := by
    refine hGQ.mono' hV_sm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hgood] with z hz
    exact hVb z.2 hz z.1
  set c : β → ℝ := fun y =>
    ∫ r, θ r * (u (r, y) - V (r, y)) ∂volume.restrict (Ioo a b) with hc_def
  have hθQ : Integrable (fun z : ℝ × β => θ z.1 * (u z - V z))
      ((volume.restrict (Ioo a b)).prod ν) :=
    (hu.sub hV_int).bdd_mul (hθ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hCθ z.1)
  have hc : Integrable c ν := hθQ.integral_prod_right
  refine ⟨c, hc, ?_⟩
  have hf : Integrable (fun z : ℝ × β => u z - V z - c z.2)
      ((volume.restrict (Ioo a b)).prod ν) :=
    (hu.sub hV_int).sub (hc.comp_snd _)
  have key := S1_ae_zero_of_tensor hf ?_
  · filter_upwards [key] with z hz
    simp only [Pi.zero_apply] at hz
    change u z = c z.2 + V z
    linarith
  intro φ hφ hφc hφs
  obtain ⟨hη, hηc, hηs, hηd⟩ := S1_primitive_test hab hθ hθc hθs hθ1 hφ hφc hφs
  set Cφ := ∫ s, φ s with hCφ
  set η : ℝ → ℝ := fun x => ∫ t in a..x, (φ t - Cφ * θ t) with hη_def
  have hη1 : Continuous (deriv η) := hη.continuous_deriv (by simp)
  obtain ⟨D1, hD1⟩ := hη1.bounded_above_of_compact_support hηc.deriv
  obtain ⟨Dφ, hDφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφint : Integrable φ (volume.restrict (Ioo a b)) :=
    (hφ.continuous.integrable_of_hasCompactSupport hφc).restrict
  have hφI : ∫ r, φ r ∂volume.restrict (Ioo a b) = Cφ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
      image_eq_zero_of_notMem_tsupport fun hr' => hr (hφs hr')
  filter_upwards [HW η hη hηc hηs, hgood, hu.prod_left_ae] with y hy hyg hyu
  have hVy : Integrable (fun r => V (r, y)) (volume.restrict (Ioo a b)) :=
    (integrable_const (∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b))).mono'
      (hV_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun r => hVb y hyg r)
  have hw : Integrable (fun r => u (r, y) - V (r, y)) (volume.restrict (Ioo a b)) :=
    hyu.sub hVy
  have hIBP := S1_ibp_primitive hab.le (G := fun s => g (s, y)) hyg hη hηs
  have h1 : ∫ r, deriv η r * V (r, y) ∂volume.restrict (Ioo a b) =
      -∫ r, η r * g (r, y) ∂volume.restrict (Ioo a b) := by
    rw [← hIBP]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    change deriv η r * (∫ s, (Iic r).indicator (fun s => g (s, y)) s
      ∂volume.restrict (Ioo a b)) = _
    rw [S1_integral_indicator_Iic hr.1.le hr.2.le]
  have hdm : AEStronglyMeasurable (deriv η) (volume.restrict (Ioo a b)) :=
    hη1.aestronglyMeasurable
  have h2 : ∫ r, deriv η r * (u (r, y) - V (r, y)) ∂volume.restrict (Ioo a b) = 0 := by
    have e1 : Integrable (fun r => deriv η r * u (r, y)) (volume.restrict (Ioo a b)) :=
      hyu.bdd_mul hdm (ae_of_all _ hD1)
    have e2 : Integrable (fun r => deriv η r * V (r, y)) (volume.restrict (Ioo a b)) :=
      hVy.bdd_mul hdm (ae_of_all _ hD1)
    simp_rw [mul_sub]
    rw [integral_sub e1 e2, hy, h1, sub_self]
  simp only [hηd] at h2
  have e3 : Integrable (fun r => φ r * (u (r, y) - V (r, y))) (volume.restrict (Ioo a b)) :=
    hw.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hDφ)
  have e4 : Integrable (fun r => θ r * (u (r, y) - V (r, y))) (volume.restrict (Ioo a b)) :=
    hw.bdd_mul hθ.continuous.aestronglyMeasurable (ae_of_all _ hCθ)
  have h3 : ∫ r, φ r * (u (r, y) - V (r, y)) ∂volume.restrict (Ioo a b) = Cφ * c y := by
    have : ∫ r, (φ r * (u (r, y) - V (r, y)) - Cφ * (θ r * (u (r, y) - V (r, y))))
        ∂volume.restrict (Ioo a b) = 0 := by
      rw [← h2]
      congr 1
      funext r
      ring
    rw [integral_sub e3 (e4.const_mul Cφ), integral_const_mul] at this
    change _ = Cφ * ∫ r, θ r * (u (r, y) - V (r, y)) ∂volume.restrict (Ioo a b)
    linarith
  change ∫ r, φ r * (u (r, y) - V (r, y) - c y) ∂volume.restrict (Ioo a b) = 0
  have e5 : Integrable (fun r => c y * φ r) (volume.restrict (Ioo a b)) := hφint.const_mul (c y)
  calc ∫ r, φ r * (u (r, y) - V (r, y) - c y) ∂volume.restrict (Ioo a b)
      = ∫ r, (φ r * (u (r, y) - V (r, y)) - c y * φ r) ∂volume.restrict (Ioo a b) := by
        congr 1
        funext r
        ring
    _ = 0 := by
        rw [integral_sub e3 e5, integral_const_mul, h3, hφI]
        ring

/-- The continuous `L¹(ν)`-valued slice, for a general second factor `ν`. -/
theorem S1_main {β : Type*} [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν]
    {a b : ℝ} (hab : a < b) (u g : Lp ℝ 1 ((volume.restrict (Ioo a b)).prod ν))
    (HW : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      ∀ᵐ y ∂ν, ∫ r, deriv η r * u (r, y) ∂volume.restrict (Ioo a b) =
        -∫ r, η r * g (r, y) ∂volume.restrict (Ioo a b)) :
    ∃ U : C(Icc a b, Lp ℝ 1 ν),
      (∀ᵐ r ∂volume.restrict (Ioo a b), ⇑(U (projIcc a b hab.le r)) =ᵐ[ν] fun y => u (r, y)) ∧
      (∀ U' : C(Icc a b, Lp ℝ 1 ν),
        (∀ᵐ r ∂volume.restrict (Ioo a b),
          ⇑(U' (projIcc a b hab.le r)) =ᵐ[ν] fun y => u (r, y)) → U' = U) ∧
      AbsolutelyContinuousOnInterval (fun r => U (projIcc a b hab.le r)) a b ∧
      (∀ s t : Icc a b, s.val ≤ t.val →
        ⇑(U t - U s) =ᵐ[ν] fun y => ∫ r in s.val..t.val, g (r, y)) ∧
      (∀ t : Icc a b, ‖U t‖ ≤ (b - a)⁻¹ * ‖u‖ + ‖g‖) := by
  have hu : Integrable (⇑u) ((volume.restrict (Ioo a b)).prod ν) := L1.integrable_coeFn u
  have hg : Integrable (⇑g) ((volume.restrict (Ioo a b)).prod ν) := L1.integrable_coeFn g
  obtain ⟨c, hc, hrep⟩ := S1_slice_repr hab hu (Lp.stronglyMeasurable g) hg HW
  set V : ℝ → β → ℝ := fun t y =>
    ∫ s, (Iic t).indicator (fun s => g (s, y)) s ∂volume.restrict (Ioo a b) with hV_def
  have hgood : ∀ᵐ y ∂ν, Integrable (fun s => g (s, y)) (volume.restrict (Ioo a b)) :=
    hg.prod_left_ae
  have hV_sm : StronglyMeasurable (fun p : ℝ × β => V p.1 p.2) :=
    S1_stronglyMeasurable_prim (Lp.stronglyMeasurable g)
  have hVdiff : ∀ s t y, Integrable (fun s => g (s, y)) (volume.restrict (Ioo a b)) →
      V t y - V s y = ∫ r, ((Iic t).indicator (fun r => g (r, y)) r -
        (Iic s).indicator (fun r => g (r, y)) r) ∂volume.restrict (Ioo a b) := by
    intro s t y hy
    rw [integral_sub (hy.indicator measurableSet_Iic) (hy.indicator measurableSet_Iic)]
  have hVsub : ∀ s t y, Integrable (fun s => g (s, y)) (volume.restrict (Ioo a b)) →
      ‖V t y - V s y‖ ≤ ∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b) := by
    intro s t y hy
    rw [hVdiff s t y hy]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hy.norm
        (ae_of_all _ fun r => S1_norm_indicator_sub_le _ _ _ _))
  have hVb : ∀ y, Integrable (fun s => g (s, y)) (volume.restrict (Ioo a b)) → ∀ t,
      ‖V t y‖ ≤ ∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b) := by
    intro y hy t
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ fun s => norm_nonneg _) hy.norm
        (ae_of_all _ fun s => norm_indicator_le_norm_self _ _))
  have hG : Integrable (fun y => ∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b)) ν :=
    hg.norm.integral_prod_right
  have hVint : ∀ t, Integrable (V t) ν := fun t =>
    hG.mono' (hV_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (by filter_upwards [hgood] with y hy; exact hVb y hy t)
  have hUint : ∀ t, Integrable (fun y => c y + V t y) ν := fun t => hc.add (hVint t)
  let Uf : Icc a b → Lp ℝ 1 ν := fun t => (memLp_one_iff_integrable.2 (hUint t.val)).toLp _
  have hUf : ∀ t : Icc a b, ⇑(Uf t) =ᵐ[ν] fun y => c y + V t.val y := fun t =>
    MemLp.coeFn_toLp _
  -- the modulus of continuity `Φ`
  set k : ℝ → ℝ := fun r => ∫ y, ‖g (r, y)‖ ∂ν with hk_def
  have hk : Integrable k (volume.restrict (Ioo a b)) := hg.norm.integral_prod_left
  set Φ : ℝ → ℝ := fun x => ∫ r, (Iic x).indicator k r ∂volume.restrict (Ioo a b) with hΦ_def
  have hJQ : ∀ t, Integrable (fun z : ℝ × β => (Iic t).indicator (fun r => ‖g (r, z.2)‖) z.1)
      ((volume.restrict (Ioo a b)).prod ν) := by
    intro t
    refine (hg.norm.indicator
      ((measurableSet_Iic : MeasurableSet (Iic t)).preimage measurable_fst)).congr
      (ae_of_all _ fun z => ?_)
    by_cases hz : z.1 ≤ t <;> simp [Set.indicator, hz]
  have hJΦ : ∀ t, ∫ y, (∫ r, (Iic t).indicator (fun r => ‖g (r, y)‖) r
      ∂volume.restrict (Ioo a b)) ∂ν = Φ t := by
    intro t
    rw [← integral_prod_symm _ (hJQ t), integral_prod _ (hJQ t)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr : r ≤ t <;> simp [Set.indicator, hr, k]
  have hincr : ∀ s t : Icc a b, s.val ≤ t.val → ‖Uf t - Uf s‖ ≤ Φ t.val - Φ s.val := by
    intro s t hst
    rw [L1.norm_eq_integral_norm, ← hJΦ, ← hJΦ,
      ← integral_sub ((hJQ t.val).integral_prod_right) ((hJQ s.val).integral_prod_right)]
    refine integral_mono_ae (L1.integrable_coeFn _).norm
      (((hJQ t.val).integral_prod_right).sub ((hJQ s.val).integral_prod_right)) ?_
    filter_upwards [Lp.coeFn_sub (Uf t) (Uf s), hUf t, hUf s, hgood] with y h1 h2 h3 hy
    rw [h1, Pi.sub_apply, h2, h3,
      show c y + V t.val y - (c y + V s.val y) = V t.val y - V s.val y by
          ring, hVdiff s.val t.val y hy]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [integral_congr_ae (ae_of_all _ fun r => S1_norm_indicator_sub_eq hst _ r),
      integral_sub (hy.norm.indicator measurableSet_Iic) (hy.norm.indicator measurableSet_Iic)]
  have hΦeq : ∀ x ∈ Icc a b, Φ x = ∫ r in a..x, k r := fun x hx =>
    S1_integral_indicator_Iic hx.1 hx.2 k
  have hkii : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hk
  have hΦAC : AbsolutelyContinuousOnInterval Φ a b :=
    (hkii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr fun x hx =>
      (hΦeq x (by rwa [uIcc_of_le hab.le] at hx)).symm
  have hdist : ∀ s t : Icc a b, dist (Uf s) (Uf t) ≤ dist (Φ s.val) (Φ t.val) := by
    intro s t
    rcases le_total s.val t.val with hst | hts
    · rw [dist_comm, dist_eq_norm, Real.dist_eq]
      exact (hincr s t hst).trans ((le_abs_self _).trans (abs_sub_comm _ _).le)
    · rw [dist_eq_norm, Real.dist_eq]
      exact (hincr t s hts).trans (le_abs_self _)
  have hΦon : ContinuousOn Φ (Icc a b) := by
    have := hΦAC.continuousOn
    rwa [uIcc_of_le hab.le] at this
  have hΦc : Continuous (fun t : Icc a b => Φ t.val) := hΦon.domRestrict
  have hUc : Continuous Uf := by
    rw [continuous_iff_continuousAt]
    intro t0
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun t => dist_nonneg) (fun t => hdist t t0) ?_
    exact tendsto_iff_dist_tendsto_zero.1 (hΦc.tendsto t0)
  let U : C(Icc a b, Lp ℝ 1 ν) := ⟨Uf, hUc⟩
  have hrep' : ∀ᵐ r ∂volume.restrict (Ioo a b),
      ⇑(U (projIcc a b hab.le r)) =ᵐ[ν] fun y => u (r, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrep, ae_restrict_mem measurableSet_Ioo]
      with r hr hrI
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hrI)]
    filter_upwards [hUf ⟨r, Ioo_subset_Icc_self hrI⟩, hr] with y h1 h2
    exact h1.trans h2.symm
  refine ⟨U, hrep', ?_, ?_, ?_, ?_⟩
  · intro U' hU'
    have hae : ∀ᵐ r ∂volume.restrict (Ioo a b),
        U' (projIcc a b hab.le r) = U (projIcc a b hab.le r) := by
      filter_upwards [hU', hrep'] with r h1 h2
      exact Lp.ext (h1.trans h2.symm)
    have hEq := Measure.eqOn_Icc_of_ae_eq (μ := volume) hab.ne
      (f := fun r => U' (projIcc a b hab.le r)) (g := fun r => U (projIcc a b hab.le r))
      (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae)
      (U'.continuous.comp continuous_projIcc).continuousOn
      (U.continuous.comp continuous_projIcc).continuousOn
    refine ContinuousMap.ext fun t => ?_
    simpa [projIcc_val] using hEq t.property
  · have hFΦ : ∀ x ∈ uIcc a b, ∀ x' ∈ uIcc a b,
        dist (U (projIcc a b hab.le x)) (U (projIcc a b hab.le x')) ≤ dist (Φ x) (Φ x') := by
      intro x hx x' hx'
      rw [uIcc_of_le hab.le] at hx hx'
      rw [projIcc_of_mem _ hx, projIcc_of_mem _ hx']
      exact hdist ⟨x, hx⟩ ⟨x', hx'⟩
    unfold AbsolutelyContinuousOnInterval at hΦAC ⊢
    refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg fun i _ => dist_nonneg)
      ?_ hΦAC
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun E hE => Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hE1, -⟩ := hE
    exact hFΦ _ (hE1 i hi).1 _ (hE1 i hi).2
  · intro s t hst
    change ⇑(Uf t - Uf s) =ᵐ[ν] _
    filter_upwards [Lp.coeFn_sub (Uf t) (Uf s), hUf t, hUf s, hgood] with y h1 h2 h3 hy
    rw [h1, Pi.sub_apply, h2, h3,
      show c y + V t.val y - (c y + V s.val y) = V t.val y - V s.val y by ring]
    have hii : IntervalIntegrable (fun r => g (r, y)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hy
    have hmem : ∀ x : Icc a b, x.val ∈ uIcc a b := fun x => by
      rw [uIcc_of_le hab.le]
      exact x.property
    have e1 : V t.val y = ∫ r in a..t.val, g (r, y) :=
        S1_integral_indicator_Iic t.property.1 t.property.2 _
    have e2 : V s.val y = ∫ r in a..s.val, g (r, y) :=
        S1_integral_indicator_Iic s.property.1 s.property.2 _
    rw [e1, e2, intervalIntegral.integral_interval_sub_left
      (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem t)))
      (hii.mono_set (uIcc_subset_uIcc left_mem_uIcc (hmem s)))]
  · intro t
    change ‖Uf t‖ ≤ _
    have hba : 0 < b - a := sub_pos.2 hab
    have hμIr : (volume.restrict (Ioo a b)).real univ = b - a := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.toReal_ofReal hba.le]
    have hnorm : ‖Uf t‖ = ∫ y, ‖c y + V t.val y‖ ∂ν := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae (by filter_upwards [hUf t] with y hy; rw [hy])
    have hpt : ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod ν, ‖c z.2 + V t.val z.2‖ ≤
        ‖u z‖ + ∫ s, ‖g (s, z.2)‖ ∂volume.restrict (Ioo a b) := by
      filter_upwards [hrep, Measure.quasiMeasurePreserving_snd.ae hgood] with z hz hzy
      have hz' : u z = c z.2 + V z.1 z.2 := hz
      rw [show c z.2 + V t.val z.2 = u z + (V t.val z.2 - V z.1 z.2) by rw [hz']; ring]
      exact (norm_add_le _ _).trans (add_le_add (le_refl _) (hVsub z.1 t.val z.2 hzy))
    have hmono : ∫ z, ‖c z.2 + V t.val z.2‖ ∂(volume.restrict (Ioo a b)).prod ν ≤
        ∫ z, (‖u z‖ + ∫ s, ‖g (s, z.2)‖ ∂volume.restrict (Ioo a b))
          ∂(volume.restrict (Ioo a b)).prod ν :=
      integral_mono_ae ((hUint t.val).norm.comp_snd _) (hu.norm.add (hG.comp_snd _)) hpt
    rw [integral_fun_snd (fun y => ‖c y + V t.val y‖), integral_add hu.norm (hG.comp_snd _),
      integral_fun_snd (fun y => ∫ s, ‖g (s, y)‖ ∂volume.restrict (Ioo a b)), hμIr,
      smul_eq_mul, smul_eq_mul, ← integral_prod_symm _ hg.norm, ← L1.norm_eq_integral_norm,
      ← L1.norm_eq_integral_norm, ← hnorm] at hmono
    calc ‖Uf t‖ = (b - a)⁻¹ * ((b - a) * ‖Uf t‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
      _ ≤ (b - a)⁻¹ * (‖u‖ + (b - a) * ‖g‖) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hba.le)
      _ = (b - a)⁻¹ * ‖u‖ + ‖g‖ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]

end PLaplace

end S1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

/-- Testing the first weak partial with `η(r) ζ(y)` and Fubini give the curried identity
`∫ η' u(·, y) = -∫ η g(·, y)` for a.e. `y`. -/
theorem weak_first_curry_test {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (hlh : ∀ i, l i < h i)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g) :
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b →
      ∀ᵐ y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)),
        ∫ r, deriv η r * u (r, y) ∂volume.restrict (Set.Ioo a b) =
          -∫ r, η r * g (r, y) ∂volume.restrict (Set.Ioo a b) := by
  have _ : a < b ∧ ∀ i, l i < h i := ⟨hab, hlh⟩
  intro η hη hηc hηs
  have hBo : IsOpen (Set.univ.pi fun i => Set.Ioo (l i) (h i)) :=
    isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
  have hBm := hBo.measurableSet
  have hη1 : Continuous (deriv η) := hη.continuous_deriv (by simp)
  obtain ⟨C1, hC1⟩ := hη1.bounded_above_of_compact_support hηc.deriv
  obtain ⟨C0, hC0⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hu1 : Integrable (fun z : ℝ × (Fin m → ℝ) => deriv η z.1 * u z)
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) :=
    (L1.integrable_coeFn u).bdd_mul (hη1.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hC1 z.1)
  have hg1 : Integrable (fun z : ℝ × (Fin m → ℝ) => η z.1 * g z)
      ((volume.restrict (Set.Ioo a b)).prod
        (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) :=
    (L1.integrable_coeFn g).bdd_mul (hη.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hC0 z.1)
  set F : (Fin m → ℝ) → ℝ := fun y =>
    ∫ r, (deriv η r * u (r, y) + η r * g (r, y)) ∂volume.restrict (Set.Ioo a b) with hF_def
  have hF : Integrable F (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))) :=
    (hu1.add hg1).integral_prod_right
  have key := hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := F)
    (show IntegrableOn F (Set.univ.pi fun i => Set.Ioo (l i) (h i)) volume from
      hF).locallyIntegrableOn ?_
  · have key' : ∀ᵐ y ∂volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)), F y = 0 :=
      (ae_restrict_iff' hBm).2 key
    filter_upwards [key', hu1.prod_left_ae, hg1.prod_left_ae] with y h0 hyu hyg
    simp only [hF_def] at h0
    rw [integral_add hyu hyg] at h0
    linarith
  · intro ζ hζ hζc hζs
    obtain ⟨D, hD⟩ := hζ.continuous.bounded_above_of_compact_support hζc
    have hψ := hd (fun z => η z.1 * ζ z.2) ((hη.comp contDiff_fst).mul (hζ.comp contDiff_snd))
      (IsCompact.of_isClosed_subset (IsCompact.prod hηc hζc) (isClosed_tsupport _)
        (S1_tsupport_tensor_subset η ζ))
      ((S1_tsupport_tensor_subset η ζ).trans (Set.prod_mono hηs hζs))
    have hint : Integrable
        (fun z : ℝ × (Fin m → ℝ) => ζ z.2 * (deriv η z.1 * u z + η z.1 * g z))
        ((volume.restrict (Set.Ioo a b)).prod
          (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) :=
      (hu1.add hg1).bdd_mul (hζ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hD z.2)
    have hu2 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
        u z * fderiv ℝ (fun z : ℝ × (Fin m → ℝ) => η z.1 * ζ z.2) z (1, 0))
        ((volume.restrict (Set.Ioo a b)).prod
          (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
      refine (hu1.bdd_mul (hζ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hD z.2)).congr (ae_of_all _ fun z => ?_)
      simp only [Function.comp_apply]
      rw [S1_tensor_fderiv (hη.differentiable (by simp)) (hζ.differentiable (by simp))]
      ring
    have hg2 : Integrable (fun z : ℝ × (Fin m → ℝ) => g z * (η z.1 * ζ z.2))
        ((volume.restrict (Set.Ioo a b)).prod
          (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
      refine (hg1.bdd_mul (hζ.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hD z.2)).congr (ae_of_all _ fun z => ?_)
      simp only [Function.comp_apply]
      ring
    calc ∫ y, ζ y • F y
        = ∫ y in Set.univ.pi fun i => Set.Ioo (l i) (h i), ζ y • F y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          rw [image_eq_zero_of_notMem_tsupport (fun hy' => hy (hζs hy')), zero_smul]
      _ = ∫ y in Set.univ.pi fun i => Set.Ioo (l i) (h i),
            ∫ r, ζ y * (deriv η r * u (r, y) + η r * g (r, y)) ∂volume.restrict (Set.Ioo a b) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [hF_def, smul_eq_mul]
          rw [integral_const_mul]
      _ = ∫ z, ζ z.2 * (deriv η z.1 * u z + η z.1 * g z) ∂((volume.restrict (Set.Ioo a b)).prod
            (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) :=
          (integral_prod_symm _ hint).symm
      _ = ∫ z, u z * fderiv ℝ (fun z : ℝ × (Fin m → ℝ) => η z.1 * ζ z.2) z (1, 0)
            ∂((volume.restrict (Set.Ioo a b)).prod
              (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) +
          ∫ z, g z * (η z.1 * ζ z.2) ∂((volume.restrict (Set.Ioo a b)).prod
              (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))) := by
          rw [← integral_add hu2 hg2]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only
          rw [S1_tensor_fderiv (hη.differentiable (by simp)) (hζ.differentiable (by simp))]
          ring
      _ = 0 := by rw [hψ]; ring

/-- The `L¹(B)` slices have a unique continuous representative on `[a, b]`; it is absolutely
continuous, its increments are the integrals of `g`, and it obeys the uniform bound
`‖U t‖ ≤ ‖u‖₁ / (b - a) + ‖g‖₁`. -/
theorem exists_unique_continuous_slice {m : ℕ} (a b : ℝ) (hab : a < b) (l h : Fin m → ℝ)
    (hlh : ∀ i, l i < h i)
    (u g : Lp ℝ 1 ((volume.restrict (Set.Ioo a b)).prod
      (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))))
    (hd : HasWeakFirstPartialOnBox a b l h u g) :
    ∃ U : C(Set.Icc a b, Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))),
      IsSliceRep a b hab l h u U ∧
      (∀ U' : C(Set.Icc a b,
          Lp ℝ 1 (volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i)))),
        IsSliceRep a b hab l h u U' → U' = U) ∧
      AbsolutelyContinuousOnInterval (fun r => U (Set.projIcc a b hab.le r)) a b ∧
      (∀ s t : Set.Icc a b, s.val ≤ t.val →
        ⇑(U t - U s) =ᵐ[volume.restrict (Set.univ.pi fun i => Set.Ioo (l i) (h i))]
          fun y => ∫ r in s.val..t.val, g (r, y)) ∧
      (∀ t : Set.Icc a b, ‖U t‖ ≤ (b - a)⁻¹ * ‖u‖ + ‖g‖) := by
  exact S1_main hab u g (weak_first_curry_test a b hab l h hlh u g hd)

end PLaplace

end
