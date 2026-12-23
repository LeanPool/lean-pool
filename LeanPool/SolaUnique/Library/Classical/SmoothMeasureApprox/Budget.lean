/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# The smooth budget identity

For a bounded open `Ω ⊆ ℝⁿ`, `M > 0` and `v ∈ W^{1,p}_0(Ω)`, the supremum in `EReal` of
`∫_Ω f v` over smooth tests `f ∈ C^∞_c(Ω)` with `∫_Ω |f| ≤ M` equals `M ‖v‖_{L^∞(Ω)}`, computed in
`ℝ≥0∞` (and `+∞` when `v` is unbounded): `PLaplace.iSup_smooth_budget_eq`.

The bound `≤` is `|∫ f v| ≤ ‖v‖_∞ ∫ |f|`. For `≥`, given `0 ≤ t` below the essential supremum of
`|v|`, one of the sets `{v > t}`, `{-v > t}` has positive measure in `Ω`; take a compact `K` of
positive measure inside it, an open `V ⊇ K` in `Ω` with `|V \ K|` small, and a smooth Urysohn
function `χ` with `χ = 1` on `K` and support `V`. The test `M χ / |V|` has mass at most `M`, and
its pairing with `±v` is at least `M (t |K| - ∫_{V \ K} |v|) / |V|`, which tends to `M t` by
absolute continuity of the integral of `|v|`.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace

section Y2Helpers

/-- The negative of a Dirichlet smooth test is a Dirichlet smooth test. -/
theorem Y2_isSmoothTest_neg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    Problem.dirichlet.IsSmoothTest Ω (fun x => -f x) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨h1.neg, h2.neg, ?_⟩
  change tsupport (-f) ⊆ (Ω : Set (Fin n → ℝ))
  rw [tsupport_neg]
  exact h3

/-- The upper bound: the pairing of a smooth test of mass at most `M` with `v` is at most
`M ‖v‖_{L^∞(Ω)}`. -/
theorem Y2_integral_mul_le {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (v : (Fin n → ℝ) → ℝ) (M : NNReal) (hM : 0 < M) (f : (Fin n → ℝ) → ℝ)
    (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hfM : ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ (M : ℝ)) :
    ((∫ x in (Ω : Set (Fin n → ℝ)), f x * v x : ℝ) : EReal) ≤
      (((M : ℝ≥0∞) * essSup (fun x => ENNReal.ofReal |v x|)
        (volume.restrict (Ω : Set (Fin n → ℝ))) : ℝ≥0∞) : EReal) := by
  obtain ⟨h1, h2, _⟩ := hf
  set e := essSup (fun x => ENNReal.ofReal |v x|) (volume.restrict (Ω : Set (Fin n → ℝ)))
    with he_def
  by_cases he : e = ⊤
  · have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
    rw [he, ENNReal.mul_top hM0, EReal.coe_ennreal_top]
    exact le_top
  set C := e.toReal with hC_def
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hvC : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |v x| ≤ C :=
    (ENNReal.ae_le_essSup (fun x => ENNReal.ofReal |v x|)).mono fun x hx =>
      (ENNReal.ofReal_le_iff_le_toReal he).1 hx
  have hfi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (h1.continuous.integrable_of_hasCompactSupport h2).restrict
  have key : (∫ x in (Ω : Set (Fin n → ℝ)), f x * v x) ≤ (M : ℝ) * C := by
    calc (∫ x in (Ω : Set (Fin n → ℝ)), f x * v x)
        ≤ ‖∫ x in (Ω : Set (Fin n → ℝ)), f x * v x‖ := le_abs_self _
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), |f x| * C :=
          norm_integral_le_of_norm_le (hfi.abs.mul_const C) (hvC.mono fun x hx => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      _ = (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) * C := integral_mul_const _ _
      _ ≤ (M : ℝ) * C := mul_le_mul_of_nonneg_right hfM hC0
  have hMe : (M : ℝ≥0∞) * e = ENNReal.ofReal ((M : ℝ) * C) := by
    rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal, hC_def,
      ENNReal.ofReal_toReal he]
  rw [hMe, EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.2 (key.trans (le_max_left _ _))

/-- The core of the lower bound: if `{w > t}` has positive measure in `Ω` and `0 ≤ s < M t`, a
smooth test of mass at most `M` pairs with `w` to more than `s`. -/
theorem Y2_exists_smooth_gt {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {w : (Fin n → ℝ) → ℝ} (hwm : Measurable w)
    (hwi : Integrable w (volume.restrict (Ω : Set (Fin n → ℝ)))) {t s : ℝ} (M : NNReal)
    (hM : 0 < M) (hs : 0 ≤ s) (hst : s < M * t)
    (hpos : volume.restrict (Ω : Set (Fin n → ℝ)) {x | t < w x} ≠ 0) :
    ∃ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ (M : ℝ) ∧
      s < ∫ x in (Ω : Set (Fin n → ℝ)), f x * w x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hlm : MeasurableSet {x | t < w x} := measurableSet_lt measurable_const hwm
  -- a compact set of positive measure on which `w > t`
  have hA0 : volume ({x | t < w x} ∩ (Ω : Set (Fin n → ℝ))) ≠ 0 := by
    rwa [Measure.restrict_apply hlm] at hpos
  have hAfin : volume ({x | t < w x} ∩ (Ω : Set (Fin n → ℝ))) ≠ ⊤ :=
    ne_top_of_le_ne_top hΩ (measure_mono Set.inter_subset_right)
  obtain ⟨K, hKA, hKc, hK0⟩ :=
    (hlm.inter hΩm).exists_lt_isCompact_of_ne_top hAfin (pos_iff_ne_zero.2 hA0)
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hKΩ : K ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx => (hKA hx).2
  set κ := (volume K).toReal with hκ_def
  have hκ : 0 < κ := ENNReal.toReal_pos hK0.ne' hKfin
  -- the error parameters
  set gap := ((M : ℝ) * t - s) * κ with hgap_def
  have hgap : 0 < gap := mul_pos (sub_pos.2 hst) hκ
  set ε := gap / (2 * M) with hε_def
  have hε : 0 < ε := by positivity
  set δ := gap / (2 * (s + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hlin : ∫⁻ x, ‖w x‖ₑ ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ :=
    hwi.hasFiniteIntegral.ne
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hlin
    (ENNReal.ofReal_pos.2 hε).ne'
  have hmin : min δ₀ (ENNReal.ofReal δ) ≠ 0 :=
    (lt_min hδ₀ (ENNReal.ofReal_pos.2 hδ)).ne'
  obtain ⟨U, hKU, hUo, -, hUK⟩ := hKm.exists_isOpen_sdiff_lt hKfin hmin
  -- a smooth Urysohn function for `K` inside `U ∩ Ω`
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hKc (hUo.inter Ω.isOpen)
      (Set.subset_inter hKU hKΩ)
  obtain ⟨χ, hχd, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo hKc.isClosed hKV
  have hVm : MeasurableSet V := hVo.measurableSet
  have hVΩ : V ⊆ (Ω : Set (Fin n → ℝ)) :=
    subset_closure.trans (hVU.trans Set.inter_subset_right)
  have hVKU : V \ K ⊆ U \ K :=
    Set.sdiff_subset_sdiff_left (subset_closure.trans (hVU.trans Set.inter_subset_left))
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr ⟨x, rfl⟩).1
  have hχle : ∀ x, χ x ≤ 1 := fun x => (hχr ⟨x, rfl⟩).2
  have hχV : ∀ x, x ∉ V → χ x = 0 := fun x hx => by
    rw [← hχs] at hx
    exact Function.notMem_support.1 hx
  have hχK : ∀ x, x ∈ K → χ x = 1 := fun x hx => (hχ1 x).1 hx
  have hχts : tsupport χ ⊆ (Ω : Set (Fin n → ℝ)) := by
    rw [tsupport, hχs]
    exact hVU.trans Set.inter_subset_right
  have hχc : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχs]
    exact hVc
  have hχi : Integrable χ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hχd.continuous.integrable_of_hasCompactSupport hχc).restrict
  -- measures of `K`, `V` and `V \ K`
  have hVfin : volume V ≠ ⊤ := ne_top_of_le_ne_top hΩ (measure_mono hVΩ)
  set Vr := (volume V).toReal with hVr_def
  have hKVr : κ ≤ Vr := ENNReal.toReal_mono hVfin (measure_mono hKV)
  have hVpos : 0 < Vr := hκ.trans_le hKVr
  have hVKδ : volume (V \ K) < min δ₀ (ENNReal.ofReal δ) :=
    (measure_mono hVKU).trans_lt hUK
  have hVlt : Vr < κ + δ := by
    have h1 : volume V ≤ volume K + volume (V \ K) :=
      (measure_mono (fun x hx => by
        by_cases hxK : x ∈ K
        · exact Or.inl hxK
        · exact Or.inr ⟨hx, hxK⟩)).trans (measure_union_le _ _)
    have h2 : volume V < volume K + ENNReal.ofReal δ :=
      h1.trans_lt (ENNReal.add_lt_add_left hKfin (hVKδ.trans_le (min_le_right _ _)))
    have h3 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) h2
    rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h3
  have hμK : (volume.restrict (Ω : Set (Fin n → ℝ))).real K = κ := by
    rw [measureReal_def, Measure.restrict_apply hKm, Set.inter_eq_left.2 hKΩ]
  have hμV : (volume.restrict (Ω : Set (Fin n → ℝ))).real V = Vr := by
    rw [measureReal_def, Measure.restrict_apply hVm, Set.inter_eq_left.2 hVΩ]
  -- the error term `η = ∫_{V \ K} |w|`
  set η := ∫ x in V \ K, |w x| ∂(volume.restrict (Ω : Set (Fin n → ℝ))) with hη_def
  have hη : η < ε := by
    have hμVK : volume.restrict (Ω : Set (Fin n → ℝ)) (V \ K) < δ₀ := by
      rw [Measure.restrict_apply (hVm.diff hKm)]
      exact (measure_mono Set.inter_subset_left).trans_lt (hVKδ.trans_le (min_le_left _ _))
    have h1 := hδ₀' (V \ K) hμVK
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hwi.restrict] at h1
    simp only [Real.norm_eq_abs] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h1
  -- the test
  set c := (M : ℝ) / Vr with hc_def
  have hc0 : 0 ≤ c := by positivity
  refine ⟨fun x => c * χ x, ⟨contDiff_const.mul hχd, ?_, ?_⟩, ?_, ?_⟩
  · exact HasCompactSupport.mul_left (f := fun _ => c) hχc
  · exact tsupport_mul_subset_right.trans hχts
  · -- the mass
    have h1 : ∫ x in (Ω : Set (Fin n → ℝ)), χ x ≤ Vr := by
      rw [← hμV, ← integral_indicator_one hVm]
      refine integral_mono hχi ((integrable_const (1 : ℝ)).indicator hVm) fun x => ?_
      by_cases hxV : x ∈ V
      · rw [Set.indicator_of_mem hxV]
        exact hχle x
      · rw [Set.indicator_of_notMem hxV, hχV x hxV]
    calc ∫ x in (Ω : Set (Fin n → ℝ)), |c * χ x|
        = ∫ x in (Ω : Set (Fin n → ℝ)), c * χ x := by
          congr 1
          funext x
          exact abs_of_nonneg (mul_nonneg hc0 (hχ0 x))
      _ = c * ∫ x in (Ω : Set (Fin n → ℝ)), χ x := integral_const_mul _ _
      _ ≤ c * Vr := mul_le_mul_of_nonneg_left h1 hc0
      _ = M := div_mul_cancel₀ _ hVpos.ne'
  · -- the pairing
    have hpt : ∀ x, K.indicator (fun _ => t) x - (V \ K).indicator (fun x => |w x|) x ≤
        χ x * w x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK,
          Set.indicator_of_notMem (show x ∉ V \ K from fun h => h.2 hxK), hχK x hxK]
        have : t < w x := (hKA hxK).1
        linarith
      · rw [Set.indicator_of_notMem hxK]
        by_cases hxV : x ∈ V
        · have hxVK : x ∈ V \ K := ⟨hxV, hxK⟩
          rw [Set.indicator_of_mem hxVK]
          have ha : 0 ≤ χ x * (w x + |w x|) :=
            mul_nonneg (hχ0 x) (by linarith [neg_abs_le (w x)])
          have hb := mul_nonneg (sub_nonneg.2 (hχle x)) (abs_nonneg (w x))
          nlinarith
        · rw [Set.indicator_of_notMem (show x ∉ V \ K from fun h => hxV h.1), hχV x hxV]
          simp
    have hlow : κ * t - η ≤ ∫ x in (Ω : Set (Fin n → ℝ)), χ x * w x := by
      have hi1 : Integrable (K.indicator (fun _ => t))
          (volume.restrict (Ω : Set (Fin n → ℝ))) := (integrable_const t).indicator hKm
      have hi2 : Integrable ((V \ K).indicator (fun x => |w x|))
          (volume.restrict (Ω : Set (Fin n → ℝ))) := hwi.abs.indicator (hVm.diff hKm)
      have hi3 : Integrable (fun x => χ x * w x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        hwi.bdd_mul (c := 1) hχd.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)]
            exact hχle x)
      have h : ∫ x in (Ω : Set (Fin n → ℝ)),
          (K.indicator (fun _ => t) x - (V \ K).indicator (fun x => |w x|) x) ≤
          ∫ x in (Ω : Set (Fin n → ℝ)), χ x * w x :=
        integral_mono (hi1.sub hi2) hi3 hpt
      rw [integral_sub hi1 hi2, integral_indicator_const t hKm, hμK,
        integral_indicator (hVm.diff hKm), smul_eq_mul] at h
      exact h
    have harith : s * Vr < M * (t * κ - η) := by
      have h1 : s * Vr ≤ s * (κ + δ) := mul_le_mul_of_nonneg_left hVlt.le hs
      have h2 : s * δ < gap / 2 := by
        rw [hδ_def, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      have h3 : (M : ℝ) * η < gap / 2 := by
        have := mul_lt_mul_of_pos_left hη hMr
        rwa [hε_def, mul_div_assoc', mul_comm (2 : ℝ), ← div_div,
          mul_div_cancel_left₀ _ hMr.ne'] at this
      have h4 : gap = M * t * κ - s * κ := by rw [hgap_def]; ring
      nlinarith
    calc s < c * (κ * t - η) := by
          rw [hc_def, div_mul_eq_mul_div, lt_div_iff₀ hVpos]
          linarith [harith]
      _ ≤ c * ∫ x in (Ω : Set (Fin n → ℝ)), χ x * w x := mul_le_mul_of_nonneg_left hlow hc0
      _ = ∫ x in (Ω : Set (Fin n → ℝ)), c * χ x * w x := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring

end Y2Helpers

/-- For `M > 0` and `v ∈ W^{1,p}_0(Ω)`, the supremum of `∫_Ω f v` over smooth tests `f` with
`∫_Ω |f| ≤ M` is `M ‖v‖_{L^∞(Ω)}`, possibly `+∞`. -/
theorem iSup_smooth_budget_eq {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (v : zeroTraceSubspace Ω p) (M : NNReal) (hM : 0 < M) :
    (⨆ f : {f : (Fin n → ℝ) → ℝ // Problem.dirichlet.IsSmoothTest Ω f ∧
        ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ (M : ℝ)},
      ((∫ x in (Ω : Set (Fin n → ℝ)), f.1 x * (v : SobolevSpace Ω p).value x : ℝ) : EReal)) =
      (((M : ℝ≥0∞) * essSup (fun x => ENNReal.ofReal |(v : SobolevSpace Ω p).value x|)
        (volume.restrict (Ω : Set (Fin n → ℝ))) : ℝ≥0∞) : EReal) := by
  set u : (Fin n → ℝ) → ℝ := ⇑(v : SobolevSpace Ω p).value with hu_def
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩfin
  have hum : Measurable u := (Lp.stronglyMeasurable _).measurable
  have hui : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp (v : SobolevSpace Ω p).value).integrable (ENNReal.one_le_ofReal.2 hp.le)
  refine le_antisymm (iSup_le fun f => Y2_integral_mul_le Ω u M hM f.1 f.2.1 f.2.2) ?_
  set e := essSup (fun x => ENNReal.ofReal |u x|) (volume.restrict (Ω : Set (Fin n → ℝ)))
    with he_def
  refine le_of_forall_lt fun c hc => ?_
  rw [lt_iSup_iff]
  have hzero : ∀ c : EReal, c < 0 → ∃ f : {f : (Fin n → ℝ) → ℝ //
      Problem.dirichlet.IsSmoothTest Ω f ∧ ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ (M : ℝ)},
      c < ((∫ x in (Ω : Set (Fin n → ℝ)), f.1 x * u x : ℝ) : EReal) := fun c hc =>
    ⟨⟨0, isSmoothTest_zero Problem.dirichlet Ω, by simp⟩, by simpa using hc⟩
  induction c using EReal.rec with
  | bot => exact hzero ⊥ (EReal.bot_lt_zero)
  | top => exact absurd hc (not_top_lt)
  | coe s =>
    by_cases hs : s < 0
    · exact hzero s (EReal.coe_lt_coe_iff.2 hs)
    rw [not_lt] at hs
    have hc' : ENNReal.ofReal s < (M : ℝ≥0∞) * e := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hs]
      exact hc
    obtain ⟨b, hb1, hb2⟩ := exists_between (ENNReal.div_lt_of_lt_mul' hc')
    have hbtop : b ≠ ⊤ := hb2.ne_top
    set t := b.toReal with ht_def
    have hst : s < M * t := by
      have h1 : ENNReal.ofReal s < (M : ℝ≥0∞) * b := by
        rw [mul_comm]
        exact (ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hM.ne'))
          (Or.inl ENNReal.coe_ne_top)).1 hb1
      have h2 := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hbtop) h1
      rwa [ENNReal.toReal_ofReal hs, ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
    have hpos : volume.restrict (Ω : Set (Fin n → ℝ)) {x | t < |u x|} ≠ 0 := by
      intro h0
      have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ENNReal.ofReal |u x| ≤ b := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
        have : |u x| ≤ t := not_lt.1 hx
        calc ENNReal.ofReal |u x| ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal this
          _ = b := ENNReal.ofReal_toReal hbtop
      exact absurd (essSup_le_of_ae_le b hae) (not_le.2 hb2)
    by_cases hplus : volume.restrict (Ω : Set (Fin n → ℝ)) {x | t < u x} = 0
    · have hminus : volume.restrict (Ω : Set (Fin n → ℝ)) {x | t < -u x} ≠ 0 := by
        intro hm
        apply hpos
        refine measure_mono_null (fun x hx => ?_) (measure_union_null hplus hm)
        have hx' : t < |u x| := hx
        exact lt_abs.1 hx'
      obtain ⟨f, hf, hfM, hfs⟩ := Y2_exists_smooth_gt Ω hΩfin hum.neg hui.neg M hM hs hst
        hminus
      refine ⟨⟨fun x => -f x, Y2_isSmoothTest_neg hf, ?_⟩, ?_⟩
      · simpa only [abs_neg] using hfM
      · refine EReal.coe_lt_coe_iff.2 (hfs.trans_eq ?_)
        congr 1
        funext x
        simp only [Pi.neg_apply]
        ring
    · obtain ⟨f, hf, hfM, hfs⟩ := Y2_exists_smooth_gt Ω hΩfin hum hui M hM hs hst hplus
      exact ⟨⟨f, hf, hfM⟩, EReal.coe_lt_coe_iff.2 hfs⟩

end PLaplace

end
