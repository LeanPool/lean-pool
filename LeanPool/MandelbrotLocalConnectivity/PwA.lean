/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA
public import LeanPool.MandelbrotLocalConnectivity.CanonC

/-!
# The width of a family of curves in the plane, part A: the basic laws

`notes-review/Bounds-blueprint.md`, package A1. One notion of width, `pw`, for families of curves
in `ℂ`: the infimum of `∫ ρ²` over the Borel metrics `ρ` for which all curves have
length at least 1. Curves on surfaces are read in the plane. Here: (W1) overflow, (W2) countable
subadditivity, (W3) images, (W4) preimages under maps of bounded degree, families of
infinite length, and the lower bound by the leaves of a rectangle.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Pw
open MLC.Surf MLC.CanonProof

/-- An open curve in `ℂ`, differentiable off a countable set of times. -/
structure Cv where
  /-- The initial parameter of the open interval of the curve. -/
  a : ℝ
  /-- The terminal parameter of the open interval of the curve. -/
  b : ℝ
  /-- The complex-valued parametrization of the curve. -/
  γ : ℝ → ℂ
  /-- The derivative on the complement of the countable exceptional set. -/
  γ' : ℝ → ℂ
  /-- The countable set of parameters excluded from the derivative requirement. -/
  X : Set ℝ
  lt : a < b
  cont : ContinuousOn γ (Ioo a b)
  cnt : X.Countable
  der : ∀ t ∈ Ioo a b \ X, HasDerivAt γ (γ' t) t

/-- The length of `c` for the metric `ρ|dz|`. -/
noncomputable def Cv.len (ρ : ℂ → ℝ≥0∞) (c : Cv) : ℝ≥0∞ :=
  ∫⁻ t in Ioo c.a c.b, ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖

/-- `ρ` is admissible for `Γ`. -/
def Adm (ρ : ℂ → ℝ≥0∞) (Γ : Set Cv) : Prop := Measurable ρ ∧ ∀ c ∈ Γ, 1 ≤ c.len ρ

/-- **The width** of a family of curves (the reciprocal of its extremal length). -/
noncomputable def pw (Γ : Set Cv) : ℝ≥0∞ := ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Adm ρ Γ), ∫⁻ z, ρ z ^ 2

/-- `c'` is a part of `c`. -/
def Part (c' c : Cv) : Prop := Ioo c'.a c'.b ⊆ Ioo c.a c.b ∧ EqOn c'.γ c.γ (Ioo c'.a c'.b)

/-- `c` is the image of `g` under `P`. -/
def Img (P : ℂ → ℂ) (g c : Cv) : Prop :=
  g.a = c.a ∧ g.b = c.b ∧ ∀ t ∈ Ioo g.a g.b, c.γ t = P (g.γ t)

/-- `c` lies in `D`. -/
def In (c : Cv) (D : Set ℂ) : Prop := ∀ t ∈ Ioo c.a c.b, c.γ t ∈ D

/-- The metric `ρ`, pulled back by `P`. -/
noncomputable def pull (P : ℂ → ℂ) (ρ : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ρ (P z) * ENNReal.ofReal ‖deriv P z‖

/-! ## 1. Lengths -/

lemma pw_le {ρ : ℂ → ℝ≥0∞} {Γ : Set Cv} (h : Adm ρ Γ) : pw Γ ≤ ∫⁻ z, ρ z ^ 2 := iInf₂_le ρ h

lemma le_pw {A : ℝ≥0∞} {Γ : Set Cv} (h : ∀ ρ, Adm ρ Γ → A ≤ ∫⁻ z, ρ z ^ 2) : A ≤ pw Γ := le_iInf₂ h

lemma Cv.len_mono {ρ ρ' : ℂ → ℝ≥0∞} (c : Cv)
    (h : ∀ t ∈ Ioo c.a c.b, ρ (c.γ t) ≤ ρ' (c.γ t)) : c.len ρ ≤ c.len ρ' :=
  setLIntegral_mono' measurableSet_Ioo fun t ht => mul_le_mul' (h t ht) le_rfl

/-- Statements that hold off a countable set of times hold for almost all times. -/
lemma ae_of_countable {a b : ℝ} {X : Set ℝ} (hX : X.Countable) {p : ℝ → Prop}
    (h : ∀ t ∈ Ioo a b \ X, p t) : ∀ᵐ t ∂(volume.restrict (Ioo a b)), p t :=
  by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hX.measure_zero volume)] with t ht
    ht' using h t ⟨ht', ht⟩

/-- A part is not longer than the whole. -/
lemma Part.len_le {c' c : Cv} (h : Part c' c) (ρ : ℂ → ℝ≥0∞) : c'.len ρ ≤ c.len ρ := by
  calc
    c'.len ρ = ∫⁻ t in Ioo c'.a c'.b, ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖ :=
      by
      refine lintegral_congr_ae (ae_of_countable (c'.cnt.union c.cnt) fun t ht => ?_)
      have h1 := c'.der t ⟨ht.1, fun h => ht.2 (.inl h)⟩
      have h2 := c.der t ⟨h.1 ht.1, fun h => ht.2 (.inr h)⟩
      have h3 : c'.γ =ᶠ[𝓝 t] c.γ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht.1] with s hs using h.2 hs
      simp only [h.2 ht.1, h1.unique (h2.congr_of_eventuallyEq h3)]
    _ ≤ _ := lintegral_mono_set h.1

/-- The image of a curve under a holomorphic map. -/
noncomputable def Cv.map (g : Cv) {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P D) (hg : In g D) : Cv
    where
  a := g.a
  b := g.b
  γ t := P (g.γ t)
  γ' t := deriv P (g.γ t) * g.γ' t
  X := g.X
  lt := g.lt
  cont := hP.continuousOn.comp g.cont hg
  cnt := g.cnt
  der t ht := (hP.differentiableAt (hD.mem_nhds (hg t ht.1))).hasDerivAt.comp t (g.der t ht)

lemma Cv.map_img (g : Cv) {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P D) (hg : In g D) : Img P g (g.map hD hP hg) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- The length of an image is the length for the metric that is pulled back. -/
lemma Img.len_eq {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D)
    {g c : Cv} (hg : In g D) (h : Img P g c) (ρ : ℂ → ℝ≥0∞) : c.len ρ = g.len (pull P ρ) :=
  by
  rw [Cv.len, ← h.1, ← h.2.1]
  refine lintegral_congr_ae (ae_of_countable (g.cnt.union c.cnt) fun t ht => ?_)
  have h0 : t ∈ Ioo c.a c.b := by rw [← h.1, ← h.2.1]; exact ht.1
  have h1 :=
    (hP.differentiableAt (hD.mem_nhds (hg t ht.1))).hasDerivAt.comp t
      (g.der t ⟨ht.1, fun h => ht.2 (.inl h)⟩)
  have h2 := c.der t ⟨h0, fun h => ht.2 (.inr h)⟩
  have h3 : c.γ =ᶠ[𝓝 t] P ∘ g.γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht.1] with s hs using h.2.2 s hs
  simp only [h.2.2 t ht.1, pull, h2.unique (h1.congr_of_eventuallyEq h3), norm_mul,
    ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

/-- A curve does not move while it is in a countable set. -/
lemma Cv.ae_still (g : Cv) {C : Set ℂ} (hC : C.Countable) :
    ∀ᵐ t ∂(volume.restrict (Ioo g.a g.b)), g.γ t ∈ C → g.γ' t = 0 :=
  by
  let s : ℂ → Set ℝ := fun w => {t | g.γ t = w}
  have hN : (g.X ∪ ⋃ w ∈ C, {t ∈ s w | 𝓝[s w ∩ Ioi t] t = ⊥}).Countable :=
    g.cnt.union (hC.biUnion fun w _ => countable_setOfPred_isolated_right_within)
  refine ae_of_countable hN fun t ht htC => ?_
  have h1 := g.der t ⟨ht.1, fun h => ht.2 (.inl h)⟩
  have h2 : (𝓝[s (g.γ t) ∩ Ioi t] t).NeBot :=
    ⟨fun h => ht.2 (.inr (mem_iUnion₂.2 ⟨_, htC, rfl, h⟩))⟩
  have h3 : Tendsto (slope g.γ t) (𝓝[s (g.γ t) ∩ Ioi t] t) (𝓝 (g.γ' t)) :=
    (hasDerivAt_iff_tendsto_slope.1 h1).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx.2)
  refine tendsto_nhds_unique (h3.congr' ?_) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : g.γ x = g.γ t := hx.1
  simp [slope, this]

/-! ## 2. Pushing and pulling metrics -/

lemma isOpen_noncrit {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D)
    : IsOpen {z ∈ D | deriv P z ≠ 0} :=
  (hP.deriv hD).continuousOn.isOpen_inter_preimage hD isOpen_ne

/--
**Pushing a metric forward** by a holomorphic map. No bound on the degree, and the area is that of
any set `F` that contains the curves in
question; for periodic maps `F` can be a fundamental domain. -/
theorem push_metric {D F : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D)
    (hF : MeasurableSet F) (hFD : F ⊆ D) {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ z, ρ z ^ 2 ≤ ∫⁻ z in F, σ z ^ 2 ∧ ∀ z ∈ F, deriv P z ≠ 0 → σ z ≤ pull P ρ z :=
  by
  have hV := isOpen_noncrit hD hP
  obtain ⟨ρ, h1, h2, h3⟩ :=
    push (V := {z ∈ D | deriv P z ≠ 0}) (D := F ∩ {z ∈ D | deriv P z ≠ 0}) (W := univ) hV
      (P := P) (Q := P) (g := id) (hP.mono fun z hz => hz.1) (fun z hz => hz.2)
      (hP.continuousOn.mono fun z hz => hz.1) (fun _ _ => rfl)
      (fun _ _ => differentiableAt_id) (fun w _ => by simp [ContinuousLinearMap.det])
      (hF.inter hV.measurableSet) inter_subset_right MeasurableSet.univ (fun _ _ => trivial)
      hσ
  refine ⟨ρ, h1, ?_, fun z hz h => h3 z ⟨hz, hFD hz, h⟩⟩
  have h4 : AN id univ = volume := by simp [AN, ContinuousLinearMap.det]
  rw [h4] at h2
  exact h2.trans (lintegral_mono_set inter_subset_left)

/-- Lengths do not shrink when a metric is pushed forward. -/
lemma Img.le_len {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D)
    (hc : {z ∈ D | deriv P z = 0}.Countable) {σ ρ : ℂ → ℝ≥0∞}
    (h : ∀ z ∈ D, deriv P z ≠ 0 → σ z ≤ pull P ρ z) {g c : Cv} (hg : In g D)
    (hi : Img P g c) : g.len σ ≤ c.len ρ :=
  by
  rw [hi.len_eq hD hP hg]
  refine lintegral_mono_ae ?_
  filter_upwards [g.ae_still hc, ae_restrict_mem measurableSet_Ioo] with t h1 h2
  by_cases h3 : deriv P (g.γ t) = 0
  · simp [h1 ⟨hg t h2, h3⟩]
  · exact mul_le_mul' (h _ (hg t h2) h3) le_rfl

/-- **The area of a metric that is pulled back** by a map of degree at most `d` grows at most by
the factor `d`. -/
theorem pull_area {D : Set ℂ} (hD : IsOpen D) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P D) {d : ℕ}
    (hd : ∀ w, {z ∈ D | P z = w}.encard ≤ d) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in D, pull P ρ z ^ 2 ≤ d * ∫⁻ z, ρ z ^ 2 := by
  classical
  have hV := isOpen_noncrit hD hP
  set V : Set ℂ := {z ∈ D | deriv P z ≠ 0} with hVd
  have hloc : ∀ x : V, ∃ N ∈ 𝓝 x, InjOn (fun y : V => P y) N := by
    rintro ⟨x, hx⟩
    have h1 := (hP.analyticAt (hD.mem_nhds hx.1)).hasStrictDerivAt.hasStrictFDerivAt_equiv hx.2
    refine ⟨Subtype.val ⁻¹' (h1.toOpenPartialHomeomorph P).source, ?_, ?_⟩
    · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds ((h1.toOpenPartialHomeomorph
        P).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source)
    · intro a ha b hb hab
      exact Subtype.ext ((h1.toOpenPartialHomeomorph P).injOn ha hb hab)
  have : PolishSpace V := hV.polishSpace
  obtain ⟨A', hA'm, hA'd, hA'u, hA'i⟩ := exists_pieces hloc
  let A : ℕ → Set ℂ := fun i => Subtype.val '' A' i
  have hAm : ∀ i, MeasurableSet (A i) := fun i => (MeasurableEmbedding.subtypeVal
      hV.measurableSet).measurableSet_image.2 (hA'm i)
  have hAV : ∀ i, A i ⊆ V := fun i => by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hAd : Pairwise (Disjoint on A) := fun i j hij => (disjoint_image_iff
      Subtype.val_injective).2 (hA'd hij)
  have hAu : V ⊆ ⋃ i, A i := fun z hz => by
    have : (⟨z, hz⟩ : V) ∈ ⋃ i, A' i := by rw [hA'u]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨i, ⟨_, hi, rfl⟩⟩
  have hPi : ∀ i, InjOn P (A i) := by
    rintro i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg _ (hA'i i ha hb hab)
  have hPm : ∀ i, MeasurableSet (P '' A i) := fun i => (hAm i).image_of_continuousOn_injOn
      (hP.continuousOn.mono fun z hz => (hAV i hz).1) (hPi i)
  have hint : ∀ i, ∫⁻ z in A i, pull P ρ z ^ 2 = ∫⁻ w, (P '' A i).indicator (fun w => ρ w ^ 2)
      w := fun i => by
    rw [lintegral_indicator (hPm i), lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hAm i)
      (fun z hz => ((hP.differentiableAt (hD.mem_nhds (hAV i
          hz).1)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) (hPi i)]
    refine lintegral_congr fun z => ?_
    rw [det_smulRight, ENNReal.ofReal_pow (norm_nonneg _), pull, mul_pow, mul_comm]
  -- the multiplicity
  have hmul : ∀ w, ∑' i, (P '' A i).indicator (fun w => ρ w ^ 2) w ≤ d * ρ w ^ 2 := fun w => by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have e1 : ∑ i ∈ Finset.range n, (P '' A i).indicator (fun w => ρ w ^ 2) w = ((Finset.range
        n).filter fun i => w ∈ P '' A i).card * ρ w ^ 2 := by
      simp only [indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    gcongr
    set s := (Finset.range n).filter fun i => w ∈ P '' A i with hs
    have h1 : ∀ i ∈ s, ∃ z ∈ A i, P z = w := fun i hi => (Finset.mem_filter.1 hi).2
    choose! z hz hzw using h1
    have h2 : InjOn z s := fun i hi j hj hij => by
      by_contra hne
      exact (disjoint_left.1 (hAd hne) (hz i hi)) (hij ▸ hz j hj)
    have h3 : ((s : Set ℕ).encard : ℕ∞) ≤ d := by
      rw [← h2.encard_image]
      refine (encard_le_encard ?_).trans (hd w)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨(hAV i (hz i hi)).1, hzw i hi⟩
    rw [encard_coe_eq_coe_finsetCard] at h3
    exact_mod_cast h3
  have hz : ∫⁻ z in D, pull P ρ z ^ 2 = ∫⁻ z in V, pull P ρ z ^ 2 := by
    rw [← lintegral_indicator hD.measurableSet, ← lintegral_indicator hV.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases h1 : z ∈ D
    · by_cases h2 : deriv P z = 0
      · rw [indicator_of_mem h1, indicator_of_notMem (show z ∉ V from fun h => h.2 h2)]; simp
          [pull, h2]
      · rw [indicator_of_mem h1, indicator_of_mem (show z ∈ V from ⟨h1, h2⟩)]
    · rw [indicator_of_notMem h1, indicator_of_notMem (show z ∉ V from fun h => h1 h.1)]
  calc _ = ∫⁻ z in V, pull P ρ z ^ 2 := hz
    _ ≤ ∫⁻ z in ⋃ i, A i, pull P ρ z ^ 2 := lintegral_mono_set hAu
    _ = ∑' i, ∫⁻ w, (P '' A i).indicator (fun w => ρ w ^ 2) w :=
        by rw [lintegral_iUnion hAm hAd]; exact tsum_congr hint
    _ = ∫⁻ w, ∑' i, (P '' A i).indicator (fun w => ρ w ^ 2) w := (lintegral_tsum fun i =>
        ((hρ.pow_const 2).indicator (hPm i)).aemeasurable).symm
    _ ≤ ∫⁻ w, d * ρ w ^ 2 := lintegral_mono hmul
    _ = _ := lintegral_const_mul _ (hρ.pow_const 2)

/-! ## 3. The laws -/

/-- **(W1)**, overflow. -/
theorem w1 {Γ Γ' : Set Cv} (h : ∀ c ∈ Γ, ∃ c' ∈ Γ', Part c' c) : pw Γ ≤ pw Γ' :=
  le_pw fun ρ hρ =>
    pw_le
      ⟨hρ.1, fun c hc => by
        obtain ⟨c', h1, h2⟩ := h c hc
        exact (hρ.2 c' h1).trans (h2.len_le ρ)⟩

lemma Part.refl (c : Cv) : Part c c := ⟨Subset.rfl, fun _ _ => rfl⟩

lemma pw_mono {Γ Γ' : Set Cv} (h : Γ ⊆ Γ') : pw Γ ≤ pw Γ' := w1 fun c hc => ⟨c, h hc, Part.refl c⟩

lemma pw_empty : pw ∅ = 0 :=
  le_antisymm
    ((pw_le (ρ := 0) ⟨measurable_const, fun c hc => absurd hc (notMem_empty c)⟩).trans
      (by simp))
    zero_le

/-- **(W2)**, countable subadditivity. -/
theorem w2 {ι : Type*} [Countable ι] (Γ : ι → Set Cv) : pw (⋃ i, Γ i) ≤ ∑' i, pw (Γ i) :=
  by
  by_cases hS : ∑' i, pw (Γ i) = ⊤
  · rw [hS]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hδs⟩ :=
    ENNReal.exists_pos_sum_of_countable (ε := ε) (by exact_mod_cast hε.ne') ι
  have h1 : ∀ i, ∃ ρ, Adm ρ (Γ i) ∧ ∫⁻ z, ρ z ^ 2 < pw (Γ i) + δ i := fun i =>
    by
    have : pw (Γ i) < pw (Γ i) + δ i :=
      ENNReal.lt_add_right (ne_top_of_tsum_ne_top hS i) (by exact_mod_cast (hδ i).ne')
    simpa only [pw, iInf_lt_iff, exists_prop] using this
  choose ρ hρ hρa using h1
  have e1 : ∀ y, ((∑' i, ρ i y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ∑' i, ρ i y ^ 2 := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h2 : Adm (fun z => (∑' i, ρ i z ^ 2) ^ (1 / 2 : ℝ)) (⋃ i, Γ i) :=
    by
    refine ⟨(Measurable.tsum fun i => (hρ i).1.pow_const 2).pow_const _, fun c hc => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    refine ((hρ i).2 c hi).trans (c.len_mono fun t _ => ?_)
    calc
      ρ i (c.γ t) = (ρ i (c.γ t) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr; exact le_tsum (f := fun i => ρ i (c.γ t) ^ 2) i
  refine (pw_le h2).trans ?_
  simp only [e1]
  rw [lintegral_tsum fun i => ((hρ i).1.pow_const 2).aemeasurable]
  calc
    _ ≤ ∑' i, (pw (Γ i) + δ i) := tsum_le_tsum fun i => (hρa i).le
    _ = _ := tsum_add
    _ ≤ _ := by gcongr

lemma pw_union_le (Γ Γ' : Set Cv) : pw (Γ ∪ Γ') ≤ pw Γ + pw Γ' := by
  rw [union_eq_iUnion]
  exact (w2 _).trans (by simp)

/--
**(W3)**: if each curve of `Γ` contains the image of a curve of `Γ'` under `P`, then `Γ` is not
wider than `Γ'`. No bound on the degree.
-/
theorem w3 {D : Set ℂ} {P : ℂ → ℂ} (hD : IsOpen D) (hP : DifferentiableOn ℂ P D)
    (hc : {z ∈ D | deriv P z = 0}.Countable) {Γ Γ' : Set Cv} (hΓ' : ∀ g ∈ Γ', In g D)
    (h : ∀ c ∈ Γ, ∃ g ∈ Γ', ∃ c', Img P g c' ∧ Part c' c) : pw Γ ≤ pw Γ' :=
  by
  refine le_pw fun σ hσ => ?_
  obtain ⟨ρ, h1, h2, h3⟩ := push_metric hD hP hD.measurableSet Subset.rfl hσ.1
  refine (pw_le ⟨h1, fun c hc' => ?_⟩).trans (h2.trans (setLIntegral_le_lintegral _ _))
  obtain ⟨g, hg, c', hi, hp⟩ := h c hc'
  exact (hσ.2 g hg).trans ((hi.le_len hD hP hc h3 (hΓ' g hg)).trans (hp.len_le ρ))

/--
**(W4)**: a family is at most `d` times as wide as its image under a map of degree at most `d`.
-/
theorem w4 {D : Set ℂ} {P : ℂ → ℂ} {d : ℕ} (hD : IsOpen D) (hP : DifferentiableOn ℂ P D)
    (hd : ∀ w, {z ∈ D | P z = w}.encard ≤ d) {Γ : Set Cv} (hΓ : ∀ g ∈ Γ, In g D) :
    pw Γ ≤ d * pw {c | ∃ g ∈ Γ, Img P g c} :=
  by
  rcases Nat.eq_zero_or_pos d with rfl | h0
  · have : Γ = ∅ :=
      eq_empty_of_forall_notMem fun g hg =>
        by
        have h1 := hΓ g hg ((g.a + g.b) / 2) ⟨by linarith [g.lt], by linarith [g.lt]⟩
        have h2 := hd (P (g.γ ((g.a + g.b) / 2)))
        rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h2
        exact
          (h2 ▸ notMem_empty _ :
              g.γ ((g.a + g.b) / 2) ∉ {z ∈ D | P z = P (g.γ ((g.a + g.b) / 2))})
            ⟨h1, rfl⟩
    rw [this, pw_empty]; exact zero_le
  rw [← ENNReal.div_le_iff' (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top d)]
  refine le_pw fun ρ hρ => ?_
  rw [ENNReal.div_le_iff' (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top d)]
  classical
    -- the metric that is pulled back, Borel
  have hPm : Measurable (D.piecewise P 0) :=
    hP.continuousOn.measurable_piecewise continuousOn_const hD.measurableSet
  have h1 :
    D.indicator (pull P ρ) =
      D.indicator fun z => ρ (D.piecewise P 0 z) * ENNReal.ofReal ‖deriv P z‖ :=
    by
    refine indicator_congr fun z hz => ?_
    rw [piecewise_eq_of_mem _ _ _ hz, pull]
  have h2 : Adm (D.indicator (pull P ρ)) Γ :=
    by
    refine ⟨?_, fun g hg => ?_⟩
    · rw [h1]
      exact
        ((hρ.1.comp hPm).mul (measurable_deriv P).norm.ennreal_ofReal).indicator
          hD.measurableSet
    · refine (hρ.2 _ ⟨g, hg, g.map_img hD hP (hΓ g hg)⟩).trans ?_
      rw [(g.map_img hD hP (hΓ g hg)).len_eq hD hP (hΓ g hg)]
      exact g.len_mono fun t ht => by rw [indicator_of_mem (hΓ g hg t ht)]
  refine (pw_le h2).trans (le_trans (le_of_eq ?_) (pull_area hD hP hd hρ.1))
  rw [← lintegral_indicator hD.measurableSet]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ D
  · simp [hz]
  · simp [hz]

/-- A family whose curves all have infinite length for one metric of finite area has width 0. -/
theorem pw_eq_zero {Γ : Set Cv} {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (hA : ∫⁻ z, ρ z ^ 2 ≠ ⊤)
    (h : ∀ c ∈ Γ, c.len ρ = ⊤) : pw Γ = 0 := by
  by_contra h0
  obtain ⟨n, hn, hnA⟩ := ENNReal.exists_nnreal_pos_mul_lt hA h0
  have hm : 0 < min n 1 := lt_min hn one_pos
  have h1 : Adm (fun z => (min n 1 : NNReal) * ρ z) Γ := ⟨hρ.const_mul _, fun c hc => by
    have : c.len (fun z => (min n 1 : NNReal) * ρ z) = (min n 1 : NNReal) * c.len ρ := by
      simp only [Cv.len, mul_assoc]
      exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
    rw [this, h c hc, ENNReal.mul_top (by exact_mod_cast hm.ne')]; exact le_top⟩
  refine absurd (pw_le h1) (not_le.2 (lt_of_le_of_lt ?_ hnA))
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (by simp)]
  gcongr
  have : (min n 1) ^ 2 ≤ n := by
    calc (min n 1) ^ 2 = min n 1 * min n 1 := sq _
      _ ≤ n * 1 := mul_le_mul' (min_le_left _ _) (min_le_right _ _)
      _ = n := mul_one n
  exact_mod_cast this

/-- So such curves can be left out. -/
theorem pw_le_of_finite {Γ Γ' : Set Cv} {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hA : ∫⁻ z, ρ z ^ 2 ≠ ⊤) (h : ∀ c ∈ Γ, c.len ρ ≠ ⊤ → c ∈ Γ') : pw Γ ≤ pw Γ' :=
  by
  have h1 : Γ ⊆ Γ' ∪ {c ∈ Γ | c.len ρ = ⊤} := fun c hc =>
    by
    by_cases h2 : c.len ρ = ⊤
    · exact .inr ⟨hc, h2⟩
    · exact .inl (h c hc h2)
  refine (pw_mono h1).trans ((pw_union_le _ _).trans ?_)
  rw [pw_eq_zero (Γ := {c ∈ Γ | c.len ρ = ⊤}) hρ hA fun c hc => hc.2, add_zero]

/-! ## 4. The leaves of a rectangle -/

/-- `c` is the leaf over `x` of the rectangle `q`. -/
def Leaf (q : ℂ → ℂ) (x : ℝ) (c : Cv) : Prop :=
  c.a = 0 ∧ c.b = 1 ∧ ∀ y ∈ Ioo (0 : ℝ) 1, c.γ y = q (x + y * I)

/-- The vertical line over `x`. -/
noncomputable def vline (x : ℝ) : Cv where
  a := 0
  b := 1
  γ y := x + y * I
  γ' _ := I
  X := ∅
  lt := one_pos
  cont := by fun_prop
  cnt := countable_empty
  der t _ := by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ)

lemma vline_in {W x : ℝ} (hx : x ∈ Ioo 0 W) : In (vline x) (Bx W) := fun _ hy => bx_pt hx hy

/-- **The leaves over any set `X` have width at least the (outer) measure of `X`.** -/
theorem leaf_lower {W : ℝ} {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Bx W)) (hi : InjOn q (Bx W))
    {X : Set ℝ} (hX : X ⊆ Ioo 0 W) : volume X ≤ pw {c | ∃ x ∈ X, Leaf q x c} := by
  classical
  refine le_pw fun ρ hρ => ?_
  have hB := isOpen_Bx W
  have hqm : Measurable ((Bx W).piecewise q 0) := hq.continuousOn.measurable_piecewise
      continuousOn_const hB.measurableSet
  set f : ℂ → ℝ≥0∞ := (Bx W).indicator fun z => ρ ((Bx W).piecewise q 0 z) * ENNReal.ofReal ‖deriv
      q z‖ with hf
  have hfm : Measurable f := ((hρ.1.comp hqm).mul (measurable_deriv
      q).norm.ennreal_ofReal).indicator hB.measurableSet
  have hfq : ∀ z ∈ Bx W, f z = pull q ρ z := fun z hz => by rw [hf, indicator_of_mem hz,
      piecewise_eq_of_mem _ _ _ hz, pull]
  let l : ℝ → ℝ≥0∞ := fun x => ∫⁻ y : ℝ, f (x + y * I)
  have hlm : Measurable l := (hfm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 + p.2 * I :
      ℂ))).lintegral_prod_right'
  set Y : Set ℝ := Ioo 0 W ∩ {x | 1 ≤ l x} with hY
  have hYm : MeasurableSet Y := measurableSet_Ioo.inter (measurableSet_le measurable_const hlm)
  have hXY : X ⊆ Y := fun x hx => by
    refine ⟨hX hx, ?_⟩
    have h1 := (vline x).map_img hB hq (vline_in (hX hx))
    have h2 := hρ.2 ((vline x).map hB hq (vline_in (hX hx))) ⟨x, hx, rfl, rfl, fun y _ => rfl⟩
    rw [h1.len_eq hB hq (vline_in (hX hx))] at h2
    refine h2.trans (le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Ioo 0 1) _))
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have : f (x + y * I) = _ := hfq _ (bx_pt (hX hx) hy)
    simp [this, vline]
  have hYW : volume Y ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono (μ := volume)
      (inter_subset_left : Y ⊆ Ioo 0 W))
  set E : Set ℂ := Y ×ℂ Ioo 0 1 with hE
  have hEB : E ⊆ Bx W := fun z hz => ⟨hz.1.1, hz.2⟩
  have hEm : MeasurableSet E := (hYm.preimage measurable_re).inter (measurableSet_Ioo.preimage
      measurable_im)
  have hEv : volume E = volume Y := by
    have h1 : E = Complex.measurableEquivRealProd ⁻¹' (Y ×ˢ Ioo 0 1) := by ext z; rfl
    rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage (hYm.prod
        measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioo]
    simp
  have h1 : volume Y ≤ ∫⁻ z in E, f z := by
    rw [← lintegral_indicator hEm, lint_prod (hfm.indicator hEm)]
    calc volume Y = ∫⁻ x in Y, 1 := by simp
      _ ≤ ∫⁻ x in Y, ∫⁻ y : ℝ, E.indicator f (x + y * I) := setLIntegral_mono' hYm fun x hx =>
          hx.2.trans (lintegral_mono fun y => by
          by_cases hy : y ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem (show (x + y * I : ℂ) ∈ E from ⟨by simpa using hx,
              by simpa using hy⟩)]
          · have : (x + y * I : ℂ) ∉ Bx W := fun h => hy (by simpa using h.2)
            rw [hf, indicator_of_notMem this]; exact zero_le)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h2 : ∫⁻ z in E, f z ^ 2 ≤ ∫⁻ z, ρ z ^ 2 := by
    calc ∫⁻ z in E, f z ^ 2 = ∫⁻ z in E, pull q ρ z ^ 2 := setLIntegral_congr_fun hEm fun z hz =>
        by simp only [hfq z (hEB hz)]
      _ ≤ ∫⁻ z in Bx W, pull q ρ z ^ 2 := lintegral_mono_set hEB
      _ ≤ (1 : ℕ) * ∫⁻ z, ρ z ^ 2 := pull_area hB hq (fun w => by
          rw [Nat.cast_one, encard_le_one_iff]
          exact fun a b ha hb => hi ha.1 hb.1 (ha.2.trans hb.2.symm)) hρ.1
      _ = _ := by simp
  have h3 := Walks.sq_lintegral_mul_le (volume.restrict E) (measurable_const (a := (1 : ℝ≥0∞))) hfm
  simp only [one_mul, one_pow, lintegral_one, Measure.restrict_apply_univ, hEv] at h3
  refine (measure_mono hXY).trans ?_
  by_cases h0 : volume Y = 0
  · rw [h0]; exact zero_le
  have h4 : volume Y * volume Y ≤ volume Y * ∫⁻ z, ρ z ^ 2 := by
    rw [← sq]; exact (pow_le_pow_left h1 2).trans (h3.trans (mul_le_mul' le_rfl h2))
  exact (ENNReal.mul_le_mul_iff_right h0 hYW).1 h4

end MLC.Pw
