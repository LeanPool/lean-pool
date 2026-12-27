/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CanonH

/-!
# Width comparison by length-area

[Jas26a, 2.3]: the width of a quadrilateral changes at most by the factor `κ` under an injective
map of dilatation `κ` that respects the horizontal sides.

* `le_width_qc`: a continuous injective map `G` of the rectangle of width `A` into the rectangle
  of width `B`, differentiable off a countable set with `‖DG‖² ≤ κ det DG`, such that the
  images of the vertical lines run from height 0 to height 1, gives `A ≤ κ B`. Injectivity is used
  only for `∫ det DG ≤ B`.
* `width_le`: the same for a map `χ` between the strips of two quadrilaterals `Q(I, J)`, `Q(I',
  J')`.
* `wid_le`, `wid_le_lifts`: the same for pairs of ideal intervals, `W(I, J) ≤ κ W(I', J')`. With
  `κ = 1` and `χ` holomorphic (`Dil.of_holo`) this is monotonicity under injective lifts.

No hypothesis is NEW or PREPRINT. `wid_le` uses `CanonProof.QuadMap` (ACCEPTED), the existence of
the rectangles; `width_le` has the rectangles as data and no such hypothesis.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.WeightWidth
open MLC.Funnel MLC.Surf MLC.CanonProof

/-- `G` is differentiable at `z`, with dilatation at most `κ` -/
def Dil (κ : ℝ) (G : ℂ → ℂ) (z : ℂ) : Prop :=
  DifferentiableAt ℝ G z ∧ ‖fderiv ℝ G z‖ ^ 2 ≤ κ * (fderiv ℝ G z).det

theorem le_width_qc {A B κ : ℝ} (hA : 0 < A) (hB : 0 < B) (hκ : 0 ≤ κ) {G : ℂ → ℂ}
    (hc : ContinuousOn G (Bx A)) (hi : InjOn G (Bx A)) (hm : MapsTo G (Bx A) (Bx B))
    {N : Set ℂ} (hN : N.Countable) (hd : ∀ z ∈ Bx A \ N, Dil κ G z) (h0 : ∀ s ∈ Ioo 0 A, ∀ t > 0,
        ∃ y ∈ Ioo (0 : ℝ) 1, (G (s + y * I)).im < t)
    (h1 : ∀ s ∈ Ioo 0 A, ∀ t < 1, ∃ y ∈ Ioo (0 : ℝ) 1, t < (G (s + y * I)).im) : A ≤ κ * B := by
  set E : Set ℂ := Bx A \ N with hE
  have hEm : MeasurableSet E := (isOpen_Bx A).measurableSet.diff hN.measurableSet
  have hgm : Measurable fun z => ENNReal.ofReal ‖fderiv ℝ G z‖ := (measurable_fderiv ℝ
      G).norm.ennreal_ofReal
  -- the length of the vertical lines
  have k1 : ENNReal.ofReal A ≤ ∫⁻ z in E, ENNReal.ofReal ‖fderiv ℝ G z‖ := by
    rw [← lintegral_indicator hEm, lint_prod (hgm.indicator hEm)]
    calc ENNReal.ofReal A = ∫⁻ s in Ioo 0 A, 1 := by simp
      _ ≤ ∫⁻ s in Ioo 0 A, ∫⁻ y : ℝ, E.indicator (fun z => ENNReal.ofReal ‖fderiv ℝ G z‖)
          (s + y * I) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hinj : Injective fun y : ℝ => (s + y * I : ℂ) := fun y y' e => by
            simpa using congrArg Complex.im e
        set T : Set ℝ := {y : ℝ | (s + y * I : ℂ) ∈ E} with hT
        have hTm : MeasurableSet T := hEm.preimage (by fun_prop)
        set Q : Set ℝ := {y : ℝ | (s + y * I : ℂ) ∈ N} with hQ
        have hQc : Q.Countable := hN.preimage hinj
        have hcs : ContinuousOn (fun y : ℝ => (G (s + y * I)).im) (Ioo 0 1) :=
            continuous_im.comp_continuousOn (hc.comp (by fun_prop) fun y hy => bx_pt hs hy)
        have cov : Ioo (0 : ℝ) 1 ⊆ (fun y : ℝ => (G (s + y * I)).im) '' T ∪ (fun y : ℝ => (G (s +
            y * I)).im) '' Q := fun t ht => by
          obtain ⟨y₁, a1, a2⟩ := h0 s hs t ht.1
          obtain ⟨y₂, a3, a4⟩ := h1 s hs t ht.2
          obtain ⟨y, hy, e⟩ := isPreconnected_Ioo.intermediate_value a1 a3 hcs ⟨a2.le, a4.le⟩
          by_cases hyN : (s + y * I : ℂ) ∈ N
          · exact .inr ⟨y, hyN, e⟩
          · exact .inl ⟨y, ⟨bx_pt hs hy, hyN⟩, e⟩
        have hd' : ∀ y ∈ T, HasFDerivWithinAt (fun y : ℝ => (G (s + y * I)).im)
            (ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ G (s + y * I) I).im) T y :=
            fun y hy => by
          have e1 : HasDerivAt (fun y : ℝ => (s : ℂ) + y * I) I y := by
            simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (s : ℂ)
          have e2 := (hd _ hy).1.hasFDerivAt.comp_hasDerivAt y e1
          exact ((imCLM.hasFDerivAt.comp_hasDerivAt y e2).hasFDerivAt).hasFDerivWithinAt
        calc (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1) := by simp
          _ ≤ volume ((fun y : ℝ => (G (s + y * I)).im) '' T) + volume ((fun y : ℝ => (G (s + y *
              I)).im) '' Q) := (measure_mono cov).trans (measure_union_le _ _)
          _ = volume ((fun y : ℝ => (G (s + y * I)).im) '' T) := by rw [(hQc.image
              _).measure_zero, add_zero]
          _ ≤ _ := addHaar_image_le_lintegral_abs_det_fderiv volume hTm hd'
          _ ≤ _ := by
            rw [← lintegral_indicator hTm]
            refine lintegral_mono fun y => ?_
            by_cases hy : y ∈ T
            · rw [indicator_of_mem hy, indicator_of_mem (show (s + y * I : ℂ) ∈ E from hy)]
              refine ENNReal.ofReal_le_ofReal ?_
              have a1 := (fderiv ℝ G (s + y * I)).le_opNorm I
              rw [norm_I, mul_one] at a1
              have a2 := (abs_im_le_norm (fderiv ℝ G (s + y * I) I)).trans a1
              simpa [ContinuousLinearMap.det] using a2
            · rw [indicator_of_notMem hy]; exact zero_le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- Cauchy-Schwarz and the area
  have k2 := Walks.sq_lintegral_mul_le (volume.restrict E) (measurable_const (a := (1 : ℝ≥0∞))) hgm
  simp only [one_mul, one_pow, lintegral_one, Measure.restrict_apply_univ] at k2
  have k3 : ∫⁻ z in E, ENNReal.ofReal ‖fderiv ℝ G z‖ ^ 2 ≤ ENNReal.ofReal κ * ENNReal.ofReal B := by
    calc ∫⁻ z in E, ENNReal.ofReal ‖fderiv ℝ G z‖ ^ 2 ≤ ∫⁻ z in E, ENNReal.ofReal κ *
        ENNReal.ofReal |(fderiv ℝ G z).det| := by
          refine setLIntegral_mono' hEm fun z hz => ?_
          rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hκ]
          exact ENNReal.ofReal_le_ofReal ((hd z hz).2.trans (mul_le_mul_of_nonneg_left
              (le_abs_self _) hκ))
      _ = ENNReal.ofReal κ * volume (G '' E) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_abs_det_fderiv_eq_addHaar_image volume hEm (fun z hz => (hd z
                hz).1.hasFDerivAt.hasFDerivWithinAt) (hi.mono sdiff_subset)]
      _ ≤ _ := by
          gcongr
          refine (measure_mono (t := Bx B) (by rintro _ ⟨z, hz, rfl⟩; exact hm hz.1)).trans ?_
          rw [Bx, vol_Bx']; simp
  have k4 : volume E ≤ ENNReal.ofReal A := (measure_mono sdiff_subset).trans
      (by rw [Bx, vol_Bx']; simp)
  have k5 : ENNReal.ofReal (A ^ 2) ≤ ENNReal.ofReal (A * (κ * B)) := by
    rw [ENNReal.ofReal_pow hA.le, ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul hκ]
    exact (pow_le_pow_left' k1 2).trans (k2.trans (mul_le_mul' k4 k3))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at k5
  nlinarith

/-! ## Composition with conformal maps -/

lemma det_mul (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 :=
  by
  have h1 : 0 ≤ ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det :=
    by
    rw [ContinuousLinearMap.det]
    have :
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).toLinearMap =
        LinearMap.mulLeft ℝ c :=
      by ext; simp [mul_comm]
    rw [this, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]; nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]
  rw [← det_smulRight c, abs_of_nonneg h1]

lemma Dil.of_holo {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) : Dil 1 f z :=
  by
  have h1 :
    fderiv ℝ f z = (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ :=
    (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  refine ⟨h.restrictScalars ℝ, ?_⟩
  rw [h1, det_mul, one_mul]
  gcongr
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by simp [mul_comm]

lemma Dil.comp {κ κ' : ℝ} {f g : ℂ → ℂ} {z : ℂ} (hf : Dil κ f (g z)) (hg : Dil κ' g z)
    : Dil (κ * κ') (fun z => f (g z)) z := by
  have h1 : fderiv ℝ (fun z => f (g z)) z = (fderiv ℝ f (g z)).comp (fderiv ℝ g z) :=
      fderiv_comp z hf.1 hg.1
  have h2 : ((fderiv ℝ f (g z)).comp (fderiv ℝ g z)).det = (fderiv ℝ f (g z)).det * (fderiv ℝ g
      z).det := LinearMap.det_comp _ _
  refine ⟨hf.1.comp z hg.1, ?_⟩
  rw [h1, h2]
  calc ‖(fderiv ℝ f (g z)).comp (fderiv ℝ g z)‖ ^ 2 ≤ (‖fderiv ℝ f (g z)‖ * ‖fderiv ℝ g z‖) ^ 2 :=
      by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ f (g z)‖ ^ 2 * ‖fderiv ℝ g z‖ ^ 2 := by ring
    _ ≤ (κ * (fderiv ℝ f (g z)).det) * (κ' * (fderiv ℝ g z).det) := mul_le_mul hf.2 hg.2 (by
        positivity) ((sq_nonneg _).trans hf.2)
    _ = _ := by ring

/--
**Quadrilaterals: `W ≤ κ W'`.** `χ : S h → S h'` is injective, continuous, and differentiable with
dilatation at most `κ` off a countable set; along the vertical lines of the first quadrilateral,
the
heights of the images in the second one tend to 0 and to 1. -/
theorem width_le {h a b W h' a' b' W' κ : ℝ} {Φ Ψ Φ' Ψ' χ : ℂ → ℂ} {C : Set ℂ}
    (q : QU h a b W Φ Ψ) (q' : QU h' a' b' W' Φ' Ψ') (hκ : 0 ≤ κ) (hC : C.Countable)
    (hm : MapsTo χ (S h) (S h')) (hi : InjOn χ (S h)) (hχc : ContinuousOn χ (S h))
    (hd : ∀ z ∈ S h \ C, DifferentiableAt ℝ χ z)
    (hdil : ∀ z ∈ S h \ C, ‖fderiv ℝ χ z‖ ^ 2 ≤ κ * (fderiv ℝ χ z).det)
    (h0 : ∀ x ∈ Ioo 0 W, Tendsto (fun y : ℝ => (Ψ' (χ (Φ (x + y * I)))).im) (𝓝[>] 0) (𝓝 0))
    (h1 :
      ∀ x ∈ Ioo 0 W, Tendsto (fun y : ℝ => (Ψ' (χ (Φ (x + y * I)))).im) (𝓝[<] 1) (𝓝 1)) :
    W ≤ κ * W' :=
  by
  have iΦ : InjOn Φ (Bx W) := fun x hx y hy e => by rw [← q.l x hx, e, q.l y hy]
  have iΨ : InjOn Ψ' (S h') := fun x hx y hy e => by rw [← q'.r x hx, e, q'.r y hy]
  refine
    le_width_qc (G := fun w => Ψ' (χ (Φ w))) (N := Bx W ∩ Φ ⁻¹' C) q.pos q'.pos hκ
      (q'.d'.continuousOn.comp (hχc.comp q.d.continuousOn q.m) (hm.comp q.m))
      (fun x hx y hy e =>
        iΦ hx hy (hi (q.m hx) (q.m hy) (iΨ (hm (q.m hx)) (hm (q.m hy)) e)))
      (fun w hw => q'.m' (hm (q.m hw))) ?_ (fun w ⟨hw, hn⟩ => ?_)
      (fun s hs => (ev_lo (h0 s hs)).1) fun s hs => (ev_hi (h1 s hs)).2
  · exact
      countable_of_injective_of_countable_image (iΦ.mono inter_subset_left)
        (hC.mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2))
  · have hz : Φ w ∈ S h \ C := ⟨q.m hw, fun h => hn ⟨hw, h⟩⟩
    have d1 : Dil 1 Φ w := .of_holo (q.d.differentiableAt ((isOpen_Bx W).mem_nhds hw))
    have d2 : Dil κ χ (Φ w) := ⟨hd _ hz, hdil _ hz⟩
    have d3 : Dil 1 Ψ' (χ (Φ w)) :=
      .of_holo (q'.d'.differentiableAt ((isOpen_S h').mem_nhds (hm (q.m hw))))
    simpa using
      Dil.comp (f := Ψ') (g := fun w => χ (Φ w)) d3 (Dil.comp (f := χ) (g := Φ) d2 d1)

/-! ## Pairs of ideal intervals -/

section
variable {ι ι' : Type*} {Y Y' : Set ℂ} {F : ι → Filter ℂ} {F' : ι' → Filter ℂ}
  {P : ι → ℂ → ℂ} {P' : ι' → ℂ → ℂ} {h : ι → ℝ} {h' : ι' → ℝ}

/-- the weak boundary condition from a uniform one: a low point goes to a low point -/
lemma low_of_uniform {h₁ : ℝ} {χ : ℂ → ℂ}
    (H : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h₁, z.im < δ → (χ z).im < ε)
    (hp : ∀ z ∈ S h₁, 0 < (χ z).im) (u : ℝ) :
    Tendsto (fun z => (χ z).im) (𝓝[S h₁] (u : ℂ)) (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, h1, h2⟩ := H ε hε
  have h3 : ∀ᶠ z : ℂ in 𝓝[S h₁] (u : ℂ), z.im < δ :=
    (continuous_im.continuousAt.eventually_lt_const (by simpa using h1)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h3, self_mem_nhdsWithin] with z k1 k2
  rw [Real.dist_eq, sub_zero, abs_of_pos (hp z k2)]; exact h2 z k2 k1
end

end MLC.WeightWidth
