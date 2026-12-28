/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Surface

/-!
# Canonical weighted arc diagrams, part C: length-area and crossing

Lemma 1 of `notes-canonical-diagram.md` and the length-area inequality behind Lemma 2, (4.1) and
`inc`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.CanonProof
open MLC.Funnel MLC.Surf

lemma det_smulRight (c : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| = ‖c‖ ^ 2 :=
  by
  have h1 :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c :=
    by
    rw [ContinuousLinearMap.det]
    have :
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).toLinearMap =
        LinearMap.mulLeft ℝ c :=
      by ext; simp [mul_comm]
    rw [this, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
  rw [h1, abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]

/-- area of a conformal image -/
lemma area_image {D E : Set ℂ} (hD : IsOpen D) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G D)
    (hi : InjOn G D) (hE : MeasurableSet E) (hED : E ⊆ D) :
    ∫⁻ z in E, ENNReal.ofReal ‖deriv G z‖ ^ 2 = volume (G '' E) :=
  by
  have hd :
    ∀ z ∈ E,
      HasFDerivWithinAt G
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G z)).restrictScalars ℝ) E z :=
    fun z hz =>
    ((hG.differentiableAt (hD.mem_nhds (hED hz))).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hE hd (hi.mono hED)]
  refine lintegral_congr fun z => ?_
  rw [det_smulRight, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **length-area** -/
lemma LA {D E : Set ℂ} (hD : IsOpen D) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G D)
    (hi : InjOn G D) (hE : MeasurableSet E) (hED : E ⊆ D) :
    (∫⁻ z in E, ENNReal.ofReal ‖deriv G z‖) ^ 2 ≤ volume E * volume (G '' E) :=
  by
  have h1 : Measurable fun z => ENNReal.ofReal ‖deriv G z‖ :=
    (measurable_deriv G).norm.ennreal_ofReal
  have h2 :=
    Walks.sq_lintegral_mul_le (volume.restrict E) (measurable_const (a := (1 : ℝ≥0∞))) h1
  simp only [one_mul, one_pow, lintegral_one, Measure.restrict_apply_univ] at h2
  rwa [area_image hD hG hi hE hED] at h2

lemma lint_prod {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f (x + y * I) :=
  by
  have e : Measurable fun z : ℝ × ℝ => f (z.1 + z.2 * I) := hf.comp (by fun_prop)
  have h2 := Complex.volume_preserving_equiv_real_prod.lintegral_comp e
  have h3 :
    ∀ z : ℂ,
      f
          ((Complex.measurableEquivRealProd z).1 +
            (Complex.measurableEquivRealProd z).2 * I) =
        f z :=
    fun z => congrArg f (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2, Measure.volume_eq_prod, lintegral_prod _ e.aemeasurable]

/-- the lengths of the vertical lines are bounded below by the measure of their projections
-/
lemma vert_len {D E : Set ℂ} (hD : IsOpen D) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G D)
    (hE : MeasurableSet E) (hED : E ⊆ D) (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) {A : Set ℝ}
    (hA : MeasurableSet A) {ℓ : ℝ≥0∞}
    (hl :
      ∀ s ∈ A,
        ℓ ≤ volume ((fun y : ℝ => φ (G (s + y * I))) '' {y : ℝ | (s + y * I : ℂ) ∈ E})) :
    ℓ * volume A ≤ ∫⁻ z in E, ENNReal.ofReal ‖deriv G z‖ :=
  by
  have h1 : Measurable fun z => ENNReal.ofReal ‖deriv G z‖ :=
    (measurable_deriv G).norm.ennreal_ofReal
  rw [← lintegral_indicator hE, lint_prod (h1.indicator hE)]
  calc
    ℓ * volume A = ∫⁻ s in A, ℓ := by simp
    _ ≤
        ∫⁻ s in A,
          ∫⁻ y : ℝ, E.indicator (fun z => ENNReal.ofReal ‖deriv G z‖) (s + y * I) :=
      by
      refine setLIntegral_mono' hA fun s hs => (hl s hs).trans ?_
      have hm : MeasurableSet {y : ℝ | (s + y * I : ℂ) ∈ E} := hE.preimage (by fun_prop)
      have hd :
        ∀ y ∈ {y : ℝ | (s + y * I : ℂ) ∈ E},
          HasFDerivWithinAt (fun y : ℝ => φ (G (s + y * I)))
            (ContinuousLinearMap.toSpanSingleton ℝ (φ (deriv G (s + y * I) * I)))
            {y : ℝ | (s + y * I : ℂ) ∈ E} y :=
        fun y hy =>
        ((φ.hasFDerivAt.comp_hasDerivAt y
              (leaf_deriv
                (hG.differentiableAt
                  (hD.mem_nhds (hED hy))))).hasFDerivAt).hasFDerivWithinAt
      refine (addHaar_image_le_lintegral_abs_det_fderiv volume hm hd).trans ?_
      rw [← lintegral_indicator hm]
      refine lintegral_mono fun y => ?_
      by_cases hy : (s + y * I : ℂ) ∈ E
      · rw [indicator_of_mem (show y ∈ {y : ℝ | (s + y * I : ℂ) ∈ E} from hy),
          indicator_of_mem hy]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hφ (deriv G (s + y * I) * I)
        rw [norm_mul, norm_I, mul_one] at this
        simpa [ContinuousLinearMap.det] using this
      · rw [indicator_of_notMem (show y ∉ {y : ℝ | (s + y * I : ℂ) ∈ E} from hy)];
        exact zero_le
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma vol_Bx' {a b c d : ℝ} :
    volume (Ioo a b ×ℂ Ioo c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) :=
  by
  have h1 : Ioo a b ×ℂ Ioo c d = Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) :=
    by ext z; rfl
  rw [h1,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

/-- `G` is a conformal isomorphism of the rectangles of widths `A` and `B` -/
structure BI (A B : ℝ) (G G' : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ G (Bx A)
  m : MapsTo G (Bx A) (Bx B)
  d' : DifferentiableOn ℂ G' (Bx B)
  m' : MapsTo G' (Bx B) (Bx A)
  l : ∀ z ∈ Bx A, G' (G z) = z
  r : ∀ w ∈ Bx B, G (G' w) = w

lemma BI.symm {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') : BI B A G' G :=
  ⟨H.d', H.m', H.d, H.m, H.r, H.l⟩

lemma bx_pt {A s y : ℝ} (hs : s ∈ Ioo 0 A) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (s + y * I : ℂ) ∈ Bx A :=
  ⟨by simpa using hs, by simpa using hy⟩

/--
**Lemma 1.** If the vertical lines of `(0, b)` cross all vertical lines of `(0, a)`, then `ab ≤ 1`.
-/
lemma BI.ab {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbA : b ≤ A)
    (hc : ∀ s ∈ Ioo 0 b, ∀ t ∈ Ioo 0 a, ∃ y ∈ Ioo (0 : ℝ) 1, (G (s + y * I)).re = t) :
    a * b ≤ 1 := by
  set E : Set ℂ := Bx b ∩ {z | (G z).re < a} with hE
  have hsub : Bx b ⊆ Bx A := fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_le hbA⟩, hz.2⟩
  have hEo : IsOpen E :=
    by
    have : ContinuousOn (fun z => (G z).re) (Bx b) :=
      continuous_re.comp_continuousOn (H.d.continuousOn.mono hsub)
    exact this.isOpen_inter_preimage (isOpen_Bx b) isOpen_Iio
  have hED : E ⊆ Bx A := inter_subset_left.trans hsub
  have hi : InjOn G (Bx A) := fun x hx y hy h => by rw [← H.l x hx, h, H.l y hy]
  have h1 :=
    vert_len (isOpen_Bx A) H.d hEo.measurableSet hED reCLM
      (fun z => by simpa using abs_re_le_norm z) (A := Ioo 0 b) measurableSet_Ioo (ℓ :=
      ENNReal.ofReal a) fun s hs =>
      by
      have :
        Ioo 0 a ⊆ (fun y : ℝ => reCLM (G (s + y * I))) '' {y : ℝ | (s + y * I : ℂ) ∈ E} :=
        fun t ht => by
        obtain ⟨y, hy, h⟩ := hc s hs t ht
        exact ⟨y, ⟨bx_pt hs hy, by rw [mem_ofPred_eq, h]; exact ht.2⟩, h⟩
      simpa using measure_mono (μ := volume) this
  have h2 := LA (isOpen_Bx A) H.d hi hEo.measurableSet hED
  have h3 : volume E ≤ ENNReal.ofReal b :=
    (measure_mono inter_subset_left).trans (by rw [Bx, vol_Bx']; simp)
  have h4 : volume (G '' E) ≤ ENNReal.ofReal a :=
    by
    have : G '' E ⊆ Ioo 0 a ×ℂ Ioo 0 1 :=
      by
      rintro _ ⟨z, hz, rfl⟩
      have := H.m (hED hz)
      exact ⟨⟨this.1.1, hz.2⟩, this.2⟩
    exact (measure_mono this).trans (by rw [vol_Bx']; simp)
  rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul ha.le] at h1
  have h5 : ENNReal.ofReal ((a * b) ^ 2) ≤ ENNReal.ofReal (b * a) :=
    by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hb.le]
    exact (pow_le_pow_left' h1 2).trans (h2.trans (mul_le_mul' h3 h4))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have : 0 < a * b := by positivity
  nlinarith

/-- **Lemma 2 for rectangles.** If all vertical lines on either side come close to the left side
of the other rectangle, then no point has both abscissas `> 1`. -/
lemma BI.cross {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') (h1 : ∀ s ∈ Ioo 0 A, ∀ t > 0,
    ∃ y ∈ Ioo (0 : ℝ) 1, (G (s + y * I)).re < t)
    (h2 : ∀ s ∈ Ioo 0 B, ∀ t > 0, ∃ y ∈ Ioo (0 : ℝ) 1, (G' (s + y * I)).re < t) {w : ℂ}
        (hw : w ∈ Bx A) (k1 : 1 < w.re) (k2 : 1 < (G w).re) : False := by
  have hGw := H.m hw
  have := H.ab (a := (G w).re) (b := w.re) (by linarith) (by linarith) hw.1.2.le fun s hs t ht => ?_
  · nlinarith
  have hsA : s ∈ Ioo 0 A := ⟨hs.1, hs.2.trans hw.1.2⟩
  have htB : t ∈ Ioo 0 B := ⟨ht.1, ht.2.trans hGw.1.2⟩
  by_contra! hno
  -- the line `s` stays to the left of `t`
  have hl : ∀ y ∈ Ioo (0 : ℝ) 1, (G (s + y * I)).re < t := by
    obtain ⟨y₀, hy₀, h3⟩ := h1 s hsA t ht.1
    have hc : ContinuousOn (fun y : ℝ => (G (s + y * I)).re) (Ioo 0 1) :=
        continuous_re.comp_continuousOn (H.d.continuousOn.comp (by fun_prop) fun y hy => bx_pt hsA
        hy)
    intro y hy
    by_contra! h4
    obtain ⟨y', h5, h6⟩ := isPreconnected_Ioo.intermediate_value hy₀ hy hc ⟨h3.le, h4⟩
    exact hno y' h5 h6
  -- so the right part of the other rectangle is on one side of the line `s`
  set R : Set ℂ := Ico t B ×ℂ Ioo 0 1 with hR
  have hRB : R ⊆ Bx B := fun z hz => ⟨⟨ht.1.trans_le hz.1.1, hz.1.2⟩, hz.2⟩
  have hRc : IsPreconnected R := (((convex_Ico _ _).linear_preimage reLm).inter ((convex_Ioo _
      _).linear_preimage imLm)).isPreconnected
  have hc : ContinuousOn (fun z => (G' z).re) R := continuous_re.comp_continuousOn
      (H.d'.continuousOn.mono hRB)
  obtain ⟨y₁, hy₁, h3⟩ := h2 t htB s hs.1
  have m1 : (t + y₁ * I : ℂ) ∈ R := ⟨by simpa using htB.2, by simpa using hy₁⟩
  have m2 : G w ∈ R := ⟨⟨ht.2.le, hGw.1.2⟩, hGw.2⟩
  obtain ⟨z, hz, h4⟩ := hRc.intermediate_value m1 m2 hc ⟨h3.le, by rw [H.l w hw]; exact hs.2.le⟩
  have h5 := H.m' (hRB hz)
  have h6 := hl (G' z).im h5.2
  have h7 : (s + (G' z).im * I : ℂ) = G' z := by rw [← h4]; exact re_add_im _
  rw [h7, H.r z (hRB hz)] at h6
  exact absurd h6 (not_lt.2 hz.1.1)

/-- the half turn of the rectangle -/
noncomputable def rt (x : ℝ) (w : ℂ) : ℂ := x + I - w

lemma rt_rt (x : ℝ) (w : ℂ) : rt x (rt x w) = w := by simp [rt]

lemma rt_bx {A : ℝ} {z : ℂ} (hz : z ∈ Bx A) : rt A z ∈ Bx A := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [rt] <;> linarith

lemma rt_diff (A : ℝ) : Differentiable ℂ (rt A) := by unfold rt; fun_prop

lemma BI.rotR {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') :
    BI A B (fun z => rt B (G z)) (fun w => G' (rt B w)) :=
  ⟨(rt_diff B).comp_differentiableOn H.d, fun _ hz => rt_bx (H.m hz),
    H.d'.comp (rt_diff B).differentiableOn fun _ hz => rt_bx hz, fun _ hz =>
    H.m' (rt_bx hz), fun z hz => by rw [rt_rt, H.l z hz], fun w hw => by
    rw [H.r _ (rt_bx hw), rt_rt]⟩

/-- the line `s` comes close to the left or to the right side -/
def Near (A B : ℝ) (G : ℂ → ℂ) (σ : Bool) : Prop :=
  ∀ s ∈ Ioo 0 A,
    ∀ t > 0,
      ∃ y ∈ Ioo (0 : ℝ) 1, (if σ then (G (s + y * I)).re else B - (G (s + y * I)).re) < t

lemma BI.cross' {A B : ℝ} {G G' : ℂ → ℂ} (H : BI A B G G') {σ τ : Bool} (h1 : Near A B G σ)
    (h2 : Near B A G' τ) {w : ℂ} (hw : w ∈ Bx A) (k1 : w.re ∈ Ioo 1 (A - 1))
    (k2 : (G w).re ∈ Ioo 1 (B - 1)) : False := by
  -- turning the target changes `σ`, turning the source changes `τ`
  have flip :
    ∀ {A B : ℝ} {G G' : ℂ → ℂ} {τ : Bool},
      BI A B G G' → Near B A G' τ → Near B A (fun w => G' (rt B w)) τ :=
    fun {A B G G' τ} H h s hs t ht =>
    by
    obtain ⟨y, hy, h3⟩ := h (B - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht
    refine ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    have : rt B (s + ((1 - y : ℝ) : ℂ) * I) = ((B - s : ℝ) : ℂ) + y * I := by
      simp only [rt]
      push_cast
      ring
    simp only [this]; exact h3
  have flip' :
    ∀ {A B : ℝ} {G : ℂ → ℂ}, Near A B G false → Near A B (fun z => rt B (G z)) true :=
    fun {A B G} h s hs t ht =>
    by
    obtain ⟨y, hy, h3⟩ := h s hs t ht
    exact ⟨y, hy, by simpa [rt] using h3⟩
  have main :
    ∀ {G G' : ℂ → ℂ},
      BI A B G G' → Near A B G true → Near B A G' τ → (G w).re ∈ Ioo 1 (B - 1) → False :=
    fun {G G'} H h1 h2 k2 => by
    cases τ
    · have H' := H.symm.rotR.symm
      have h3 := flip' h2
      have h4 := flip H.symm h1
      refine
        H'.cross (w := rt A w) (fun s hs t ht => by simpa using h4 s hs t ht)
          (fun s hs t ht => by simpa using h3 s hs t ht) (rt_bx hw) ?_ ?_
      · simp [rt]; linarith [k1.2]
      · simp only [rt_rt]; exact k2.1
    · exact
        H.cross (fun s hs t ht => by simpa using h1 s hs t ht)
          (fun s hs t ht => by simpa using h2 s hs t ht) hw k1.1 k2.1
  cases σ
  · refine main H.rotR (flip' h1) (flip H h2) ?_
    simp [rt]; constructor <;> linarith [k2.1, k2.2]
  · exact main H h1 h2 k2

end MLC.CanonProof
