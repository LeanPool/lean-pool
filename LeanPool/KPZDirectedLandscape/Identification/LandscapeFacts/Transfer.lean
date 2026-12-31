/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

/-! # Transport of the directed-landscape clauses along a field map

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.2: "All of these statements can be checked
by straightforward computation. The only tools needed are symmetries and rescaling properties of
the Airy sheet, along with the definition of the directed landscape."

This file is that computation in general form. A measurable map `T` of continuous fields on
`DirectedLandscapeDomain` that reads each slab of `T g` from a slab of `g` through a sheet map,
preserves the slab marginals and the separation of time intervals, and preserves the metric
composition clause, carries `IsContinuumLandscapeLaw σ P` to `IsContinuumLandscapeLaw σ (P.map T)`.
By `continuumLandscapeLawInterface_unique` the law is then invariant. -/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The metric composition clause (clause 3 of `IsContinuumLandscapeLaw`) for one field. -/
@[expose] def LandscapeMetricClause (g : C(DirectedLandscapeDomain, ℝ)) : Prop :=
  ∀ (x y t r s : ℝ) (htr : t < r) (hrs : r < s),
    (∀ z : ℝ, g (continuumMetricPoint x z t r htr) +
      g (continuumMetricPoint z y r s hrs) ≤
      g (continuumMetricPoint x y t s (htr.trans hrs))) ∧
    ∃ z : ℝ, g (continuumMetricPoint x z t r htr) +
      g (continuumMetricPoint z y r s hrs) =
      g (continuumMetricPoint x y t s (htr.trans hrs))

/-- Two fields agreeing at every `continuumMetricPoint` are equal. -/
theorem landscape_ext_metricPoint {g g' : C(DirectedLandscapeDomain, ℝ)}
    (h : ∀ x y s t (hst : s < t), g (continuumMetricPoint x y s t hst) =
      g' (continuumMetricPoint x y s t hst)) : g = g' := by
  ext u
  obtain ⟨v, hv⟩ := u
  have hu : (⟨v, hv⟩ : DirectedLandscapeDomain) =
      continuumMetricPoint (v 0) (v 1) (v 2) (v 3) hv := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  rw [hu]
  exact h _ _ _ _ hv

/-- Each fixed-time slab is a continuous, hence measurable, readout of the field. -/
theorem measurable_continuumLandscapeSlab (t s : ℝ) (hts : t < s) :
    Measurable (continuumLandscapeSlab t s hts) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- Duration scaling of a sheet is measurable. -/
theorem measurable_continuumLandscapeScaleSheet (d : ℝ) (hd : 0 < d) :
    Measurable (continuumLandscapeScaleSheet d hd) :=
  ((continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)).measurable

/-- The duration scaling depends on the duration only, not on the positivity proof. -/
theorem continuumLandscapeScaleSheet_congr {d e : ℝ} (hd : 0 < d) (he : 0 < e) (h : d = e) :
    continuumLandscapeScaleSheet d hd = continuumLandscapeScaleSheet e he := by
  subst e
  rfl

/-- A continuous self-map of the field space with a continuous two-sided inverse is a measurable
embedding (it is a homeomorphism of the Borel space). -/
theorem landscape_measurableEmbedding_of_inverse
    {T T' : C(DirectedLandscapeDomain, ℝ) → C(DirectedLandscapeDomain, ℝ)}
    (hT : Continuous T) (hT' : Continuous T') (h₁ : ∀ g, T' (T g) = g) (h₂ : ∀ g, T (T' g) = g) :
    MeasurableEmbedding T :=
  ({ toFun := T, invFun := T', left_inv := h₁, right_inv := h₂,
     continuous_toFun := hT, continuous_invFun := hT' } :
    C(DirectedLandscapeDomain, ℝ) ≃ₜ C(DirectedLandscapeDomain, ℝ)).toMeasurableEquiv
    |>.measurableEmbedding

/-- Independence of a family of measurable readouts under a pushforward is independence of the
composed readouts under the original measure. -/
theorem landscape_iIndepFun_map_of_comp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {β : ι → Type*} [m : ∀ i, MeasurableSpace (β i)] {μ : Measure Ω} {T : Ω → Ω'}
    (hT : Measurable T) {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (h : iIndepFun (fun i ω => f i (T ω)) μ) : iIndepFun f (μ.map T) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hmeas : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi => hf i (hsets i hi)
  rw [Measure.map_apply hT (Finset.measurableSet_biInter S hmeas)]
  simp only [Set.preimage_iInter]
  rw [Finset.prod_congr rfl fun i hi => Measure.map_apply hT (hmeas i hi)]
  exact h S hsets

/-- The clauses of `IsContinuumLandscapeLaw` transfer along a measurable field map whose slabs are
sheet maps of (possibly re-indexed) slabs, with matching marginals, preserved separation and
preserved metric composition. -/
theorem isContinuumLandscapeLaw_map {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)}
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsContinuumLandscapeLaw σ P)
    (T : C(DirectedLandscapeDomain, ℝ) → C(DirectedLandscapeDomain, ℝ))
    (hT : MeasurableEmbedding T)
    (E : {p : ℝ × ℝ // p.1 < p.2} → {p : ℝ × ℝ // p.1 < p.2})
    (S : {p : ℝ × ℝ // p.1 < p.2} → C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ)) (hS : ∀ i, Measurable (S i))
    (hslab : ∀ g i, continuumLandscapeSlab i.val.1 i.val.2 i.property (T g) =
      S i (continuumLandscapeSlab (E i).val.1 (E i).val.2 (E i).property g))
    (hmarg : ∀ i, (σ.toMeasure.map (continuumLandscapeScaleSheet ((E i).val.2 - (E i).val.1)
        (sub_pos.mpr (E i).property))).map (S i) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (i.val.2 - i.val.1) (sub_pos.mpr i.property)))
    (hsep : ∀ i j, (i.val.2 ≤ j.val.1 ∨ j.val.2 ≤ i.val.1) →
      ((E i).val.2 ≤ (E j).val.1 ∨ (E j).val.2 ≤ (E i).val.1))
    (hmetric : ∀ g, LandscapeMetricClause g → LandscapeMetricClause (T g)) :
    IsContinuumLandscapeLaw σ (P.map T) := by
  obtain ⟨hmargP, hindP, hmetP⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · -- The new slab is the sheet map of an old slab with the right marginal.
    intro t s hts
    let i : {p : ℝ × ℝ // p.1 < p.2} := ⟨(t, s), hts⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_continuumLandscapeSlab t s hts) hT.measurable]
    have hfun : continuumLandscapeSlab t s hts ∘ T =
        S i ∘ continuumLandscapeSlab (E i).val.1 (E i).val.2 (E i).property := by
      funext g
      exact hslab g i
    rw [hfun, ← Measure.map_map (hS i) (measurable_continuumLandscapeSlab _ _ _),
      hmargP]
    exact hmarg i
  · -- Re-index the separated intervals and compose the independent old slabs.
    intro k t s hts hsepk
    let i : Fin k → {p : ℝ × ℝ // p.1 < p.2} := fun j => ⟨(t j, s j), hts j⟩
    have hind := hindP k (fun j => (E (i j)).val.1) (fun j => (E (i j)).val.2)
      (fun j => (E (i j)).property) (fun a b hab => hsep (i a) (i b) (hsepk a b hab))
    have hcomp := hind.comp (fun j => S (i j)) (fun j => hS (i j))
    refine landscape_iIndepFun_map_of_comp hT.measurable
      (fun j => measurable_continuumLandscapeSlab _ _ _) ?_
    have hfun : (fun j g => continuumLandscapeSlab (t j) (s j) (hts j) (T g)) =
        fun j => S (i j) ∘ fun g => continuumLandscapeSlab (E (i j)).val.1 (E (i j)).val.2
          (E (i j)).property g := by
      funext j g
      exact hslab g (i j)
    rw [hfun]
    exact hcomp
  · -- The metric clause holds pointwise for the image of every good field.
    rw [ProbabilityMeasure.toMeasure_map, hT.ae_map_iff]
    exact hmetP.mono fun g hg => hmetric g hg

/-- A field map satisfying the transfer conditions preserves every directed-landscape law. -/
theorem map_eq_of_transfer {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P)
    (T : C(DirectedLandscapeDomain, ℝ) → C(DirectedLandscapeDomain, ℝ))
    (hT : MeasurableEmbedding T)
    (E : {p : ℝ × ℝ // p.1 < p.2} → {p : ℝ × ℝ // p.1 < p.2})
    (S : {p : ℝ × ℝ // p.1 < p.2} → C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ)) (hS : ∀ i, Measurable (S i))
    (hslab : ∀ g i, continuumLandscapeSlab i.val.1 i.val.2 i.property (T g) =
      S i (continuumLandscapeSlab (E i).val.1 (E i).val.2 (E i).property g))
    (hmarg : ∀ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ → ∀ i,
      (σ.toMeasure.map (continuumLandscapeScaleSheet ((E i).val.2 - (E i).val.1)
        (sub_pos.mpr (E i).property))).map (S i) =
      σ.toMeasure.map (continuumLandscapeScaleSheet (i.val.2 - i.val.1) (sub_pos.mpr i.property)))
    (hsep : ∀ i j, (i.val.2 ≤ j.val.1 ∨ j.val.2 ≤ i.val.1) →
      ((E i).val.2 ≤ (E j).val.1 ∨ (E j).val.2 ≤ (E i).val.1))
    (hmetric : ∀ g, LandscapeMetricClause g → LandscapeMetricClause (T g)) :
    P.map T = P := by
  obtain ⟨σ, hσ, hlaw⟩ := hP
  exact continuumLandscapeLawInterface_unique σ _ _
    (isContinuumLandscapeLaw_map hlaw T hT E S hS hslab (hmarg σ hσ) hsep hmetric) hlaw

end KPZIdentification.LandscapeFacts

end
