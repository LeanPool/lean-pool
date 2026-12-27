/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from DiffChart3 in the upstream project.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartGradientEstimate
import Mathlib.Analysis.Normed.Group.Completion

/-! # Coordinate gradient limits on the Friedrichs form domain -/

@[expose] public section

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal InnerProductSpace Topology


namespace CutoffRigidity.Riemann.Diff

open CutCur

section Limit

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

include hV hμ in
theorem memLp_chartGrad (a : testSub F M) :
    MemLp (chartGrad F x₀ (a : M → ℝ)) 2 (chartNu F V x₀) := by
  have hTm : MeasurableSet (chartAt F x₀).target := (chartAt F x₀).open_target.measurableSet
  have hasm : AEStronglyMeasurable (chartGrad F x₀ (a : M → ℝ)) (chartNu F V x₀) :=
    ((continuousOn_chartGrad F x₀ a.property.1).aestronglyMeasurable hTm).mono_ac (chartNu_ac F x₀)
  have h1 := eLpNorm_two_sq hasm
  have h2 := chartGrad_lintegral_le F hV hμ x₀ a
  have h3 : eLpNorm (chartGrad F x₀ (a : M → ℝ)) 2 (chartNu F V x₀) ^ 2 < ⊤ := by
    rw [h1]; exact lt_of_le_of_lt h2 ENNReal.ofReal_lt_top
  have h3' := (ENNReal.pow_lt_top_iff.mp h3).resolve_right (by norm_num : (2 : ℕ) ≠ 0)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 h3'

include hV hμ in
omit [IsFiniteMeasure μ] in
theorem memLp_chartPull {H : M → ℝ} (hH : Measurable H) (hmem : MemLp H 2 μ) :
    MemLp (fun z ↦ H ((chartAt F x₀).symm z)) 2 (chartNu F V x₀) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  exact lt_of_le_of_lt (eLpNorm_chartNu_comp_le F hV hμ x₀ hH).2 hmem.eLpNorm_lt_top

/-- The `L²(ν, F)`-element given by the coordinate gradient of a test function. -/
noncomputable def gradLp (a : testSub F M) : Lp F 2 (chartNu F V x₀) :=
  (memLp_chartGrad F hV hμ x₀ a).toLp (chartGrad F x₀ (a : M → ℝ))

include hV hμ in
theorem norm_gradLp_sub_sq_le (a b : testSub F M) :
    ‖gradLp F hV hμ x₀ a - gradLp F hV hμ x₀ b‖ ^ 2 ≤
      ∫ x, carre F ((a - b : testSub F M) : M → ℝ) ((a - b : testSub F M) : M → ℝ) x ∂μ := by
  have hsub : gradLp F hV hμ x₀ a - gradLp F hV hμ x₀ b = gradLp F hV hμ x₀ (a - b) := by
    unfold gradLp
    rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
    have htarget := ae_restrict_mem (μ := (volume : Measure F))
      (chartAt F x₀).open_target.measurableSet
    filter_upwards [(chartNu_ac F x₀).ae_le htarget] with z hz
    exact (chartGrad_sub F x₀ a.property.1 b.property.1 hz).symm
  rw [hsub, gradLp, Lp.norm_toLp, ← ENNReal.toReal_pow]
  have hnorm := eLpNorm_two_sq (memLp_chartGrad F hV hμ x₀ (a - b)).aestronglyMeasurable
  rw [hnorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (chartGrad_lintegral_le F hV hμ x₀ (a - b))).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun x ↦ carre_nonneg F _ x))

/-- Transport to the chart of a measurable `L²(μ)` function, as an element of `L²(ν)`. -/
noncomputable def pullLp {H : M → ℝ} (hH : Measurable H) (hmem : MemLp H 2 μ) :
    Lp ℝ 2 (chartNu F V x₀) :=
  (memLp_chartPull F hV hμ x₀ hH hmem).toLp (fun z ↦ H ((chartAt F x₀).symm z))

include hV hμ in
omit [IsFiniteMeasure μ] in
theorem norm_pullLp_sub_le {H H' : M → ℝ} (hH : Measurable H) (hmem : MemLp H 2 μ)
    (hH' : Measurable H') (hmem' : MemLp H' 2 μ) :
    ‖pullLp F hV hμ x₀ hH hmem - pullLp F hV hμ x₀ hH' hmem'‖ ≤ (eLpNorm (H - H') 2 μ).toReal := by
  have e1 : pullLp F hV hμ x₀ hH hmem - pullLp F hV hμ x₀ hH' hmem' =
      ((memLp_chartPull F hV hμ x₀ hH hmem).sub (memLp_chartPull F hV hμ x₀ hH' hmem')).toLp
        ((fun z ↦ H ((chartAt F x₀).symm z)) - fun z ↦ H' ((chartAt F x₀).symm z)) := by
    unfold pullLp
    exact (MemLp.toLp_sub _ _).symm
  rw [e1, Lp.norm_toLp]
  have := (eLpNorm_chartNu_comp_le F hV hμ x₀ (hH.sub hH')).2
  refine ENNReal.toReal_mono (hmem.sub hmem').eLpNorm_ne_top ?_
  exact this

end Limit

section FormLimit

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

/-- The scalar transport of a test function as an element of `L²(ν)`. -/
noncomputable def testPullLp (a : testSub F M) : Lp ℝ 2 (chartNu F V x₀) :=
  pullLp F hV hμ x₀ a.property.1.continuous.measurable (testSub_memLp F a μ)

/-- The scalar transport of an `L²(μ)` class (via its strongly measurable representative). -/
noncomputable def lpPullLp (u : M →₂[μ] ℝ) : Lp ℝ 2 (chartNu F V x₀) :=
  pullLp F hV hμ x₀ (Lp.stronglyMeasurable u).measurable (Lp.memLp u)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)] in
theorem norm_toL2_sub_eq (a : testSub F M) (u : M →₂[μ] ℝ) :
    ‖testToL2 F μ a - u‖ = (eLpNorm ((a : M → ℝ) - (u : M → ℝ)) 2 μ).toReal := by
  have hmem := testSub_memLp F a μ
  have hu : MemLp (u : M → ℝ) 2 μ := Lp.memLp u
  have e2 : testToL2 F μ a - u = (hmem.sub hu).toLp ((a : M → ℝ) - (u : M → ℝ)) := by
    rw [MemLp.toLp_sub hmem hu, Lp.toLp_coeFn]
    rfl
  rw [e2, Lp.norm_toLp]

/-- Any element of the Friedrichs form domain is approximated by smooth core functions
whose coordinate gradients converge in the weighted chart L² space. -/
theorem exists_gradient_limit {u : M →₂[μ] ℝ}
    (hu : u ∈ (diffFormData F hV hμ).Q) :
    ∃ (a : ℕ → testSub F M) (G : Lp F 2 (chartNu F V x₀)),
      Tendsto (fun n ↦ testToL2 F μ (a n)) atTop (𝓝 u) ∧
      (∃ x : (diffFormData F hV hμ).K,
        (diffFormData F hV hμ).ι x = u ∧
        Tendsto (fun n ↦ ((show (diffFormData F hV hμ).Dom from
          ⟨testToL2 F μ (a n), a n, rfl⟩) : (diffFormData F hV hμ).K)) atTop (𝓝 x)) ∧
      Tendsto (fun n ↦ gradLp F hV hμ x₀ (a n)) atTop (𝓝 G) ∧
      Tendsto (fun n ↦ testPullLp F hV hμ x₀ (a n)) atTop (𝓝 (lpPullLp F hV hμ x₀ u)) := by
  let S := diffFormData F hV hμ
  obtain ⟨x, hx⟩ := (S.mem_Q_iff u).1 hu
  obtain ⟨sequence, hrange, hlimit⟩ := mem_closure_iff_seq_limit.1
    (UniformSpace.Completion.denseRange_coe (α := S.Dom) x)
  choose f hf using hrange
  have hfconv : Tendsto (fun n ↦ (f n : S.K)) atTop (𝓝 x) := hlimit.congr (fun n ↦ (hf n).symm)
  have hcore (n : ℕ) : ∃ a : testSub F M, testToL2 F μ a = S.emb (f n) :=
    (show S.D from f n).property
  choose a ha using hcore
  let core (a : testSub F M) : S.Dom := ⟨testToL2 F μ a, a, rfl⟩
  have hcore_eq (n : ℕ) : core (a n) = f n := Subtype.ext (ha n)
  have hcoreconv : Tendsto (fun n ↦ (core (a n) : S.K)) atTop (𝓝 x) :=
    hfconv.congr (fun n ↦ congrArg (fun b : S.Dom ↦ (b : S.K)) (hcore_eq n).symm)
  have hconv : Tendsto (fun n ↦ testToL2 F μ (a n)) atTop (𝓝 u) := by
    rw [← hx]
    exact ((S.ι.continuous.tendsto x).comp hcoreconv).congr (fun n ↦ S.ι_coe (core (a n)))
  have hbound (a b : testSub F M) :
      ‖gradLp F hV hμ x₀ a - gradLp F hV hμ x₀ b‖ ≤ ‖core a - core b‖ := by
    have hsub : core a - core b = core (a - b) := Subtype.ext (map_sub (testToL2 F μ) a b).symm
    have henergy : ‖core (a - b)‖ ^ 2 =
        ‖S.emb (core (a - b))‖ ^ 2 +
          ∫ y, carre F ((a - b : testSub F M) : M → ℝ) ((a - b : testSub F M) : M → ℝ) y ∂μ := by
      rw [← real_inner_self_eq_norm_sq, S.inner_dom, real_inner_self_eq_norm_sq]
      exact congrArg (‖S.emb (core (a - b))‖ ^ 2 + ·) (en_diffFormData F hV hμ (a - b) (a - b))
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsub, henergy]
    exact (norm_gradLp_sub_sq_le F hV hμ x₀ a b).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hcs : CauchySeq (fun n ↦ gradLp F hV hμ x₀ (a n)) := by
    rw [Metric.cauchySeq_iff] at ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcoreconv.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hbound (a m) (a n)).trans_lt ?_
    simpa only [dist_eq_norm, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe] using hN m hm n hn
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨a, G, hconv, ⟨x, hx, hcoreconv⟩, hG, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 hconv)
  rw [norm_toL2_sub_eq F (a n) u]
  exact norm_pullLp_sub_le F hV hμ x₀ _ _ _ _

end FormLimit

end CutoffRigidity.Riemann.Diff
