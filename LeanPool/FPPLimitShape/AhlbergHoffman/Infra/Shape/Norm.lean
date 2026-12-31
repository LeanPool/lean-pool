/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Moments
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Unique
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantLimit
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm

/-!
# The time constant is a norm, and the radial limits

Under A1 we transport the law to the lattice of FPP-variance (`P.map Bridge.configEquiv`), where
the lattice time constant `g(z) = inf_{n ≥ 1} E T(0, n z) / n` is homogeneous, subadditive and
symmetric, at least `a |z|` by Kesten's estimate and at most `A |z|` by the linear bound on the
mean (`Shape/Moments`). Hence it is the restriction to the lattice of a norm (`exists_ptNorm_extend`
of FPP-variance), which we pull back to `Plane`.

The main result is `exists_planeNorm_ae_tendsto`: there is a norm `μ` on the plane such that for
every `z ∈ ℤ²`, almost surely `T(0, n z) / n → μ(z)`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### From the plane to the lattice of FPP-variance -/

/-- The linear map `ℝ² → Pt 1` matching `toPlane` with `point ∘ toVertex`. -/
def planeToPt : Plane →ₗ[ℝ] CurvatureVariance.Pt 1 where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun _ : Fin 1 ↦ x 1))
  map_add' x y := by
    refine CurvatureVariance.Infra.FPP.pt_ext ?_ ?_
    · simp
    · ext i; simp
  map_smul' c x := by
    refine CurvatureVariance.Infra.FPP.pt_ext ?_ ?_
    · simp
    · ext i; simp

theorem planeToPt_toPlane (z : ℤ × ℤ) :
    planeToPt (toPlane z) = CurvatureVariance.point (Bridge.toVertex z) := by
  refine CurvatureVariance.Infra.FPP.pt_ext ?_ ?_
  · simp [planeToPt, toPlane_apply_zero, Bridge.toVertex]
  · ext i
    simp [planeToPt, toPlane_apply_one, Bridge.toVertex, CurvatureVariance.transversePoint]

theorem planeToPt_eq_zero {x : Plane} (hx : planeToPt x = 0) : x = 0 := by
  have h0 : x 0 = 0 := by
    simpa [planeToPt] using congrArg (fun p : CurvatureVariance.Pt 1 ↦ p.fst) hx
  have h1 : x 1 = 0 := by
    simpa [planeToPt] using congrArg (fun p : CurvatureVariance.Pt 1 ↦ p.snd.ofLp 0) hx
  rw [Convex.eq_iff]
  simp [h0, h1]

theorem norm_point_toVertex (z : ℤ × ℤ) :
    ‖CurvatureVariance.point (Bridge.toVertex z)‖ = ‖toPlane z‖ := by
  have h1 := CurvatureVariance.Infra.FPP.norm_point_sq (Bridge.toVertex z)
  have e1 : (((Bridge.toVertex z).1 : ℤ) : ℝ) = z.1 := rfl
  have h3 : ‖CurvatureVariance.transversePoint (Bridge.toVertex z).2‖ ^ 2 = (z.2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [CurvatureVariance.transversePoint, Bridge.toVertex]
  rw [e1, h3] at h1
  have h2 := Convex.norm_sq_eq (toPlane z)
  rw [toPlane_apply_zero, toPlane_apply_one] at h2
  rw [← h2] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem toVertex_nsmul (n : ℕ) (z : ℤ × ℤ) :
    Bridge.toVertex (n • z) = n • Bridge.toVertex z := by
  ext
  · simp [Bridge.toVertex]
  · simp [Bridge.toVertex]

theorem abs_fst_le_norm_toPlane (z : ℤ × ℤ) : |(z.1 : ℝ)| ≤ ‖toPlane z‖ := by
  simpa [toPlane_apply_zero] using Convex.abs_apply_le_norm (toPlane z) 0

theorem abs_snd_le_norm_toPlane (z : ℤ × ℤ) : |(z.2 : ℝ)| ≤ ‖toPlane z‖ := by
  simpa [toPlane_apply_one] using Convex.abs_apply_le_norm (toPlane z) 1

/-! ### The transported law -/

variable {P : Measure Config} {F : Measure ℝ≥0}

theorem passageTime_configEquiv_symm (ω : Config) (u v : CurvatureVariance.Vertex 1) :
    CurvatureVariance.passageTime (Bridge.configEquiv ω) u v =
      passageTime ω (Bridge.toVertex.symm u) (Bridge.toVertex.symm v) := by
  rw [Bridge.passageTime_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem meanTime_map_toVertex (z : ℤ × ℤ) :
    CurvatureVariance.Infra.FPP.meanTime (P.map Bridge.configEquiv) (Bridge.toVertex z) =
      ∫ ω, (passageTime ω 0 z : ℝ) ∂P := by
  rw [CurvatureVariance.Infra.FPP.meanTime, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Bridge.passageTime_eq, Bridge.toVertex_zero]

theorem integrable_map_passageTime (hP : IsIIDWeights P F) [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞)
    (u v : CurvatureVariance.Vertex 1) :
    Integrable (fun ω ↦ (CurvatureVariance.passageTime ω u v : ℝ))
      (P.map Bridge.configEquiv) := by
  rw [integrable_map_equiv]
  refine (integrable_passageTime hP hA (Bridge.toVertex.symm u)
    (Bridge.toVertex.symm v)).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply, passageTime_configEquiv_symm]

/-- The linear bound on the mean passage time. -/
theorem integral_passageTime_le (hP : IsIIDWeights P F) [IsProbabilityMeasure P]
    [IsProbabilityMeasure F] (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (z : ℤ × ℤ) :
    ∫ ω, (passageTime ω 0 z : ℝ) ∂P ≤
      ((∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P).toReal +
        (∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P).toReal) * ‖toPlane z‖ := by
  set c₁ := ∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P
  set c₂ := ∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P
  have hc₁ : c₁ ≠ ∞ := (lintegral_minCost4_hBypass_lt_top hP hA).ne
  have hc₂ : c₂ ≠ ∞ := (lintegral_minCost4_vBypass_lt_top hP hA).ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _)
    (measurable_passageTime_real _ _).aestronglyMeasurable]
  have hle : ∫⁻ ω, ENNReal.ofReal (passageTime ω 0 z : ℝ) ∂P ≤
      z.1.natAbs * c₁ + z.2.natAbs * c₂ := by
    simp only [ENNReal.ofReal_coe_nnreal]
    exact lintegral_passageTime_le hP z
  have hfin : (z.1.natAbs : ℝ≥0∞) * c₁ + z.2.natAbs * c₂ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hc₁, ENNReal.mul_ne_top (by simp) hc₂⟩
  refine (ENNReal.toReal_mono hfin hle).trans ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hc₁) (ENNReal.mul_ne_top (by simp) hc₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have h1 : ((z.1.natAbs : ℕ) : ℝ) ≤ ‖toPlane z‖ := by
    rw [Nat.cast_natAbs]
    exact_mod_cast abs_fst_le_norm_toPlane z
  have h2 : ((z.2.natAbs : ℕ) : ℝ) ≤ ‖toPlane z‖ := by
    rw [Nat.cast_natAbs]
    exact_mod_cast abs_snd_le_norm_toPlane z
  have hc₁' : 0 ≤ c₁.toReal := ENNReal.toReal_nonneg
  have hc₂' : 0 ≤ c₂.toReal := ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h1 hc₁', mul_le_mul_of_nonneg_right h2 hc₂']

/-! ### The lattice time constant -/

theorem image_Ici_one_eq_range {α : Type*} (f : ℕ → α) :
    f '' Set.Ici 1 = Set.range fun n : ℕ ↦ f (n + 1) := by
  ext y
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨n - 1, ?_⟩
    simp only
    congr 1
    simp only [Set.mem_Ici] at hn
    omega
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, by simp, rfl⟩

/-- The lattice time constant of FPP-variance is the infimum of the normalized mean passage
times along the multiples of `z`. -/
theorem latticeTimeConstant_toVertex (z : ℤ × ℤ) :
    CurvatureVariance.Infra.FPP.latticeTimeConstant (P.map Bridge.configEquiv)
        (Bridge.toVertex z) =
      ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1) := by
  rw [CurvatureVariance.Infra.FPP.latticeTimeConstant, image_Ici_one_eq_range, sInf_range]
  refine iInf_congr fun n ↦ ?_
  rw [← toVertex_nsmul, meanTime_map_toVertex]
  push_cast
  rfl

/-- A deterministic norm with almost sure radial limits for
i.i.d. weights with a subcritical zero atom. -/
theorem exists_planeNorm_ae_tendsto_of_subcritical [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (μ.val (toPlane z))) := by
  set P' := P.map Bridge.configEquiv with hP'def
  have : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff Bridge.configEquiv.measurable.aemeasurable).2
      inferInstance
  have hP' : CurvatureVariance.IsIIDWeights P' F := (Bridge.isIIDWeights_map_iff P F).1 hP
  have hT : ∀ a, MeasurePreserving (CurvatureVariance.Infra.FPP.translate a) P' P' :=
    CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP'
  have hI : ∀ u v : CurvatureVariance.Vertex 1,
      Integrable (fun ω ↦ (CurvatureVariance.passageTime ω u v : ℝ)) P' :=
    integrable_map_passageTime hP hA
  have hK : CurvatureVariance.Infra.FPP.KestenEstimate 1 F :=
    CurvatureVariance.measure_exists_isPath_walkCost_lt_le le_rfl F h0
  obtain ⟨a, c, ha, hc, hcheap⟩ := CurvatureVariance.Infra.FPP.KestenEstimate.exists_cheapPaths hK
  set A := (∫⁻ ω, (minCost4 hBypass ω : ℝ≥0∞) ∂P).toReal +
    (∫⁻ ω, (minCost4 vBypass ω : ℝ≥0∞) ∂P).toReal
  have hlin : ∀ x : CurvatureVariance.Vertex 1,
      CurvatureVariance.Infra.FPP.meanTime P' x ≤ A * ‖CurvatureVariance.point x‖ := by
    intro x
    obtain ⟨z, rfl⟩ := Bridge.toVertex.surjective x
    rw [meanTime_map_toVertex, norm_point_toVertex]
    exact integral_passageTime_le hP hA z
  obtain ⟨μ', hμ'⟩ := CurvatureVariance.Infra.FPP.exists_ptNorm_extend ha
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_nsmul hT hI)
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_add_le hT hI)
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_neg hT hI)
    (CurvatureVariance.Infra.FPP.le_latticeTimeConstant hT hI ha hc (hcheap P' hP'))
    (CurvatureVariance.Infra.FPP.latticeTimeConstant_le hT hI hlin)
  refine ⟨⟨μ'.val.comp planeToPt, fun x hx ↦ planeToPt_eq_zero (μ'.property _ hx)⟩, fun z ↦ ?_⟩
  have hval : (μ'.val.comp planeToPt) (toPlane z) =
      ⨅ n : ℕ, (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1) := by
    rw [Seminorm.comp_apply, planeToPt_toPlane, hμ', latticeTimeConstant_toVertex]
  rcases eq_or_ne z 0 with rfl | hz
  · refine ae_of_all _ fun ω ↦ ?_
    simp only [smul_zero, passageTime_self, NNReal.coe_zero, zero_div, toPlane_zero, map_zero]
    exact tendsto_const_nhds
  · simp only
    rw [hval]
    exact ae_tendsto_passageTime_div hP hz (integrable_passageTime hP hA 0 z)

/-- Almost sure radial limits for i.i.d. atomless weights. -/
theorem exists_planeNorm_ae_tendsto [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) (hF : ∀ x, F {x} = 0)
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (μ.val (toPlane z))) :=
  exists_planeNorm_ae_tendsto_of_subcritical hP
    (Bridge.singleton_lt_bondCriticalProb_of_forall_eq_zero F hF) hA

end AhlbergHoffman.Shape
