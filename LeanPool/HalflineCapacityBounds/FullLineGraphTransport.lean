/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.WeakDerivativeMollification
public import LeanPool.HalflineCapacityBounds.DirichletGraphFourierPosition

/-! Restriction transports genuine full-line L2 limits into the unchanged
weighted Dirichlet graph. These interfaces do not assume the domain converse. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore
/-- Complex L² for Lebesgue measure on the full real line. -/
abbrev FL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- Restrict a full-line L² class to the positive half-line. -/
def fullLineRestrictLp (U : FL2) : HL2 :=
  (show MemLp (fun x => U x) 2 HalflineGround.halfline from
    (Lp.memLp U).restrict (Ioi (0 : ℝ))).toLp (fun x => U x)

lemma fullLineRestrictLp_coeFn (U : FL2) :
    (fun x => fullLineRestrictLp U x) =ᵐ[HalflineGround.halfline] (fun x => U x) :=
  MemLp.coeFn_toLp _

lemma fullLineRestrictLp_norm_le (U : FL2) : ‖fullLineRestrictLp U‖ ≤ ‖U‖ := by
  rw [fullLineRestrictLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top U)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma fullLineRestrictLp_add (U V : FL2) :
    fullLineRestrictLp (U + V) = fullLineRestrictLp U + fullLineRestrictLp V := by
  apply Lp.ext
  filter_upwards [fullLineRestrictLp_coeFn (U + V),
    fullLineRestrictLp_coeFn U, fullLineRestrictLp_coeFn V,
    ae_restrict_of_ae (Lp.coeFn_add U V),
    Lp.coeFn_add (fullLineRestrictLp U) (fullLineRestrictLp V)] with x h0 h1 h2 h3 h4
  rw [h0, h4]
  change (U + V) x = fullLineRestrictLp U x + fullLineRestrictLp V x
  rw [h1, h2]
  exact h3

lemma fullLineRestrictLp_smul (c : ℂ) (U : FL2) :
    fullLineRestrictLp (c • U) = c • fullLineRestrictLp U := by
  apply Lp.ext
  filter_upwards [fullLineRestrictLp_coeFn (c • U), fullLineRestrictLp_coeFn U,
    ae_restrict_of_ae (Lp.coeFn_smul c U),
    Lp.coeFn_smul c (fullLineRestrictLp U)] with x h0 h1 h2 h3
  rw [h0, h3]
  change (c • U) x = c • fullLineRestrictLp U x
  rw [h1]
  exact h2

/-- Restriction from full-line to half-line L² as a continuous complex-linear map. -/
def fullLineRestrictCLM : FL2 →L[ℂ] HL2 :=
  ({ toFun := fullLineRestrictLp
     map_add' := fullLineRestrictLp_add
     map_smul' := fullLineRestrictLp_smul } : FL2 →ₗ[ℂ] HL2).mkContinuous 1
    (fun U => by simpa using fullLineRestrictLp_norm_le U)

lemma fullLineRestrictLp_tendsto {ι : Type*} {l : Filter ι}
    {u : ι → FL2} {U : FL2} (hu : Tendsto u l (𝓝 U)) :
    Tendsto (fun i => fullLineRestrictLp (u i)) l (𝓝 (fullLineRestrictLp U)) :=
  fullLineRestrictCLM.continuous.continuousAt.tendsto.comp hu

lemma fullLineRestrict_zeroExtend (F : HL2) :
    fullLineRestrictLp (zeroExtendLp F) = F := by
  apply Lp.ext
  filter_upwards [fullLineRestrictLp_coeFn (zeroExtendLp F),
    ae_restrict_of_ae (zeroExtendLp_coeFn F),
    ae_restrict_mem measurableSet_Ioi] with x h0 h1 hx
  rw [h0, h1]
  simp [zeroExtend, hx]

lemma fullLineGraph_tendsto {ι : Type*} {l : Filter ι}
    {u w v : ι → FL2} {U W V : FL2}
    (hu : Tendsto u l (𝓝 U)) (hw : Tendsto w l (𝓝 W)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => (fullLineRestrictLp (u i), fullLineRestrictLp (w i),
      fullLineRestrictLp (v i)) : ι → GraphPoint) l
      (𝓝 (fullLineRestrictLp U, fullLineRestrictLp W, fullLineRestrictLp V)) :=
  (fullLineRestrictLp_tendsto hu).prodMk_nhds
    ((fullLineRestrictLp_tendsto hw).prodMk_nhds (fullLineRestrictLp_tendsto hv))

/-- Closedness permits successive (mollifier, cutoff, translation) limits;
no artificial diagonal sequence or replacement of the core is needed. -/
theorem dirichletGraph_of_fullLine_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {u w v : ι → FL2} {U W V : FL2}
    (hu : Tendsto u l (𝓝 U)) (hw : Tendsto w l (𝓝 W)) (hv : Tendsto v l (𝓝 V))
    (hg : ∀ᶠ i in l, (fullLineRestrictLp (u i), fullLineRestrictLp (w i),
      fullLineRestrictLp (v i)) ∈ dirichletGraph) :
    (fullLineRestrictLp U, fullLineRestrictLp W, fullLineRestrictLp V) ∈ dirichletGraph :=
  isClosed_closure.mem_of_tendsto (fullLineGraph_tendsto hu hw hv) hg

lemma graph_zeroExtend_fullLineWeakDerivative {g : GraphPoint}
    (hg : g ∈ dirichletGraph) :
    FullLineWeakDerivative (zeroExtend g.1) (zeroExtend g.2.2) := by
  intro φ hφ hdφ hcφ
  have hφc : Differentiable ℝ (fun x => (φ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp hφ
  have hderiv : deriv (fun x => (φ x : ℂ)) = fun x => ((deriv φ : ℝ → ℝ) x : ℂ) := by
    funext x
    simpa only [Complex.ofRealCLM_apply] using
      ((hφ x).hasDerivAt.ofReal_comp).deriv
  have hdφc : Continuous (deriv (fun x => (φ x : ℂ))) := by
    rw [hderiv]
    exact Complex.continuous_ofReal.comp hdφ
  have hcφc : HasCompactSupport (fun x => (φ x : ℂ)) :=
    hcφ.comp_left (show Complex.ofReal 0 = 0 from rfl)
  obtain ⟨_, _, h0, h1, he⟩ := graph_zeroExtend_weak_derivative hg
    (fun x => (φ x : ℂ)) hφc hdφc hcφc
  simpa only [hderiv, Complex.real_smul, mul_comm] using And.intro h0 (And.intro h1 he)

lemma L2_toLp_norm_squared {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← L2_integral_squared_norm]
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

lemma L2_toLp_norm_le_of_bound {μ : Measure ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M * ‖g x‖) :
    ‖hf.toLp f‖ ≤ M * ‖hg.toLp g‖ := by
  have he : ‖hf.toLp f‖^2 ≤ (M * ‖hg.toLp g‖)^2 := by
    rw [L2_toLp_norm_squared, mul_pow, L2_toLp_norm_squared, ← integral_const_mul]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul _)
    filter_upwards [hb] with x hx
    nlinarith [norm_nonneg (f x), norm_nonneg (g x)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp he

lemma compact_weighted_memLp {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ᵐ x ∂volume, M < |x| → f x = 0) :
    MemLp (fun x => x • f x) 2 volume := by
  apply (hf.const_smul M).of_le (aestronglyMeasurable_id.smul hf.aestronglyMeasurable)
  filter_upwards [hs] with x hx
  by_cases h : M < |x|
  · simp [hx h]
  · change ‖x • f x‖ ≤ ‖M • f x‖
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg (f x))

/-- Uniform compact support converts genuine strong L2 state convergence into
strong L2 convergence of the literal coordinate-weighted state. -/
lemma compact_weighted_tendsto {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℂ}
    {u : ℝ → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) (hu : MemLp u 2 volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hsf : ∀ i, ∀ᵐ x ∂volume, M < |x| → f i x = 0)
    (hsu : ∀ᵐ x ∂volume, M < |x| → u x = 0)
    (ht : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hu.toLp u))) :
    Tendsto (fun i => (compact_weighted_memLp (hf i) hM (hsf i)).toLp
      (fun x => x • f i x)) l
      (𝓝 ((compact_weighted_memLp hu hM hsu).toLp (fun x => x • u x))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun i => M * ‖(hf i).toLp (f i) - hu.toLp u‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul M
  apply squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hlim
  let a := compact_weighted_memLp (hf i) hM (hsf i)
  let b := compact_weighted_memLp hu hM hsu
  rw [← MemLp.toLp_sub a b, ← MemLp.toLp_sub (hf i) hu]
  apply L2_toLp_norm_le_of_bound _ _ hM
  filter_upwards [hsf i, hsu] with x hx hy
  change ‖x • f i x - x • u x‖ ≤ M * ‖f i x - u x‖
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  by_cases h : M < |x|
  · simp [hx h, hy h]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg _)


end CXS6105f.DirichletCore
