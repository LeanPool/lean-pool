/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.AffineNative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
C182 original triad. Staged without compiler. Binds arbitrary actual whitened
mark fields to the actual transverse unitary Fourier slices in a native
orthogonal chart, with absent-pocket support in the cycle-frequency preimage
of the original R-dilated pockets. There is no supplied slice-integrability
hypothesis, spectral floor, or detector replacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set U22P FourierTransform ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace C182TriadOp

/-- The `d + 1` transverse coordinates in the native half-space chart. -/
abbrev HalfSpaceTransverse (d : ℕ) := C182Rank.TensorSpace (d+1)
private def σ : ℝ := 2 * Real.pi

private theorem σpos : 0 < σ := by unfold σ; positivity

private def scaledCycleDensity {D : ℕ} (a : TriadExteriorData D)
    (i : a.pockets) (φ : a.AngularMark i) (k : Site D) : ℂ :=
  (Real.sqrt (σ^D) : ℂ) * φ.val (σ • k)

private theorem scaledCycleDensity_L1_L2 {D : ℕ} (a : TriadExteriorData D)
    (i : a.pockets) (φ : a.AngularMark i) :
    Integrable (scaledCycleDensity a i φ) ∧ MemLp (scaledCycleDensity a i φ) 2 := by
  let S := a.R • a.Ω i.val
  have hS : MeasurableSet S := by
    have hEq : S = (fun k : Site D => a.R⁻¹ • k) ⁻¹' a.Ω i.val := by
      ext k; exact mem_smul_set_iff_inv_smul_mem₀ a.radius_pos.ne' _ _
    rw [hEq]
    exact (a.measurablePockets i.val).preimage
      (show Continuous (fun k : Site D => a.R⁻¹ • k) by fun_prop).measurable
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Site D)).mp
    ((a.boundedPockets i.val).smul₀ a.R)
  have hfin : volume S ≠ ⊤ :=
    ne_of_lt ((measure_mono hM).trans_lt measure_closedBall_lt_top)
  let _ : IsFiniteMeasure ((volume : Measure (Site D)).restrict S) :=
    isFiniteMeasure_restrict.mpr hfin
  have h₂ : MemLp (φ.val : Site D → ℂ) 2 := Lp.memLp φ.val
  have h₁ : Integrable (φ.val : Site D → ℂ) := by
    have h := (h₂.restrict S).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    apply ((integrable_indicator_iff hS).mpr h).congr
    filter_upwards [φ.property] with k hk
    by_cases b : k ∈ S
    · exact indicator_of_mem b _
    · exact (indicator_of_notMem b _).trans (hk b).symm
  refine ⟨(h₁.comp_smul σpos.ne').const_mul _, ?_⟩
  have hEq : MemLp (fun k : Site D => φ.val (σ • k)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      (h₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume σpos.ne'))).mpr
    exact (h₂.integrable_norm_pow (p := 2) (by norm_num)).comp_smul σpos.ne'
  exact hEq.const_mul _

private theorem angularWave_eq_cycle_inverse {D : ℕ} (a : TriadExteriorData D)
    (i : a.pockets) (φ : a.AngularMark i) (x : Site D) :
    a.angularWave i φ x = (𝓕⁻ (scaledCycleDensity a i φ) : Site D → ℂ) x := by
  let q := Real.sqrt (σ^D)
  let F (k : Site D) := Complex.exp ((⟪x,k⟫_ℝ : ℂ) * Complex.I) * φ.val k
  let G (k : Site D) :=
    Complex.exp ((↑(σ * ⟪k,x⟫_ℝ) : ℂ) * Complex.I) * φ.val (σ • k)
  have qpos : 0 < q := Real.sqrt_pos.2 (pow_pos σpos D)
  have qne : (q : ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have q2 : ((σ^D : ℝ) : ℂ) = (q : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg σpos.le D)).symm
  have ja : (∫ k, F k) = σ^D • ∫ k, F (σ • k) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site D))
      (fun k : Site D => F (σ • k)) σpos.le
    simpa only [smul_inv_smul₀ σpos.ne', finrank_euclideanSpace_fin] using h
  have eq (k : Site D) : F (σ • k) = G k := by
    dsimp only [F, G]
    rw [real_inner_smul_right, real_inner_comm x k]
  have hi : (𝓕⁻ (scaledCycleDensity a i φ) : Site D → ℂ) x = (q : ℂ) * ∫ k, G k := by
    rw [Real.fourierInv_eq', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    simp only [G, scaledCycleDensity, σ, q, smul_eq_mul]
    ring
  rw [hi, a.angularWave_apply]
  change (q : ℂ)⁻¹ * (∫ k, F k) = (q : ℂ) * ∫ k, G k
  rw [ja]
  simp_rw [eq]
  rw [RCLike.real_smul_eq_coe_mul]
  change (q : ℂ)⁻¹ * (((σ^D : ℝ) : ℂ) * ∫ k, G k) = (q : ℂ) * ∫ k, G k
  rw [q2]
  field_simp [qne]

/-- The actual block whitening preserves the given native mark. -/
def TriadExteriorData.actualWhitenedMark {D : ℕ} (a : TriadExteriorData D)
    (i : a.pockets) (θ : ℝ) (h : a.Mark i) : a.Mark i :=
  ⟨a.actualWhitening θ h.val, by
    have e := DFunLike.congr_fun
      (a.marks.blockInverseRoot_commute (a.covariance θ) i).eq h.val
    change a.actualWhitening θ (a.marks.P i h.val) =
      a.marks.P i (a.actualWhitening θ h.val) at e
    rw [h.property] at e
    exact e.symm⟩

private def normalPart {Z : Type*} (q : Z × ℝ → ℂ) (z : Z) (t : ℝ) : ℂ :=
  (𝓕⁻ (fun r : ℝ => q (z,r)) : ℝ → ℂ) t

-- Use scalar product Fubini rather than assuming an outer Bochner L² field.
private theorem normalPart_slices {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [SFinite μ] (q : Z × ℝ → ℂ) (hq : StronglyMeasurable q)
    (h₁ : Integrable q (μ.prod (volume : Measure ℝ)))
    (h₂ : MemLp q 2 (μ.prod (volume : Measure ℝ))) :
    (∀ t : ℝ, Integrable (fun z => normalPart q z t) μ) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), MemLp (fun z => normalPart q z t) 2 μ := by
  have hrep (z : Z) (t : ℝ) : normalPart q z t =
      ∫ r : ℝ, Complex.exp ((↑(σ*(r*t)) : ℂ)*Complex.I) * q (z,r) := by
    unfold normalPart
    rw [Real.fourierInv_eq']
    simp [σ, smul_eq_mul, mul_comm]
  have l1 (t : ℝ) : Integrable (fun z => normalPart q z t) μ := by
    have hK : Integrable (fun p : Z × ℝ =>
        Complex.exp ((↑(σ*(p.2*t)) : ℂ)*Complex.I) * q p)
        (μ.prod (volume : Measure ℝ)) := by
      apply h₁.bdd_mul (c := 1)
      · have hK : Continuous (fun r : ℝ =>
          Complex.exp ((↑(σ*(r*t)) : ℂ)*Complex.I)) := by fun_prop
        exact hK.stronglyMeasurable.aestronglyMeasurable.comp_snd
      · exact Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le
    simpa only [hrep] using hK.integral_prod_left
  refine ⟨l1, ?_⟩
  have hm : StronglyMeasurable (fun x : Z × ℝ => normalPart q x.1 x.2) := by
    simp_rw [hrep]
    let G (x : (Z × ℝ) × ℝ) := Complex.exp ((↑(σ*(x.2*x.1.2)) : ℂ)*Complex.I) * q (x.1.1,x.2)
    have hk : StronglyMeasurable (fun x : ℝ × ℝ =>
        Complex.exp ((↑(σ*(x.2*x.1)) : ℂ)*Complex.I)) :=
      (show Continuous _ by fun_prop).stronglyMeasurable
    have hG : StronglyMeasurable G :=
      (hk.comp_measurable (measurable_fst.snd.prodMk measurable_snd)).mul
      (hq.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
    exact hG.integral_prod_right' (ν := volume)
  have hqSq : Integrable (fun p : Z × ℝ => ‖q p‖^2)
      (μ.prod (volume : Measure ℝ)) :=
    (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  have hrow2 : ∀ᵐ z ∂μ, MemLp (fun r => q (z,r)) 2 (volume : Measure ℝ) := by
    filter_upwards [hqSq.prod_right_ae] with z hz
    exact (memLp_two_iff_integrable_sq_norm
      (hq.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hz
  have hrows : ∀ᵐ z ∂μ, Integrable (fun t => ‖normalPart q z t‖^2) (volume : Measure ℝ) ∧
      (∫ t, ‖normalPart q z t‖^2) = ∫ r, ‖q (z,r)‖^2 := by
    filter_upwards [h₁.prod_right_ae, hrow2] with z h1 h2
    have hB := C182Rank.inverse_memLp_of_L1_L2 h1 h2
    refine ⟨(memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB, ?_⟩
    let v : Lp (α := ℝ) ℂ 2 := h2.toLp _
    unfold normalPart
    rw [← normSq_of_rep (𝓕⁻ v) (C182Rank.unitary_eq_classical_inverse_ae h1 h2),
      ← normSq_of_rep v h2.coeFn_toLp]
    have hv : ‖𝓕⁻ v‖ = ‖v‖ := by
      rw [← Lp.norm_fourier_eq (𝓕⁻ v), fourier_fourierInv_eq]
    rw [hv]
  have hN : Integrable (fun x : Z × ℝ => ‖normalPart q x.1 x.2‖^2)
      (μ.prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff (hm.norm.pow 2).aestronglyMeasurable).mpr
    refine ⟨hrows.mono fun _ h => h.1, ?_⟩
    apply hqSq.integral_prod_left.congr
    filter_upwards [hrows] with z hz
    change (∫ r, ‖q (z,r)‖^2) = ∫ r, ‖‖normalPart q z r‖^2‖
    calc
      _ = ∫ r, ‖normalPart q z r‖^2 := hz.2.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun r =>
        (Real.norm_of_nonneg (sq_nonneg ‖normalPart q z r‖)).symm)
  filter_upwards [hN.prod_left_ae] with t ht
  exact (memLp_two_iff_integrable_sq_norm
    (hm.comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr ht

/-- The exact half-space slice for every arbitrary native whitened mark,
with no partial-Fourier or boundedness assumption beyond native geometry.
The chart's transverse frequency is in cycles, so its spectral pocket is
the preimage of RΩ under (ξ,r) ↦ 2π J⁻¹(ξ,r). The zero result is about this
actual pocket, not its closure. -/
theorem actual_whitened_transverse_halfSpace_slice {d : ℕ}
    (a : TriadExteriorData (d + 2)) (i : a.pockets) (θ t₀ : ℝ)
    (h : a.Mark i) (J : ChartAxis d) :
    let φ := a.angularMarkEquiv i (a.actualWhitenedMark i θ h)
    let P : Set (ChartCart d) :=
      (fun w : ChartCart d => (2*Real.pi) • J.symm (WithLp.toLp 2 w)) ⁻¹' (a.R • a.Ω i.val)
    ∃ F : ChartCart d → ℂ, StronglyMeasurable F ∧
      Integrable F (capMeasure d) ∧ MemLp F 2 (capMeasure d) ∧
      (∀ᵐ p ∂(capMeasure d), p ∉ P → F p = 0) ∧
      (∀ᵐ z ∂(volume : Measure (HalfSpaceTransverse d)),
        (¬ ∃ r : ℝ, ((2*Real.pi)/a.R) • J.symm (WithLp.toLp 2 (z,0)) +
            r • J.symm (WithLp.toLp 2 (0,1)) ∈ a.Ω i.val) →
          ∀ t : ℝ, (𝓕⁻ (fun r : ℝ => F (z,r)) : ℝ → ℂ) t = 0) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi t₀),
        ∃ f : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse d)),
          (⇑f =ᵐ[volume] fun y =>
            a.angularWave i φ (J.symm (WithLp.toLp 2 (y,t)))) ∧
          (⇑(𝓕 f : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse d))) =ᵐ[volume]
            fun z => (𝓕⁻ (fun r : ℝ => F (z,r)) : ℝ → ℂ) t) := by
  dsimp only
  let φ := a.angularMarkEquiv i (a.actualWhitenedMark i θ h)
  let P : Set (ChartCart d) :=
    (fun w : ChartCart d => (2*Real.pi) • J.symm (WithLp.toLp 2 w)) ⁻¹' (a.R • a.Ω i.val)
  let μ := capMeasure d
  let e := (MeasurableEquiv.toLp 2 (ChartCart d)).trans J.symm.toMeasurableEquiv
  have he : MeasurePreserving e μ (volume : Measure (Site (d+2))) :=
    J.symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  let p (z : ChartCart d) := scaledCycleDensity a i φ (e z)
  obtain ⟨h₁, h₂⟩ := scaledCycleDensity_L1_L2 a i φ
  have p1 : Integrable p μ := (he.integrable_comp_emb e.measurableEmbedding).mpr h₁
  have p2 : MemLp p 2 μ := h₂.comp_measurePreserving he
  let F := p2.aestronglyMeasurable.mk p
  have hF : StronglyMeasurable F := p2.aestronglyMeasurable.stronglyMeasurable_mk
  have hp : p =ᵐ[μ] F := p2.aestronglyMeasurable.ae_eq_mk
  have F1 := p1.congr hp
  have F2 := (memLp_congr_ae hp).mp p2
  have hS : ∀ᵐ z ∂μ, z ∉ P → F z = 0 := by
    have hscaled := ((Measure.quasiMeasurePreserving_smul
      (volume : Measure (Site (d+2))) σpos.ne').comp he.quasiMeasurePreserving).ae φ.property
    filter_upwards [hp,hscaled] with z hq hz hout
    change σ • e z ∉ a.R • a.Ω i.val → φ.val (σ • e z) = 0 at hz
    have hin : σ • e z ∉ a.R • a.Ω i.val := hout
    rw [← hq]
    change (Real.sqrt (σ^(d+2)) : ℂ) * φ.val (σ • e z) = 0
    rw [hz hin, mul_zero]
  refine ⟨F,hF,F1,F2,hS,?_,?_⟩
  · have hv := U22V.inverse_normal_vanishes_off_pocket P
        (fun z r => F (z,r)) hS
    filter_upwards [hv] with z hz hline
    refine hz ?_
    rintro ⟨r,hr⟩
    apply hline
    refine ⟨((2*Real.pi)/a.R)*r,?_⟩
    have hf : σ • J.symm (WithLp.toLp 2 (z,r)) ∈ a.R • a.Ω i.val := hr
    have hin := (mem_smul_set_iff_inv_smul_mem₀ a.radius_pos.ne' _ _).mp hf
    have split : WithLp.toLp 2 ((z,r) : ChartCart d) =
        WithLp.toLp 2 (z,0) + r • WithLp.toLp 2 (0,1) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
      apply congrArg (WithLp.toLp 2)
      ext <;> simp
    rw [smul_smul, split, map_add, map_smul, smul_add, smul_smul,
      mul_comm a.R⁻¹ σ] at hin
    simpa only [σ,div_eq_mul_inv] using hin
  have W (y : HalfSpaceTransverse d) (t : ℝ) :
      a.angularWave i φ (J.symm (WithLp.toLp 2 (y,t))) =
        (𝓕⁻ (fun z => normalPart F z t) : HalfSpaceTransverse d → ℂ) y := by
    let u : capChart d := WithLp.toLp 2 (y,t)
    have hqp : ∀ᵐ w : capChart d ∂volume, p w.ofLp = F w.ofLp :=
      (WithLp.volume_preserving_ofLp (HalfSpaceTransverse d) ℝ).quasiMeasurePreserving.ae hp
    have hpc : scaledCycleDensity a i φ ∘ J.symm =ᵐ[volume] F ∘ WithLp.ofLp := by
      filter_upwards [hqp] with w hw
      simpa only [p,e,Function.comp_apply,MeasurableEquiv.trans_apply,
        MeasurableEquiv.toLp_apply,LinearIsometryEquiv.coe_toMeasurableEquiv,WithLp.toLp_ofLp]
        using hw
    calc
      _ = (𝓕⁻ (scaledCycleDensity a i φ) : Site (d+2) → ℂ) (J.symm u) :=
        angularWave_eq_cycle_inverse a i φ _
      _ = (𝓕⁻ (scaledCycleDensity a i φ ∘ J.symm) : capChart d → ℂ) u :=
        (Real.fourierInv_comp_linearIsometry J.symm (scaledCycleDensity a i φ) u).symm
      _ = (𝓕⁻ (F ∘ WithLp.ofLp) : capChart d → ℂ) u :=
        Real.fourierInv_congr_ae hpc u
      _ = C182Rank.cartesianAngular F ((2*Real.pi) • y) ((2*Real.pi)*t) :=
        chart_kernel_eq d F u
      _ = _ := C182Rank.cartesian_inverse_fubini F F1 y t
  obtain ⟨α1, α2⟩ := normalPart_slices (volume : Measure (HalfSpaceTransverse d)) F hF F1 F2
  apply ae_restrict_of_ae
  filter_upwards [α2] with t ht
  let v : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse d)) := ht.toLp _
  refine ⟨𝓕⁻ v, ?_, ?_⟩
  · exact (C182Rank.unitary_eq_classical_inverse_ae (α1 t) ht).trans
      (Eventually.of_forall fun y => (W y t).symm)
  · simpa only [fourier_fourierInv_eq, v, normalPart] using ht.coeFn_toLp

end C182TriadOp
