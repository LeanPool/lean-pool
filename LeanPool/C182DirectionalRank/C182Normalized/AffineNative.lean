/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Normalized.AngularMark
public import LeanPool.C182DirectionalRank.U22P.PocketOrthogonality
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # Affine Native -/

public section
noncomputable section
open MeasureTheory Set Filter Function U22P FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace C182TriadOp
/-- Cartesian coordinates for the transverse directions and the chosen axis. -/
abbrev ChartCart (d : ℕ) := C182Rank.TensorSpace (d+1) × ℝ
/-- A real linear isometry from the detector coordinates to the cap chart. -/
abbrev ChartAxis (d : ℕ) := Site (d+2) ≃ₗᵢ[ℝ] capChart d

variable {d : ℕ} (a : TriadExteriorData (d + 2)) (i : a.pockets)
  (J : ChartAxis d) (x₀ k₀ : Site (d + 2))

/-- The cycle-frequency realization of the actual angular pocket. -/
def TriadExteriorData.affinePocket : Set (ChartCart d) :=
  (fun z : ChartCart d => k₀ + (2*Real.pi) • J.symm (WithLp.toLp 2 z)) ⁻¹'
    (a.R • a.Ω i.val)

/-- The image of the actual aperture complement in the displaced spatial chart. -/
def TriadExteriorData.affineExterior : Set (ChartCart d) :=
  (fun x : Site (d+2) => (J (x-x₀)).ofLp) '' a.Aᶜ

private def pose : Site (d+2) ≃ᵐ ChartCart d :=
  ((MeasurableEquiv.addRight (-x₀)).trans J.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (ChartCart d)).symm

private theorem pose_def (x : Site (d + 2)) :
    pose J x₀ x = (J (x-x₀)).ofLp := by rfl

private theorem pose_mp : MeasurePreserving (pose J x₀)
    (volume : Measure (Site (d+2))) (capMeasure d) :=
  (WithLp.volume_preserving_ofLp _ _).comp
    (J.measurePreserving.comp (measurePreserving_add_right volume (-x₀)))

private theorem pose_mp_restrict :
    MeasurePreserving (pose J x₀) (volume.restrict a.Aᶜ)
      ((capMeasure d).restrict (a.affineExterior J x₀)) :=
  (pose_mp J x₀).restrict_image_emb (pose J x₀).measurableEmbedding a.Aᶜ

private def β : ℝ := 2*Real.pi
private theorem βpos : 0 < β := by unfold β; positivity

private def analyticalCarrier (x : Site (d + 2)) :=
  Complex.exp ((⟪k₀,x-x₀⟫_ℝ : ℂ) * Complex.I)

private theorem norm_carrier (x : Site (d + 2)) : ‖analyticalCarrier x₀ k₀ x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem measurable_carrier : Continuous (analyticalCarrier x₀ k₀) := by
  unfold analyticalCarrier
  fun_prop

private def angularToChart (k : Site (d + 2)) : capChart d := β⁻¹ • J (k-k₀)
private def chartToAngular (z : capChart d) : Site (d+2) := k₀+β • J.symm z

private theorem angular_chart_inverse (z : capChart d) :
    angularToChart J k₀ (chartToAngular J k₀ z) = z := by
  simp [angularToChart, chartToAngular, inv_smul_smul₀ βpos.ne']

private theorem chart_angular_inverse (k : Site (d + 2)) :
    chartToAngular J k₀ (angularToChart J k₀ k) = k := by
  simp [chartToAngular, angularToChart, smul_inv_smul₀ βpos.ne', sub_eq_add_neg]

private theorem qmp_toChart : QuasiMeasurePreserving (angularToChart J k₀)
    (volume : Measure (Site (d+2))) (volume : Measure (capChart d)) :=
  (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero βpos.ne')).comp
    (J.measurePreserving.comp (measurePreserving_add_right volume (-k₀))).quasiMeasurePreserving

private theorem qmp_toAngular : QuasiMeasurePreserving (chartToAngular J k₀)
    (volume : Measure (capChart d)) (volume : Measure (Site (d+2))) :=
  (measurePreserving_add_left volume k₀).quasiMeasurePreserving.comp
    ((Measure.quasiMeasurePreserving_smul volume βpos.ne').comp
        J.symm.measurePreserving.quasiMeasurePreserving)

private theorem pocket_meas : MeasurableSet (a.affinePocket i J k₀) := by
  have h := a.measurablePockets i.val
  have hK : MeasurableSet (a.R • a.Ω i.val) := by
    have hEq : a.R • a.Ω i.val = (fun k : Site (d+2) => a.R⁻¹ • k) ⁻¹' a.Ω i.val := by
      ext k; exact mem_smul_set_iff_inv_smul_mem₀ a.radius_pos.ne' _ _
    rw [hEq]
    exact h.preimage (show Continuous (fun k : Site (d+2) => a.R⁻¹ • k) by fun_prop).measurable
  apply hK.preimage
  exact (show Continuous (fun z : ChartCart d =>
      k₀ + (2*Real.pi) • J.symm (WithLp.toLp 2 z)) from
    (continuous_const (y:=k₀)).add
      ((J.symm.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)).const_smul
          (2*Real.pi))).measurable

private theorem support_chart (f : pocketSector d (a.affinePocket i J k₀)) :
    ∀ᵐ z : capChart d ∂volume, chartToAngular J k₀ z ∉ a.R • a.Ω i.val →
      (chartFourier d f.val) z=0 :=
  (in_sector_iff (pocket_meas a i J k₀) f.val).mp f.property

private theorem chart_spectrum_integrable (f : pocketSector d (a.affinePocket i J k₀)) :
    Integrable (chartFourier d f.val : capChart d → ℂ) := by
  let K := (chartToAngular J k₀) ⁻¹' (a.R • a.Ω i.val)
  have hK : MeasurableSet K := by
    change MeasurableSet (WithLp.ofLp ⁻¹' a.affinePocket i J k₀)
    exact (pocket_meas a i J k₀).preimage (WithLp.volume_preserving_ofLp _ _).measurable
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Site (d+2))).mp
    ((a.boundedPockets i.val).smul₀ a.R)
  have sub : K ⊆ Metric.closedBall 0 ((M+‖k₀‖)/β) := by
    intro z hz
    have h1 : ‖chartToAngular J k₀ z‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hz
    have e : chartToAngular J k₀ z-k₀ = β • J.symm z := by simp [chartToAngular]
    have le := norm_sub_le (chartToAngular J k₀ z) k₀
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos βpos,J.symm.norm_map] at le
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ βpos,mul_comm]
    linarith
  let _ : IsFiniteMeasure ((volume : Measure (capChart d)).restrict K) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono sub).trans_lt measure_closedBall_lt_top))
  let F := chartFourier d f.val
  have h1 := ((Lp.memLp F).restrict K).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have h2 : Integrable (K.indicator (F : capChart d → ℂ)) := (integrable_indicator_iff hK).mpr h1
  apply h2.congr
  filter_upwards [support_chart a i J k₀ f] with z hz
  by_cases h : z∈K
  · exact indicator_of_mem h _
  · exact (indicator_of_notMem h _).trans (hz h).symm

private def rawAngular (f : pocketSector d (a.affinePocket i J k₀)) (k : Site (d + 2)) : ℂ :=
  (Real.sqrt (β^(d+2)) : ℂ)⁻¹ * Complex.exp ((↑(-⟪k,x₀⟫_ℝ) : ℂ)*Complex.I) *
    (chartFourier d f.val) (angularToChart J k₀ k)

private theorem rawAngular_mem (f : pocketSector d (a.affinePocket i J k₀)) :
    MemLp (rawAngular a i J x₀ k₀ f) 2 := by
  let F := chartFourier d f.val
  -- Dilate the spatial argument of the pulled-back chart spectrum before applying translation.
  have hJ : MemLp (fun k : Site (d+2) => F (J k)) 2 :=
    (Lp.memLp F).comp_measurePreserving J.measurePreserving
  have hd : MemLp (fun k : Site (d+2) => F (J (β⁻¹ • k))) 2 :=
    (memLp_two_iff_integrable_sq_norm
      (hJ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero βpos.ne')))).mpr
      ((hJ.integrable_norm_pow (p:=2) (by decide)).comp_smul (inv_ne_zero βpos.ne'))
  have hz : MemLp (fun k : Site (d+2) => F (angularToChart J k₀ k)) 2 := by
    have e : (fun k : Site (d+2) => F (angularToChart J k₀ k)) =
        ((fun k : Site (d+2) => F (J (β⁻¹ • k))) ∘ fun x => x + -k₀) := by
      funext k
      simp [angularToChart,sub_eq_add_neg,map_smul]
    rw [e]
    exact hd.comp_measurePreserving (measurePreserving_add_right volume (-k₀))
  let phase := fun k : Site (d+2) => Complex.exp ((↑(-⟪k,x₀⟫_ℝ) : ℂ)*Complex.I)
  have hc : Continuous phase := by dsimp [phase]; fun_prop
  have hm : MemLp (fun k : Site (d+2) => phase k * F (angularToChart J k₀ k)) 2 := by
    apply hz.congr_norm (hc.aestronglyMeasurable.mul hz.aestronglyMeasurable)
    filter_upwards with k
    change ‖F (angularToChart J k₀ k)‖ = ‖phase k * F (angularToChart J k₀ k)‖
    rw [norm_mul,show ‖phase k‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  unfold rawAngular
  simp_rw [mul_assoc]
  exact hm.const_mul ((Real.sqrt (β^(d+2)) : ℂ)⁻¹)

private def angularLift (f : pocketSector d (a.affinePocket i J k₀)) : a.AngularMark i := by
  refine ⟨(rawAngular_mem a i J x₀ k₀ f).toLp _,?_⟩
  change ∀ᵐ k ∂volume, k∉a.R • a.Ω i.val →
    ((rawAngular_mem a i J x₀ k₀ f).toLp _) k=0
  have hs := (qmp_toChart J k₀).ae (support_chart a i J k₀ f)
  filter_upwards [(rawAngular_mem a i J x₀ k₀ f).coeFn_toLp,hs] with k hk h hn
  rw [hk,rawAngular,h (by rwa [chart_angular_inverse]),mul_zero]

private theorem angularLift_rep (f : pocketSector d (a.affinePocket i J k₀)) :
    ⇑(angularLift a i J x₀ k₀ f).val =ᵐ[volume] rawAngular a i J x₀ k₀ f :=
  (rawAngular_mem a i J x₀ k₀ f).coeFn_toLp

private theorem jacobian (G : Site (d + 2) → ℂ) :
    (∫ k, G k) = β^(d+2) • ∫ z : capChart d, G (chartToAngular J k₀ z) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site (d+2)))
    (fun p : Site (d+2) => G (k₀+β • p)) βpos.le
  simp only [smul_inv_smul₀ βpos.ne',finrank_euclideanSpace_fin] at h
  rw [integral_add_left_eq_self] at h
  have j := J.symm.measurePreserving.integral_comp' (f:=J.symm.toMeasurableEquiv)
    (fun p : Site (d+2) => G (k₀+β • p))
  rw [h]
  exact congrArg (β^(d+2) • ·) j.symm

private theorem wave_affine_pointwise (f : pocketSector d (a.affinePocket i J k₀))
    (x : Site (d + 2)) :
    a.angularWave i (angularLift a i J x₀ k₀ f) x =
      analyticalCarrier x₀ k₀ x *
        (𝓕⁻ (chartFourier d f.val : capChart d → ℂ)) (J (x-x₀)) := by
  let F := chartFourier d f.val
  let q := Real.sqrt (β^(d+2))
  have qpos : 0 < q := Real.sqrt_pos.2 (pow_pos βpos _)
  have qc : (q:ℂ) ≠ 0 := by exact_mod_cast qpos.ne'
  have q2 : ((β^(d+2) : ℝ) : ℂ) = (q:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg βpos.le (d+2))).symm
  rw [a.angularWave_apply,Real.fourierInv_eq']
  change (q:ℂ)⁻¹ * (∫ k : Site (d+2),
      Complex.exp ((⟪x,k⟫_ℝ : ℂ)*Complex.I) * (angularLift a i J x₀ k₀ f).val k) =
    analyticalCarrier x₀ k₀ x * ∫ z : capChart d,
      Complex.exp ((↑(β*⟪z,J (x-x₀)⟫_ℝ) : ℂ)*Complex.I) * F z
  rw [jacobian J k₀]
  have he := (qmp_toAngular J k₀).ae (angularLift_rep a i J x₀ k₀ f)
  have e : (fun z => Complex.exp ((⟪x,chartToAngular J k₀ z⟫_ℝ : ℂ)*Complex.I) *
        (angularLift a i J x₀ k₀ f).val (chartToAngular J k₀ z)) =ᵐ[volume]
      (fun z : capChart d => (q:ℂ)⁻¹ * analyticalCarrier x₀ k₀ x *
         (Complex.exp ((↑(β*⟪z,J (x-x₀)⟫_ℝ) : ℂ)*Complex.I) * F z)) := by
    filter_upwards [he] with z hz
    change (angularLift a i J x₀ k₀ f).val (chartToAngular J k₀ z) =
      rawAngular a i J x₀ k₀ f (chartToAngular J k₀ z) at hz
    rw [hz]
    simp only [rawAngular,angular_chart_inverse]
    have ph : ⟪x,chartToAngular J k₀ z⟫_ℝ-⟪chartToAngular J k₀ z,x₀⟫_ℝ =
        ⟪k₀,x-x₀⟫_ℝ+β*⟪z,J (x-x₀)⟫_ℝ := by
      rw [real_inner_comm (chartToAngular J k₀ z) x,←inner_sub_right]
      unfold chartToAngular
      rw [inner_add_left,real_inner_smul_left,← J.inner_map_map (J.symm z) (x-x₀),
        LinearIsometryEquiv.apply_symm_apply]
    have ec : Complex.exp ((⟪x,chartToAngular J k₀ z⟫_ℝ : ℂ)*Complex.I) *
        Complex.exp ((↑(-⟪chartToAngular J k₀ z,x₀⟫_ℝ) : ℂ)*Complex.I) =
      analyticalCarrier x₀ k₀ x *
        Complex.exp ((↑(β*⟪z,J (x-x₀)⟫_ℝ) : ℂ)*Complex.I) := by
      unfold analyticalCarrier
      rw [←Complex.exp_add,←Complex.exp_add,←add_mul,←add_mul,←Complex.ofReal_add,
        ←Complex.ofReal_add,←sub_eq_add_neg,ph]
    calc
      _ = (q:ℂ)⁻¹ * ((Complex.exp ((⟪x,chartToAngular J k₀ z⟫_ℝ : ℂ)*Complex.I) *
           Complex.exp ((↑(-⟪chartToAngular J k₀ z,x₀⟫_ℝ) : ℂ)*Complex.I)) * F z) := by ring
      _ = _ := by rw [ec]; ring
  rw [integral_congr_ae e,integral_const_mul,RCLike.real_smul_eq_coe_mul]
  change (q:ℂ)⁻¹ * (((β^(d+2):ℝ):ℂ) * _) = _
  rw [q2]
  field_simp [qc]
  simp only [mul_comm Complex.I]

/-- Positive-phase readback on the literal restricted physical exterior. -/
theorem actual_affine_angular_restriction (f : pocketSector d (a.affinePocket i J k₀)) :
    ∃ φ : a.AngularMark i,
      (⇑φ.val =ᵐ[volume] fun k =>
        (Real.sqrt ((2*Real.pi)^(d+2)) : ℂ)⁻¹ * Complex.exp ((↑(-⟪k,x₀⟫_ℝ) : ℂ)*Complex.I) *
          chartFourier d f.val ((2*Real.pi)⁻¹ • J (k-k₀))) ∧
      (⇑(a.angularOutside i φ) =ᵐ[volume.restrict a.Aᶜ] fun x =>
        Complex.exp ((⟪k₀,x-x₀⟫_ℝ : ℂ)*Complex.I) *
          exteriorRestriction d (a.affinePocket i J k₀) (a.affineExterior J x₀) f ((J
              (x-x₀)).ofLp)) := by
  let φ := angularLift a i J x₀ k₀ f
  refine ⟨φ, angularLift_rep a i J x₀ k₀ f,?_⟩
  let F := chartFourier d f.val
  have h2 := Lp.memLp F
  have h1 := chart_spectrum_integrable a i J k₀ f
  have hf := C182Rank.unitary_eq_classical_inverse_ae h1 h2
  rw [Lp.toLp_coeFn] at hf
  change (𝓕⁻ (𝓕 (chartPhysical d f.val) : chartHilbert d) : chartHilbert d) =ᵐ[volume]
    (𝓕⁻ (F : capChart d → ℂ)) at hf
  rw [fourierInv_fourier_eq] at hf
  have hJ := (J.measurePreserving.comp (measurePreserving_add_right volume
      (-x₀))).quasiMeasurePreserving
  have p1 := ae_restrict_of_ae (μ:=volume) (s:=a.Aᶜ) (hJ.ae hf.symm)
  have hc := Lp.coeFn_compMeasurePreserving f.val (WithLp.volume_preserving_ofLp
    (C182Rank.TensorSpace (d+1)) ℝ)
  have p2 := ae_restrict_of_ae (μ:=volume) (s:=a.Aᶜ) (hJ.ae hc)
  have hr := restrictL2_rep (capMeasure d) (a.affineExterior J x₀) f.val
  have p3 := (pose_mp_restrict a J x₀).quasiMeasurePreserving.ae hr
  filter_upwards [a.angularOutside_rep i φ,p1,p2,p3] with x ho hI hP hR
  rw [ho,wave_affine_pointwise a i J x₀ k₀ f x]
  change (𝓕⁻ (F : capChart d → ℂ)) (J (x-x₀)) = chartPhysical d f.val (J (x-x₀)) at hI
  change chartPhysical d f.val (J (x-x₀)) = f.val ((J (x-x₀)).ofLp) at hP
  change exteriorRestriction d (a.affinePocket i J k₀) (a.affineExterior J x₀) f
    (pose J x₀ x) = f.val (pose J x₀ x) at hR
  rw [pose_def] at hR
  rw [hI,hP,←hR]
  rfl

private def angularLiftLinear :
    pocketSector d (a.affinePocket i J k₀) →ₗ[ℂ] a.AngularMark i where
  toFun := angularLift a i J x₀ k₀
  map_add' := by
    intro f g
    apply Subtype.ext
    apply Lp.ext
    let F := chartFourier d f.val
    let G := chartFourier d g.val
    have hfg : chartFourier d (f+g).val = F+G :=
      (chartFourier d).map_add f.val g.val
    have h := (qmp_toChart J k₀).ae (Lp.coeFn_add F G)
    filter_upwards [angularLift_rep a i J x₀ k₀ (f+g), angularLift_rep a i J x₀ k₀ f,
      angularLift_rep a i J x₀ k₀ g, h, Lp.coeFn_add (angularLift a i J x₀ k₀ f).val
        (angularLift a i J x₀ k₀ g).val] with k hf' hf hg h ha
    change (angularLift a i J x₀ k₀ (f+g)).val k =
      ((angularLift a i J x₀ k₀ f).val + (angularLift a i J x₀ k₀ g).val) k
    rw [hf',ha,Pi.add_apply,hf,hg]
    unfold rawAngular
    change (F+G) (angularToChart J k₀ k) = _ at h
    rw [hfg,h,Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    apply Subtype.ext
    apply Lp.ext
    let F := chartFourier d f.val
    have hcf : chartFourier d (c • f).val = c • F :=
      (chartFourier d).map_smul c f.val
    have h := (qmp_toChart J k₀).ae (Lp.coeFn_smul c F)
    filter_upwards [angularLift_rep a i J x₀ k₀ (c • f), angularLift_rep a i J x₀ k₀ f,
      h, Lp.coeFn_smul c (angularLift a i J x₀ k₀ f).val] with k hc hf h hs
    change (angularLift a i J x₀ k₀ (c • f)).val k =
      (c • (angularLift a i J x₀ k₀ f).val) k
    rw [hc,hs,Pi.smul_apply,hf]
    unfold rawAngular
    change (c • F) (angularToChart J k₀ k) = _ at h
    rw [hcf,h,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

private def chartExteriorPull :
    exteriorL2 (volume : Measure (C182Rank.TensorSpace (d+1))) (a.affineExterior J x₀)
      →ₗᵢ[ℂ] H2 (volume.restrict a.Aᶜ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (pose J x₀) (pose_mp_restrict a J x₀)

private theorem exteriorCarrier_mem (g : H2 (volume.restrict a.Aᶜ)) :
    MemLp (fun x => analyticalCarrier x₀ k₀ x * g x) 2 (volume.restrict a.Aᶜ) := by
  have h := Lp.memLp g
  refine h.congr_norm ((measurable_carrier x₀ k₀).aestronglyMeasurable.mul
      h.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_carrier,one_mul]

private def exteriorCarrier (g : H2 (volume.restrict a.Aᶜ)) : H2 (volume.restrict a.Aᶜ) :=
  (exteriorCarrier_mem a x₀ k₀ g).toLp _

private theorem exteriorCarrier_rep (g : H2 (volume.restrict a.Aᶜ)) :
    ⇑(exteriorCarrier a x₀ k₀ g) =ᵐ[volume.restrict a.Aᶜ]
      fun x => analyticalCarrier x₀ k₀ x * g x :=
  (exteriorCarrier_mem a x₀ k₀ g).coeFn_toLp

private def exteriorCarrierIso : H2 (volume.restrict a.Aᶜ) →ₗᵢ[ℂ] H2 (volume.restrict a.Aᶜ) where
  toFun := exteriorCarrier a x₀ k₀
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [exteriorCarrier_rep a x₀ k₀ (f+g), exteriorCarrier_rep a x₀ k₀ f,
      exteriorCarrier_rep a x₀ k₀ g, Lp.coeFn_add f g, Lp.coeFn_add
        (exteriorCarrier a x₀ k₀ f) (exteriorCarrier a x₀ k₀ g)] with x hfg hf hg ha hh
    rw [hfg,ha,hh,Pi.add_apply,Pi.add_apply,hf,hg,mul_add]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [exteriorCarrier_rep a x₀ k₀ (c • f), exteriorCarrier_rep a x₀ k₀ f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (exteriorCarrier a x₀ k₀ f)] with x hcf hf hs hh
    rw [RingHom.id_apply,hcf,hs,hh,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' := by
    intro f
    change ‖exteriorCarrier a x₀ k₀ f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [U22P.normSq_of_rep _ (exteriorCarrier_rep a x₀ k₀ f),
      U22P.normSq_of_rep f (EventuallyEq.rfl : (f : Site (d+2) → ℂ) =ᵐ[volume.restrict a.Aᶜ] f)]
    simp_rw [norm_mul,norm_carrier,one_mul]

/-- The *same* native restricted exterior isometry can be used on the common chart
target and every pocket packet. The spectral lift is complex-linear, not choice
of unrelated pointwise representatives. -/
theorem actual_affine_angular_transport :
    ∃ (U : exteriorL2 (volume : Measure (C182Rank.TensorSpace (d+1))) (a.affineExterior J x₀)
        →ₗᵢ[ℂ] H2 (volume.restrict a.Aᶜ))
      (Q : ∀ i : a.pockets, pocketSector d (a.affinePocket i J k₀) →ₗ[ℂ] a.AngularMark i),
      ∀ i f, a.angularOutside i (Q i f) =
        U (exteriorRestriction d (a.affinePocket i J k₀) (a.affineExterior J x₀) f) := by
  refine ⟨(exteriorCarrierIso a x₀ k₀).comp (chartExteriorPull a J x₀),
    fun i => angularLiftLinear a i J x₀ k₀,?_⟩
  intro i f
  let g := exteriorRestriction d (a.affinePocket i J k₀) (a.affineExterior J x₀) f
  obtain ⟨φ,hφ,h⟩ := actual_affine_angular_restriction a i J x₀ k₀ f
  have e : φ = angularLift a i J x₀ k₀ f :=
    Subtype.ext (Lp.ext (hφ.trans (angularLift_rep a i J x₀ k₀ f).symm))
  rw [e] at h
  change a.angularOutside i (angularLift a i J x₀ k₀ f) =
    exteriorCarrier a x₀ k₀ (chartExteriorPull a J x₀ g)
  apply Lp.ext
  have hp := Lp.coeFn_compMeasurePreserving g (pose_mp_restrict a J x₀)
  filter_upwards [h,exteriorCarrier_rep a x₀ k₀ (chartExteriorPull a J x₀ g),hp] with x hx hy hz
  change chartExteriorPull a J x₀ g x = g (pose J x₀ x) at hz
  rw [hx,hy,hz,pose_def]
  rfl

-- Unreplayed fixed-round geometry, keeping the modeled Fourier/operator types unchanged.
section FixedRound
open Module
open scoped InnerProductSpace

private theorem round_axis (u : Site (d + 2)) (hu : ‖u‖ = 1) :
    ∃ J : ChartAxis d, J u = WithLp.toLp 2 (0,1) := by
  let K : Submodule ℝ (Site (d+2)) := ℝ ∙ u
  have un : u ≠ 0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  let _ : Fact (finrank ℝ (Site (d+2)) = (d+1)+1) := ⟨finrank_euclideanSpace_fin⟩
  let l : ℝ →ₗᵢ[ℝ] K :=
    { toLinearMap := (LinearIsometry.toSpanSingleton ℝ (Site (d+2)) hu).toLinearMap.codRestrict K
        (fun r => K.smul_mem r (Submodule.mem_span_singleton_self u))
      norm_map' := fun r => (LinearIsometry.toSpanSingleton ℝ (Site (d+2)) hu).norm_map r }
  have sl : Function.Surjective l := by
    intro x
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨r, Subtype.ext hr⟩
  let L := LinearIsometryEquiv.ofSurjective l sl
  let T := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) (d+1) un).repr
  let J := K.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ K Kᗮ).trans
      (LinearIsometryEquiv.withLpProdCongr 2 T L.symm))
  refine ⟨J,?_⟩
  have hp : K.orthogonalProjectionOnto u = L 1 := by
    apply Subtype.ext
    change K.starProjection u = (1:ℝ) • u
    rw [Submodule.starProjection_unit_singleton ℝ hu]
    simp [hu]
  have hz : Kᗮ.orthogonalProjectionOnto u=0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜:=ℝ) u
  simp [J,Submodule.orthogonalDecomposition_apply,hp,hz]

end FixedRound

end C182TriadOp
