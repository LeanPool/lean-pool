/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagRank.VisiblePackets
public import LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182Normalized.AffineNative
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original C182 affine packets are lifted back into the actual marked
Fourier space. Only the existing scalar angular chart is read via a one-pocket
index view; no old three-tag covariance or old probability model is used. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap U22P FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp
variable {d m : ℕ} {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}

private def angularJac (R : ℝ) (d : ℕ) : ℝ := Real.sqrt (R^d)

private theorem angularJac_ne {R : ℝ} (hR : 0 < R) (d : ℕ) :
    (angularJac R d : ℂ) ≠ 0 := by
  have h : angularJac R d ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hR d)).ne'
  exact_mod_cast h

private def nativeRawLift (R : ℝ) (f : H2 (volume : Measure (Site d)))
    (p : ProbePoint d S) : ℂ :=
  (angularJac R d : ℂ) * f (R • p.2)

private theorem native_raw_arg_qmp {R : ℝ} (hR : 0 < R) :
    QuasiMeasurePreserving (fun p : ProbePoint d S => R • p.2)
      (probeMeasure S Ω) (volume : Measure (Site d)) :=
  ((Measure.quasiMeasurePreserving_smul volume hR.ne').comp
    (Measure.quasiMeasurePreserving_snd (μ:=(Measure.count : Measure S)) (ν:=volume))).mono_left
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

private theorem native_raw_lift_mem {R : ℝ} (hR : 0 < R)
    (f : H2 (volume : Measure (Site d))) :
    MemLp (nativeRawLift (S:=S) R f) 2 (probeMeasure S Ω) := by
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure (Site d)) hR.ne'
  have h : MemLp (fun p : Site d => f (R • p)) 2 := by
    refine (memLp_two_iff_integrable_sq_norm ((Lp.memLp
        f).aestronglyMeasurable.comp_quasiMeasurePreserving q)).mpr ?_
    exact ((Lp.memLp f).integrable_norm_pow (p:=2) (by decide)).comp_smul hR.ne'
  exact ((h.const_mul (angularJac R d : ℂ)).comp_snd (Measure.count : Measure S)).mono_measure
    Measure.restrict_le_self

private def nativeUnscaledPull {R : ℝ} (hR : 0 < R) :
    H2 (volume : Measure (Site d)) →ₗ[ℂ] H2 (probeMeasure S Ω) where
  toFun f := (native_raw_lift_mem hR f).toLp _
  map_add' f g := by
    apply Lp.ext
    have h := (native_raw_arg_qmp (S:=S) (Ω:=Ω) hR).ae (Lp.coeFn_add f g)
    filter_upwards [(native_raw_lift_mem hR (f+g)).coeFn_toLp,(native_raw_lift_mem hR f).coeFn_toLp,
      (native_raw_lift_mem hR g).coeFn_toLp,h,
      Lp.coeFn_add ((native_raw_lift_mem hR f).toLp _) ((native_raw_lift_mem hR g).toLp _)] with
        p hfg hf hg hz hp
    rw [hp,Pi.add_apply,hfg,hf,hg]
    change (f+g) (R • p.2) = ((f : Site d → ℂ)+(g : Site d → ℂ)) (R • p.2) at hz
    simp only [nativeRawLift,hz,Pi.add_apply,mul_add]
  map_smul' t f := by
    apply Lp.ext
    have h := (native_raw_arg_qmp (S:=S) (Ω:=Ω) hR).ae (Lp.coeFn_smul t f)
    filter_upwards [(native_raw_lift_mem hR (t • f)).coeFn_toLp,
        (native_raw_lift_mem hR f).coeFn_toLp,h,
      Lp.coeFn_smul t ((native_raw_lift_mem hR f).toLp _)] with p htf hf hz hp
    rw [RingHom.id_apply,hp,Pi.smul_apply,htf,hf]
    change (t • f) (R • p.2) = (t • (↑f : Site d → ℂ)) (R • p.2) at hz
    simp only [nativeRawLift,hz,Pi.smul_apply,smul_eq_mul]
    ring

private def nativeAngularMarkLift {R : ℝ} (hR : 0 < R) (i : S) :
    H2 (volume : Measure (Site d)) →ₗ[ℂ] H2 (probeMeasure S Ω) :=
  ((actualTagBlocks S Ω).P i).toLinearMap.comp (nativeUnscaledPull hR)

private theorem native_lift_projection {R : ℝ} (hR : 0 < R) (i : S)
    (φ : H2 (volume : Measure (Site d))) :
    (actualTagBlocks S Ω).P i (nativeAngularMarkLift (Ω:=Ω) hR i
        φ) = nativeAngularMarkLift (Ω:=Ω) hR i φ := by
  have hi : markProj (m:=probeMeasure S Ω) i * markProj i = markProj i := by
    simpa only [ite_true] using (markProj_mul (m:=probeMeasure S Ω) i i)
  exact DFunLike.congr_fun hi (nativeUnscaledPull hR φ)

private theorem same_native_pocketZero {R : ℝ} (hR : 0 < R) (i : S)
    (meas : ∀ j, MeasurableSet (Ω j)) (φ : H2 (volume : Measure (Site d)))
    (supp : ∀ᵐ k ∂volume, k ∉ R • Ω i.val → φ k = 0) :
    pocketZero (nativeAngularMarkLift (Ω:=Ω) hR i φ) i =ᵐ[volume]
      fun p => (angularJac R d : ℂ)*φ (R • p) := by
  let z : H2 (probeMeasure S Ω) := nativeUnscaledPull hR φ
  have rep : ⇑(nativeAngularMarkLift (Ω:=Ω) hR i φ) =ᵐ[probeMeasure S Ω]
      fun p => if p.1=i then nativeRawLift R φ p else 0 := by
    change ⇑(markProj i z) =ᵐ[probeMeasure S Ω] _
    have hZ : ⇑z =ᵐ[probeMeasure S Ω] nativeRawLift R φ :=
      (native_raw_lift_mem hR φ).coeFn_toLp
    filter_upwards [markProj_rep i z,hZ] with p hp hz
    rw [hp,hz]
  have hh := (ae_restrict_iff' (taggedSet_measurable S Ω meas)).mp rep
  have hi := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hh) i
  have hφ := (Measure.quasiMeasurePreserving_smul (volume : Measure (Site d)) hR.ne').ae supp
  filter_upwards [hi,hφ] with p hp hzero
  by_cases h : p∈Ω i.val
  · rw [pocketZero,indicator_of_mem h,hp (show (i,p) ∈ taggedSet S Ω from h)]
    simp [nativeRawLift]
  · have hs : R • p ∉ R • Ω i.val := by
      intro k
      have k' := (mem_smul_set_iff_inv_smul_mem₀ hR.ne' _ _).mp k
      rw [inv_smul_smul₀ hR.ne'] at k'
      exact h k'
    rw [pocketZero,indicator_of_notMem h,hzero hs,mul_zero]

/-- This scalar equality uses the literal marked function, its checked
zero extension, and the physical dilation, not a new scalar field. -/
private theorem same_native_angular_field {R : ℝ} (hR : 0 < R) (i : S)
    (meas : ∀ j, MeasurableSet (Ω j)) (φ : H2 (volume : Measure (Site d)))
    (supp : ∀ᵐ k ∂volume, k ∉ R • Ω i.val → φ k = 0) (x : Site d) :
    actualScalarWave (nativeAngularMarkLift (Ω:=Ω) hR i φ) R i x =
      (Real.sqrt ((2*Real.pi)^d) : ℂ)⁻¹ *
        ∫ k : Site d, Complex.exp ((⟪x,k⟫_ℝ : ℂ)*Complex.I) * φ k := by
  let b := 2*Real.pi
  let c := R/b
  let j := angularJac R d
  let t := Real.sqrt (b^d)
  let F (k : Site d) := Complex.exp ((⟪x,k⟫_ℝ : ℂ)*Complex.I) * φ k
  let G (p : Site d) := Complex.exp ((↑(b*⟪p,c • x⟫_ℝ):ℂ)*Complex.I) * φ (R • p)
  have j2 : ((R^d:ℝ):ℂ) = (j:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg hR.le d)).symm
  have rat : (Real.sqrt (c^d) : ℂ) = (j:ℂ)/(t:ℂ) := by
    have h : Real.sqrt (c^d) = j/t := by
      dsimp [c,j,t,angularJac]
      rw [div_pow,Real.sqrt_div (pow_nonneg hR.le d)]
    exact_mod_cast h
  have ja : (∫ k, F k) = R^d • ∫ p, F (R • p) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site d))
      (fun p : Site d => F (R • p)) hR.le
    simpa only [smul_inv_smul₀ hR.ne',finrank_euclideanSpace_fin] using h
  have ph (p : Site d) : ⟪x,R • p⟫_ℝ = b*⟪p,c • x⟫_ℝ := by
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm p x]
    dsimp [c,b]
    field_simp [Real.pi_ne_zero]
  have fg : (fun p => F (R • p)) = G := by funext p; simp only [F,G,ph]
  have ae := same_native_pocketZero hR i meas φ supp
  rw [actual_scalar_scaled _ hR i x,Real.fourierInv_eq']
  change (Real.sqrt (c^d) : ℂ) *
    (∫ p, Complex.exp ((↑(b*⟪p,c • x⟫_ℝ):ℂ)*Complex.I) *
      pocketZero (nativeAngularMarkLift (Ω:=Ω) hR i φ) i p) =
        (t:ℂ)⁻¹ * ∫ k, F k
  have ega :
      (fun p => Complex.exp ((↑(b*⟪p,c • x⟫_ℝ):ℂ)*Complex.I) *
        pocketZero (nativeAngularMarkLift (Ω:=Ω) hR i φ) i p) =ᵐ[volume] fun p => (j:ℂ) * G p := by
    filter_upwards [ae] with p hp
    rw [hp]
    dsimp only [G,j]
    ring
  rw [integral_congr_ae ega,integral_const_mul,rat,ja,fg,RCLike.real_smul_eq_coe_mul]
  change (j:ℂ)/(t:ℂ)*((j:ℂ)*∫ p,G p) = (t:ℂ)⁻¹*(((R^d:ℝ):ℂ)*∫ p,G p)
  rw [j2]
  ring

/-- The retained scalar chart is indexed by one real pocket; the two unused
indices are empty. Only its scalar angular/exterior APIs are used, never its
phase tags, marked covariance, normalized Gram, or observation probability. -/
private def scalarChartView {D : ℕ} (Ω A : Set (Site (D + 2)))
    (meas : MeasurableSet Ω) (bound : Bornology.IsBounded Ω)
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) : TriadExteriorData (D+2) where
  pockets := {0}
  Ω := fun i => if i=0 then Ω else ∅
  A := A
  measurablePockets i := by by_cases h : i=0 <;> simp [h,meas]
  boundedPockets i := by by_cases h : i=0 <;> simp [h,bound]
  disjointPockets := by
    intro i j hij
    by_cases hi : i=0
    · have hj : j≠0 := fun h => hij (hi.trans h.symm)
      simp [hi,hj]
    · simp [hi]
  finiteAperture := hA
  measurableAperture := ma
  boundedAperture := ab
  R := R
  radius_pos := hR
  dimension_pos := by omega

/-- The inverse carrier lift of an exact native pocket-sector wave is a
complex-linear map into the original full physical marked space, supported
on that mark. All packets use the same norm-preserving exterior coordinate
and carrier-phase transport. No onto or spectral assumption. -/
theorem actual_native_affine_mark_inverse_lift {D : ℕ}
    (S : Finset (Fin m)) (hS : S.Nonempty) (Ω : Fin m → Set (Site (D + 2)))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (Site (D + 2))) (hA : volume A ≠ ⊤) (ma : MeasurableSet A)
    (ab : Bornology.IsBounded A) (R : ℝ) (hR : 0 < R)
    (J : ChartAxis D) (x₀ k₀ : Site (D + 2)) :
    ∃ (U : exteriorL2 (volume : Measure (C182Rank.TensorSpace (D+1)))
        (nativeAffineExterior A J x₀) →ₗᵢ[ℂ] H2 (volume.restrict Aᶜ))
      (Q : ∀ i : S, pocketSector D (nativeAffinePocket (Ω i.val) R J k₀) →ₗ[ℂ]
        H2 (probeMeasure S Ω)),
      ∀ i f, (actualTagBlocks S Ω).P i (Q i f) = Q i f ∧
        (fun x => actualScalarWave (Q i f) R i x) =ᵐ[volume.restrict Aᶜ]
          U (exteriorRestriction D (nativeAffinePocket (Ω i.val) R J k₀)
            (nativeAffineExterior A J x₀) f) := by
  classical
  let i₀ : S := ⟨hS.choose,hS.choose_spec⟩
  let a (i : S) := scalarChartView (Ω i.val) A (meas i.val) (bound i.val) hA ma ab R hR
  let j (i : S) : (a i).pockets := ⟨0,by change 0 ∈ ({0} : Finset (Fin 3)); simp⟩
  have selected (i : S) : (a i).Ω (j i).val = Ω i.val := by
    change (if (0:Fin 3)=0 then Ω i.val else ∅) = Ω i.val
    exact ite_eq_left rfl
  have same (i : S) : nativeAffinePocket (Ω i.val) R J k₀ = (a i).affinePocket (j i) J k₀ := by
    unfold nativeAffinePocket TriadExteriorData.affinePocket
    rw [selected i]; rfl
  let C (i : S) := LinearEquiv.ofEq _ _ (congrArg (pocketSector D) (same i))
  let lift (i : S) := (angularLiftLinear (a i) (j i) J x₀ k₀).comp (C i).toLinearMap
  let Q (i : S) := (nativeAngularMarkLift (S:=S) (Ω:=Ω) hR i).comp
    (((a i).AngularMark (j i)).subtype.comp (lift i))
  let a₀ := a i₀
  let U : exteriorL2 (volume : Measure (C182Rank.TensorSpace (D+1)))
      (nativeAffineExterior A J x₀) →ₗᵢ[ℂ] H2 (volume.restrict Aᶜ) :=
    (exteriorCarrierIso a₀ x₀ k₀).comp (chartExteriorPull a₀ J x₀)
  refine ⟨U,Q,fun i f => ⟨native_lift_projection hR i (lift i f).val,?_⟩⟩
  let f' := C i f
  let φ := lift i f
  let G := exteriorRestriction D (nativeAffinePocket (Ω i.val) R J k₀)
    (nativeAffineExterior A J x₀) f
  have hSupp : ∀ᵐ k ∂volume, k ∉ R • Ω i.val → φ.val k=0 := by
    have hφ : ∀ᵐ k ∂volume, k ∉ (a i).R • (a i).Ω (j i).val → φ.val k=0 := φ.property
    rwa [selected i] at hφ
  have scalar : ⇑((a i).angularOutside (j i) φ) =ᵐ[volume.restrict Aᶜ]
      fun x => actualScalarWave (Q i f) R i x :=
    ((a i).angularOutside_rep (j i) φ).trans
      (Eventually.of_forall fun x => by
        rw [TriadExteriorData.angularWave_apply]
        exact (same_native_angular_field hR i meas φ.val hSupp x).symm)
  obtain ⟨ψ,hψ,hread⟩ := actual_affine_angular_restriction (a i) (j i) J x₀ k₀ f'
  have eq : ψ = φ := by
    apply Subtype.ext
    exact Lp.ext (hψ.trans (angularLift_rep (a i) (j i) J x₀ k₀ f').symm)
  rw [eq] at hread
  have vCoe : f'.val = f.val := rfl
  have vExt : exteriorRestriction D ((a i).affinePocket (j i) J k₀)
      ((a i).affineExterior J x₀) f' = G := by
    change U22P.restrictL2 (capMeasure D) (nativeAffineExterior A J x₀) f'.val = _
    rw [vCoe]; rfl
  rw [vExt] at hread
  have readU : ⇑(U G) =ᵐ[volume.restrict Aᶜ]
      fun x => analyticalCarrier x₀ k₀ x * G ((J (x-x₀)).ofLp) := by
    let raw := chartExteriorPull a₀ J x₀ G
    have hp := Lp.coeFn_compMeasurePreserving G (pose_mp_restrict a₀ J x₀)
    have he := exteriorCarrier_rep a₀ x₀ k₀ raw
    filter_upwards [he,hp] with x hx h
    change raw x = G (pose J x₀ x) at h
    change exteriorCarrier a₀ x₀ k₀ raw x = _
    rw [hx,h,pose_def]
  exact scalar.symm.trans (hread.trans readU.symm)

end C182FiniteTag
