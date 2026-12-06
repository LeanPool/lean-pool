/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTagTangent.NativeSlice
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import LeanPool.C182DirectionalRank.C182LargeR.Floor
import LeanPool.C182DirectionalRank.U22E.FourierAnnulus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual arbitrary-mark scalar waves in the tangent theorem satisfy
the printed inverse-cube collar, relative to their own exterior mass. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function FourierTransform Metric
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp C182LargeR C182Rank
variable {D m k : ℕ} {S : Finset (Fin m)} {Ω : Fin m → Set (Site D)}

private theorem scalar_exterior_scaled (A : Set (Site D)) (f : H2 (probeMeasure S Ω))
    {R : ℝ} (hR : 0 < R) (i : S) :
    (∫ x in Aᶜ, ‖actualScalarWave f R i x‖^2) =
      ∫ x in ((R/(2*Real.pi)) • A)ᶜ, ‖(𝓕⁻ (pocketZero f i) : Site D → ℂ) x‖^2 := by
  let a := R/(2*Real.pi)
  have a0 : 0 < a := div_pos hR (by positivity)
  let G (x : Site D) := ‖(𝓕⁻ (pocketZero f i) : Site D → ℂ) x‖^2
  have h (x : Site D) : ‖actualScalarWave f R i x‖^2 = (a^D) * G (a • x) := by
    rw [actual_scalar_scaled f hR i x,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg a0.le _)]
  have cm : a • Aᶜ = (a • A)ᶜ := by
    ext z
    simp only [mem_smul_set_iff_inv_smul_mem₀ a0.ne',mem_compl_iff]
  change _ = ∫ x in (a • A)ᶜ, G x
  simp_rw [h]
  rw [integral_const_mul,Measure.setIntegral_comp_smul_of_pos _ _ _ a0,
    finrank_euclideanSpace_fin,smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ a0.ne'),one_mul,cm]

private theorem native_scalar_band_and_relative {a M R : ℝ} (hd : 0 < D) (ha : 0 < a)
    (hM : 1 ≤ M) (hR : 1 ≤ R) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (hP : ∀ p ∈ ⋃ i, Ω i, ‖p‖ ≤ M) (f : H2 (probeMeasure S Ω)) (i : S) :
    let A : Set (Site D) := ball 0 a
    let C := shiftRate M (a/(2*Real.pi))
    let V := closedBall (0 : Site D) (M*R)
    let w := actualScalarWave f R i
    ∃ g : Site D → ℂ, MemLp g 2 ∧ (∀ ξ ∉ V, g ξ=0) ∧
      U22E.ExteriorCollar.bandSynthesis (M*R) g = w ∧
      Real.exp (-C*R) * (∫ ξ, ‖g ξ‖^2) ≤ ∫ x in Aᶜ, ‖w x‖^2 := by
  dsimp only
  let A : Set (Site D) := ball 0 a
  let c := R/(2*Real.pi)
  let L := a/(2*Real.pi)
  let C := shiftRate M L
  let V := closedBall (0 : Site D) (M*R)
  let w := actualScalarWave f R i
  let q := pocketZero f i
  have hpR : 0<R := zero_lt_one.trans_le hR
  have hpπ : 0 < 2*Real.pi := by positivity
  have hc : 0<c := div_pos hpR hpπ
  have hL : 0≤L := div_nonneg ha.le hpπ.le
  have q1 : Integrable q := pocketZero_integrable meas bound f i
  have q2 : MemLp q 2 := pocketZero_memLp meas bound f i
  let y : SpatialL2 (Site D) := 𝓕⁻ (q2.toLp q)
  have sup : ∀ᵐ p ∂volume, p ∉ Ω i.val → (𝓕 y : SpatialL2 (Site D)) p=0 := by
    have recov : ⇑(𝓕 y : SpatialL2 (Site D)) =ᵐ[volume] q := by
      dsimp only [y]
      rw [fourier_fourierInv_eq]
      exact q2.coeFn_toLp
    filter_upwards [recov] with p hp hout
    rw [hp]
    simp only [q,pocketZero,indicator_of_notMem hout]
  let A' := c • A
  have ma' : MeasurableSet A' := by
    have eq : A' = (fun x : Site D => c⁻¹ • x) ⁻¹' A :=
      Set.ext fun x => mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _
    rw [eq]
    exact isOpen_ball.measurableSet.preimage (continuous_const_smul _).measurable
  have rad (x : Site D) (hx : x ∈ A') : ‖x‖ ≤ L*R := by
    obtain ⟨v,hv,rfl⟩ := Set.mem_smul_set.mp hx
    have hv' : ‖v‖ ≤ a := by
      change v ∈ ball (0 : Site D) a at hv
      rw [mem_ball,dist_zero_right] at hv
      exact hv.le
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    calc _ ≤ c*a := mul_le_mul_of_nonneg_left hv' hc.le
         _ = L*R := by dsimp [c,L]; ring
  have lower := finite_shift_exponential_floor hd hM hL hR
    (fun p h => hP p (mem_iUnion.mpr ⟨i.val,h⟩)) rad ma' y sup
  have yn : ‖y‖^2 = ∫ p, ‖q p‖^2 := by
    change ‖(Lp.fourierTransformₗᵢ (Site D) ℂ).symm (q2.toLp q)‖^2 = _
    rw [LinearIsometryEquiv.norm_map]
    exact C182TriadOp.normSq_of_rep _ q2.coeFn_toLp
  have ynout : ‖restrictL2 volume (A')ᶜ y‖^2 = ∫ x in Aᶜ, ‖w x‖^2 := by
    rw [scalar_exterior_scaled A f hpR i]
    exact C182TriadOp.normSq_of_rep _ ((restrictL2_rep _ _ y).trans
      (ae_restrict_of_ae (C182Rank.unitary_eq_classical_inverse_ae q1 q2)))
  rw [yn,ynout] at lower
  let b := Real.sqrt (c^D)
  let α : ℝ := b/(R^D)
  let g (ξ : Site D) : ℂ := (α:ℂ) * q (R⁻¹ • ξ)
  have aspos : 0 ≤ α := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hpR.le _)
  have hqr : MemLp (fun ξ : Site D => q (R⁻¹ • ξ)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      (q2.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hpR.ne')))).mpr
    exact (q2.integrable_norm_pow (p:=2) (by decide)).comp_smul (inv_ne_zero hpR.ne')
  have zero (ξ : Site D) (hout : ξ∉V) : g ξ=0 := by
    have hmiss : R⁻¹ • ξ ∉ Ω i.val := by
      intro hin
      apply hout
      have hn := hP _ (mem_iUnion.mpr ⟨i.val,hin⟩)
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpR.le)] at hn
      rw [Metric.mem_closedBall,dist_zero_right]
      have hw := mul_le_mul_of_nonneg_left hn hpR.le
      rwa [←mul_assoc,mul_inv_cancel₀ hpR.ne',one_mul,mul_comm R M] at hw
    simp only [g,q,pocketZero,indicator_of_notMem hmiss,mul_zero]
  have genergy : (∫ ξ, ‖g ξ‖^2) ≤ ∫ p, ‖q p‖^2 := by
    have sc : (∫ ξ : Site D, ‖q (R⁻¹ • ξ)‖^2) = R^D * ∫ p, ‖q p‖^2 := by
      simpa only [finrank_euclideanSpace_fin,smul_eq_mul] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site D))
          (fun p => ‖q p‖^2) hpR.le
    have point (ξ : Site D) : ‖g ξ‖^2 = α^2 * ‖q (R⁻¹ • ξ)‖^2 := by
      simp only [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg aspos]
    simp_rw [point]
    rw [integral_const_mul,sc,←mul_assoc]
    apply mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) _
    have calcα : α^2 * R^D = c^D/(R^D) := by
      dsimp only [α,b]
      rw [div_pow,Real.sq_sqrt (pow_nonneg hc.le _)]
      field_simp [pow_ne_zero _ hpR.ne']
    rw [calcα]
    apply (div_le_one (pow_pos hpR _)).mpr
    apply pow_le_pow_left₀ hc.le _ D
    have hπone : 1 ≤ 2*Real.pi := by linarith only [Real.two_le_pi]
    exact (div_le_iff₀ hpπ).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hπone hpR.le)
  have fRep : U22E.ExteriorCollar.bandSynthesis (M*R) g = w := by
    funext x
    let L (p : Site D) := Complex.exp ((↑(R*⟪x,p⟫_ℝ) : ℂ)*Complex.I) * q p
    have ph (p : Site D) :
        2*Real.pi*⟪p,c • x⟫_ℝ = R*⟪x,p⟫_ℝ := by
      rw [real_inner_smul_right,←mul_assoc,
        show 2*Real.pi*c=R by dsimp [c]; field_simp [Real.pi_ne_zero],real_inner_comm]
    have invEq : (𝓕⁻ q : Site D → ℂ) (c • x) = ∫ p, L p := by
      rw [Real.fourierInv_eq']
      simp only [ph,L,smul_eq_mul]
    have jEq : (∫ ξ, L (R⁻¹ • ξ)) = R^D • ∫ p, L p := by
      simpa only [finrank_euclideanSpace_fin] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site D)) L hpR.le
    have gg : (fun ξ : Site D => Complex.exp ((⟪x,ξ⟫_ℝ : ℂ)*Complex.I) * g ξ) =
        (fun ξ => (α:ℂ) * L (R⁻¹ • ξ)) := by
      funext ξ
      have hh : R * ⟪x,R⁻¹ • ξ⟫_ℝ = ⟪x,ξ⟫_ℝ := by
        rw [real_inner_smul_right,←mul_assoc,mul_inv_cancel₀ hpR.ne',one_mul]
      simp only [L,hh,g]
      ring
    change _ = actualScalarWave f R i x
    rw [actual_scalar_scaled f hpR i x,invEq]
    unfold U22E.ExteriorCollar.bandSynthesis
    change (∫ ξ in V, Complex.exp ((⟪x,ξ⟫_ℝ:ℂ)*Complex.I) * g ξ) = _
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall
      (fun ξ (hout : ξ∉V) => by rw [zero ξ hout,mul_zero])),gg,integral_const_mul,jEq,
      RCLike.real_smul_eq_coe_mul]
    change (α:ℂ) * ((↑(R^D):ℂ) * ∫ p,L p) = (b:ℂ) * ∫ p,L p
    have coeff : (α:ℂ) * (↑(R^D):ℂ) = (b:ℂ) := by
      exact_mod_cast (div_mul_cancel₀ b (pow_ne_zero D hpR.ne'))
    rw [←mul_assoc,coeff]
  exact ⟨g,hqr.const_mul _,zero,fRep,
    (mul_le_mul_of_nonneg_left genergy (Real.exp_pos _).le).trans lower⟩

/-- The same exact arbitrary-mark scalar waves as the checked tangent
inequality have the printed uniform exterior-relative R⁻³ collar bound. -/
theorem actual_arbitrary_mark_relative_collar
    (hd : 0 < D) (a : ℝ) (ha : 0 < a) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site D)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) :
    ∃ K : ℝ, 0<K ∧ ∀ (R : ℝ), 2≤R → ∀ (f : H2 (probeMeasure S Ω)) (i : S),
      let A : Set (Site D) := ball 0 a
      let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ:=volume)).ne
      let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
      let w := actualScalarWave (W f) R i
      (∫ x in {x : Site D | x ∉ A ∧ ‖x‖ < a+(R^3)⁻¹}, ‖w x‖^2) ≤
        K/R * (∫ x in Aᶜ, ‖w x‖^2) := by
  classical
  let _ : NeZero D := ⟨hd.ne'⟩
  let A : Set (Site D) := ball 0 a
  let hA : volume A ≠ ⊤ := (measure_ball_lt_top (μ:=volume)).ne
  obtain ⟨M₀,hM₀⟩ := (Bornology.isBounded_iUnion.mpr bound).exists_norm_le
  let M := max M₀ 1
  have m1 : 1≤M := le_max_right _ _
  have hP (p : Site D) (hp : p∈⋃ i, Ω i) : ‖p‖≤M := (hM₀ p hp).trans (le_max_left _ _)
  let C := shiftRate M (a/(2*Real.pi))
  have cp : 0<C := shiftRate_pos m1 (by positivity)
  obtain ⟨K,hK,collar⟩ := U22E.ExteriorCollar.inverse_cube_collar_fraction D ha
    (zero_le_one.trans m1) (show 0 ≤ C/2 by positivity)
  refine ⟨K,hK,?_⟩
  intro R hR f i
  dsimp only
  let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
  let w := actualScalarWave (W f) R i
  let V := closedBall (0 : Site D) (M*R)
  obtain ⟨g,hg,hzero,hF,hlow⟩ :=
    native_scalar_band_and_relative hd ha m1 ((by norm_num : (1:ℝ)≤2).trans hR) meas bound hP (W
        f) i
  have hS : (volume : Measure (Site D)) (sphere (0 : Site D) a)=0 :=
    Measure.addHaar_sphere_of_ne_zero (μ:=volume) 0 ha.ne'
  have hn : ∀ᵐ x : Site D ∂volume, ‖x‖≠a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
    exact fun e => hx (mem_sphere_zero_iff_norm.mpr e)
  have hExt : {x : Site D | a<‖x‖} =ᵐ[(volume : Measure (Site D))] Aᶜ := by
    filter_upwards [hn] with x hx
    change (a<‖x‖) ↔ x∉A
    simp only [A,mem_ball,dist_zero_right]
    exact ⟨not_lt_of_gt,fun hno => lt_of_le_of_ne (le_of_not_gt hno) hx.symm⟩
  have hCol : {x : Site D | a<‖x‖ ∧ ‖x‖<a+(R^3)⁻¹}
      =ᵐ[(volume : Measure (Site D))] {x : Site D | x∉A ∧ ‖x‖<a+(R^3)⁻¹} := by
    filter_upwards [hExt] with x hx
    exact and_congr hx Iff.rfl
  have hI : (∫ ξ in V, ‖g ξ‖^2) = ∫ ξ, ‖g ξ‖^2 := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall (fun ξ (hξ : ξ∉V) => by simp [hzero ξ hξ])
  have hStrip : Real.sqrt (∫ ξ in V, ‖g ξ‖^2) ≤ Real.exp (C/2*R) *
      U22E.ExteriorCollar.exteriorNorm a (U22E.ExteriorCollar.bandSynthesis (M*R) g) := by
    rw [hI,hF,U22E.ExteriorCollar.exteriorNorm,setIntegral_congr_set hExt]
    have hscale : (∫ k, ‖g k‖^2) ≤ Real.exp (C*R) * (∫ x in Aᶜ, ‖w x‖^2) := calc
      _ = Real.exp (C*R) * (Real.exp (-C*R) * (∫ k, ‖g k‖^2)) := by
        rw [←mul_assoc,←Real.exp_add,show C*R + -C*R = 0 by ring,Real.exp_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
    calc
      _ ≤ Real.sqrt (Real.exp (C*R) * (∫ x in Aᶜ, ‖w x‖^2)) := Real.sqrt_le_sqrt hscale
      _ = _ := by
        rw [Real.sqrt_mul (Real.exp_pos _).le,
          show Real.exp (C*R) = Real.exp (C/2*R)^2 by
            rw [sq,←Real.exp_add]; congr 1; ring,
          Real.sqrt_sq (Real.exp_pos _).le]
  have result := collar hR g (hg.restrict V) hStrip
  rw [hF,U22E.ExteriorCollar.exteriorNorm,setIntegral_congr_set hCol,
    setIntegral_congr_set hExt,Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at result
  exact result

end C182FiniteTag
