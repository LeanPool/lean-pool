/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
public import LeanPool.C182DirectionalRank.C182NoLine.NativeHalfSpace
import all LeanPool.C182DirectionalRank.C182NoLine.NativeHalfSpace
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! True arbitrary finite native mark extension of the retained scalar
tangent-half-space Fourier slice; no substitute law or supplied field. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function U22P FourierTransform ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C182FiniteTag
open C182TriadOp
variable {d m k : ℕ} {S : Finset (Fin m)} {Ω : Fin m → Set (Site d)}

/-- The normalized actual scalar pocket amplitude in physical cycles. -/
def nativeCycleDensity (f : H2 (probeMeasure S Ω)) (R : ℝ) (i : S)
    (q : Site d) : ℂ :=
  let c := R/(2*Real.pi)
  (Real.sqrt (c^d) : ℂ)⁻¹ * pocketZero f i (c⁻¹ • q)

/-- Original physical scalar wave for one tagged pocket, prior to aperture
restriction. The spin tags are restored by the finite scalar synthesis. -/
def actualScalarWave (f : H2 (probeMeasure S Ω)) (R : ℝ) (i : S)
    (x : Site d) : ℂ :=
  (𝓕⁻ (nativeCycleDensity f R i) : Site d → ℂ) x

private theorem cycle_density_L1_L2 (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (f : H2 (probeMeasure S Ω))
    {R : ℝ} (hR : 0 < R) (i : S) :
    Integrable (nativeCycleDensity f R i) ∧ MemLp (nativeCycleDensity f R i) 2 := by
  let c := R/(2*Real.pi)
  have hc : 0 < c := div_pos hR (by positivity)
  have h₁ := pocketZero_integrable meas bound f i
  have h₂ := pocketZero_memLp meas bound f i
  have h₂' : MemLp (fun p : Site d => pocketZero f i (c⁻¹ • p)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      (h₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc.ne')))).mpr
    exact (h₂.integrable_norm_pow (p:=2) (by decide)).comp_smul (inv_ne_zero hc.ne')
  exact ⟨(h₁.comp_smul (inv_ne_zero hc.ne')).const_mul _, h₂'.const_mul _⟩

private theorem cycle_density_zero (f : H2 (probeMeasure S Ω)) {R : ℝ}
    (hR : 0 < R) (i : S) (p : Site d) (hp : p ∉ (R / (2 * Real.pi)) • Ω i.val) :
    nativeCycleDensity f R i p = 0 := by
  have hc : 0 < R/(2*Real.pi) := div_pos hR (by positivity)
  have hzero : (R/(2*Real.pi))⁻¹ • p ∉ Ω i.val := fun h =>
    hp ((mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).mpr h)
  simp only [nativeCycleDensity,pocketZero,indicator_of_notMem hzero,mul_zero]

private theorem actual_scalar_scaled (f : H2 (probeMeasure S Ω)) {R : ℝ}
    (hR : 0 < R) (i : S) (x : Site d) :
    actualScalarWave f R i x =
      (Real.sqrt ((R/(2*Real.pi))^d) : ℂ) *
        (𝓕⁻ (pocketZero f i) : Site d → ℂ) ((R/(2*Real.pi)) • x) := by
  let c := R/(2*Real.pi)
  let C := Real.sqrt (c^d)
  let V (p : Site d) :=
    Complex.exp ((↑((2*Real.pi)*⟪p,c • x⟫_ℝ) : ℂ)*Complex.I) * pocketZero f i p
  have hc : 0 < c := div_pos hR (by positivity)
  have c0 : 0 < C := Real.sqrt_pos.mpr (pow_pos hc _)
  have Cne : (C:ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have C2 : (↑(c^d) : ℂ) = (C:ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (pow_nonneg hc.le d)).symm
  have jac : (∫ p, V (c⁻¹ • p)) = (c^d) • ∫ p, V p := by
    simpa only [finrank_euclideanSpace_fin] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Site d)) V hc.le
  have point (p : Site d) : ⟪c⁻¹ • p,c • x⟫_ℝ = ⟪p,x⟫_ℝ := by
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  have eq : actualScalarWave f R i x = (C:ℂ)⁻¹ * (∫ p, V (c⁻¹ • p)) := by
    unfold actualScalarWave
    rw [Real.fourierInv_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp only [nativeCycleDensity,c,C,V,point,smul_eq_mul]
    ring
  rw [eq,jac,RCLike.real_smul_eq_coe_mul,Real.fourierInv_eq']
  change (C:ℂ)⁻¹ * ((↑(c^d) : ℂ) * ∫ p, V p) = (C:ℂ) * ∫ p, V p
  rw [C2]
  field_simp [Cne]

/-- All actual scalar fields on those literal tagged measured pockets
synthesize exactly the already checked native spin-aperture field. -/
theorem actual_tagged_wave_eq_sum_scalar (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (f : H2 (probeMeasure S Ω))
    {R : ℝ} (hR : 0 < R) (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (s : Fin k) (x : Site d) :
    fullTaggedWave f R u s x = ∑ i : S, u i.val s * actualScalarWave f R i x := by
  classical
  rw [fullTaggedWave_repr meas bound f R u unit]
  simp_rw [actual_scalar_scaled f hR]
  simp_rw [Real.fourierInv_eq',smul_eq_mul]
  let c := R/(2*Real.pi)
  let W (p : Site d) := Complex.exp ((↑(2*Real.pi*⟪p,c • x⟫_ℝ) : ℂ)*Complex.I)
  have Wc : Continuous W := by dsimp [W]; fun_prop
  have wn (p : Site d) : ‖W p‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have fi (i : S) : Integrable (fun p => W p * (u i.val s * pocketZero f i p)) :=
    ((pocketZero_integrable meas bound f i).const_mul (u i.val s)).bdd_mul (c:=1)
      Wc.aestronglyMeasurable (Eventually.of_forall wn)
  change (Real.sqrt (c^d) : ℂ) * (∫ p, W p * (∑ i : S, u i.val s * pocketZero f i p)) =
    ∑ i : S, u i.val s * ((Real.sqrt (c^d) : ℂ) * ∫ p, W p * pocketZero f i p)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => fi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ee (p : Site d) : W p * (u i.val s * pocketZero f i p) =
      u i.val s * (W p * pocketZero f i p) := by ring
  simp_rw [ee,integral_const_mul]
  ring

/-- Real native scalar Fourier slices for an arbitrary measured finite-tag
vector after the actual B whitening. The zero result is decided by exact
incidence with the open unscaled Ω_i along the physical line at Rζ. -/
theorem actual_scalar_whitened_halfspace_slice {D : ℕ}
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site (D + 2))) (A : Set (Site (D + 2)))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (f : H2 (probeMeasure S Ω)) (i : S) (t₀ : ℝ) (J : ChartAxis D) :
    let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
    let c := R/(2*Real.pi)
    let P : Set (ChartCart D) :=
      (fun w : ChartCart D => J.symm (WithLp.toLp 2 w)) ⁻¹' (c • Ω i.val)
    ∃ F : ChartCart D → ℂ, StronglyMeasurable F ∧
      Integrable F (capMeasure D) ∧ MemLp F 2 (capMeasure D) ∧
      (∀ᵐ p ∂(capMeasure D), p ∉ P → F p = 0) ∧
      (∀ᵐ z ∂(volume : Measure (HalfSpaceTransverse D)),
        (¬ ∃ r : ℝ, c⁻¹ • J.symm (WithLp.toLp 2 (z,0)) +
            r • J.symm (WithLp.toLp 2 (0,1)) ∈ Ω i.val) →
          ∀ t : ℝ, (𝓕⁻ (fun r : ℝ => F (z,r)) : ℝ → ℂ) t = 0) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi t₀),
        ∃ v : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse D)),
          (⇑v =ᵐ[volume] fun y =>
            actualScalarWave (W f) R i (J.symm (WithLp.toLp 2 (y,t)))) ∧
          (⇑(𝓕 v : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse D))) =ᵐ[volume]
            fun z => (𝓕⁻ (fun r : ℝ => F (z,r)) : ℝ → ℂ) t) := by
  dsimp only
  let W := (actualTagBlocks S Ω).blockInverseRoot (actualModeCovariance u unit S Ω A bound hA R)
  let c := R/(2*Real.pi)
  let P : Set (ChartCart D) :=
    (fun w : ChartCart D => J.symm (WithLp.toLp 2 w)) ⁻¹' (c • Ω i.val)
  have hc : 0 < c := div_pos hR (by positivity)
  let μ := capMeasure D
  let e := (MeasurableEquiv.toLp 2 (ChartCart D)).trans J.symm.toMeasurableEquiv
  have he : MeasurePreserving e μ (volume : Measure (Site (D+2))) :=
    J.symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  let p (z : ChartCart D) := nativeCycleDensity (W f) R i (e z)
  obtain ⟨h₁,h₂⟩ := cycle_density_L1_L2 meas bound (W f) hR i
  have p1 : Integrable p μ := (he.integrable_comp_emb e.measurableEmbedding).mpr h₁
  have p2 : MemLp p 2 μ := h₂.comp_measurePreserving he
  let F := p2.aestronglyMeasurable.mk p
  have hF : StronglyMeasurable F := p2.aestronglyMeasurable.stronglyMeasurable_mk
  have hp : p =ᵐ[μ] F := p2.aestronglyMeasurable.ae_eq_mk
  have F1 := p1.congr hp
  have F2 := (memLp_congr_ae hp).mp p2
  have hS : ∀ᵐ z ∂μ, z ∉ P → F z = 0 := by
    filter_upwards [hp] with z hq hout
    rw [← hq]
    exact cycle_density_zero (W f) hR i (e z) hout
  refine ⟨F,hF,F1,F2,hS,?_,?_⟩
  · have hv := U22V.inverse_normal_vanishes_off_pocket P
        (fun z r => F (z,r)) hS
    filter_upwards [hv] with z hz hline
    refine hz ?_
    rintro ⟨r,hr⟩
    apply hline
    refine ⟨c⁻¹*r,?_⟩
    have hf : J.symm (WithLp.toLp 2 (z,r)) ∈ c • Ω i.val := hr
    have hin := (mem_smul_set_iff_inv_smul_mem₀ hc.ne' _ _).mp hf
    have split : WithLp.toLp 2 ((z,r) : ChartCart D) =
        WithLp.toLp 2 (z,0) + r • WithLp.toLp 2 (0,1) := by
      rw [← WithLp.toLp_smul,← WithLp.toLp_add]
      apply congrArg (WithLp.toLp 2)
      ext <;> simp
    rw [split,map_add,map_smul,smul_add,smul_smul] at hin
    exact hin
  have join (y : HalfSpaceTransverse D) (t : ℝ) :
      actualScalarWave (W f) R i (J.symm (WithLp.toLp 2 (y,t))) =
        (𝓕⁻ (fun z => C182TriadOp.normalPart F z t) : HalfSpaceTransverse D → ℂ) y := by
    let v : capChart D := WithLp.toLp 2 (y,t)
    have hqp : ∀ᵐ w : capChart D ∂volume, p w.ofLp = F w.ofLp :=
      (WithLp.volume_preserving_ofLp (HalfSpaceTransverse D) ℝ).quasiMeasurePreserving.ae hp
    have hpc : nativeCycleDensity (W f) R i ∘ J.symm =ᵐ[volume] F ∘ WithLp.ofLp := by
      filter_upwards [hqp] with w hw
      simpa only [p,e,Function.comp_apply,MeasurableEquiv.trans_apply,
        MeasurableEquiv.toLp_apply,LinearIsometryEquiv.coe_toMeasurableEquiv,WithLp.toLp_ofLp]
        using hw
    calc
      _ = (𝓕⁻ (nativeCycleDensity (W f) R i) : Site (D+2) → ℂ) (J.symm v) := rfl
      _ = (𝓕⁻ (nativeCycleDensity (W f) R i ∘ J.symm) : capChart D → ℂ) v :=
        (Real.fourierInv_comp_linearIsometry J.symm (nativeCycleDensity (W f) R i) v).symm
      _ = (𝓕⁻ (F ∘ WithLp.ofLp) : capChart D → ℂ) v := Real.fourierInv_congr_ae hpc v
      _ = C182Rank.cartesianAngular F ((2*Real.pi) • y) ((2*Real.pi)*t) :=
        chart_kernel_eq D F v
      _ = _ := C182Rank.cartesian_inverse_fubini F F1 y t
  obtain ⟨α1,α2⟩ :=
    C182TriadOp.normalPart_slices (volume : Measure (HalfSpaceTransverse D)) F hF F1 F2
  apply ae_restrict_of_ae
  filter_upwards [α2] with t ht
  let v : Lp ℂ 2 (volume : Measure (HalfSpaceTransverse D)) := ht.toLp _
  refine ⟨𝓕⁻ v,?_,?_⟩
  · exact (C182Rank.unitary_eq_classical_inverse_ae (α1 t) ht).trans
      (Eventually.of_forall fun y => (join y t).symm)
  · simpa only [fourier_fourierInv_eq,v,C182TriadOp.normalPart] using ht.coeFn_toLp

end C182FiniteTag
