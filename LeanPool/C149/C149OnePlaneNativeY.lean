/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE44OnePlane
public import LeanPool.C149.C149DRE41FixedOutputUmegaki

/-! C149/C003-B, selected DRE44 continuation: one-plane representation join.
Source target: DRE39 THEOREMS.md (39.16), DRE41 §§1,2.4–2.5 and DRE44
Proposition 44.2. Constant positive RAW rates are capped across labels:
label zero by beta and label one by alpha. Their order is unrestricted.

The main theorem identifies FixedOutputUmegaki.nativeY itself, with its
accepted full ordinary eigenframes and zero modes, with the literal two-cut
scalar. The finite strict projector identity includes t=0 and t=positive-rate;
interval integration uses open interiors and therefore also allows tied cuts.
All matrices, the comparison marginal and inverse-dual normalization are the
accepted ones. No physical exact-input path or profile lower bound is asserted.
-/

@[expose] public section


noncomputable section
open Matrix Unitary MeasureTheory
open scoped MatrixOrder ComplexOrder
namespace C149.DRE44.OnePlaneNativeY
open C003B.BlockGap C003B.QuantumEntropy
open C149.DRE41.RateLayerIntegral C149.DRE41.TwoLabelFixedModel
open C149.DRE41.NativeSupport C149.DRE41.SortedOutputLog
open C149.DRE41.InputLog C149.DRE41.FixedOutputUmegaki
open C149.DRE43ThresholdSupport

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A two-point generator has only its two specified eigenvalues; no choice
of an eigenbasis inside a repeated eigenspace enters the statement. -/
lemma eigenvalues_of_quadratic (A : Matrix H H ℂ) (hA : A.IsHermitian)
    (a : ℝ) (hquad : A * A = a • A) (i : H) :
    hA.eigenvalues i=0 ∨ hA.eigenvalues i=a := by
  let E := hA.eigenvectorUnitary
  have hd : (E : Matrix H H ℂ)ᴴ*A*E=realDiagonal hA.eigenvalues := by
    simpa only [conjStarAlgAut_star_apply,realDiagonal,Function.comp_def,
      star_eq_conjTranspose,E,RCLike.ofReal_eq_complex_ofReal] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hh := congrArg (fun B => (E : Matrix H H ℂ)ᴴ*B*E) hquad
  have hEE : (E : Matrix H H ℂ)*(E : Matrix H H ℂ)ᴴ=1 := coe_mul_star_self E
  have hprod : (E : Matrix H H ℂ)ᴴ*(A*A)*E =
      ((E : Matrix H H ℂ)ᴴ*A*E)*((E : Matrix H H ℂ)ᴴ*A*E) := by
    symm
    calc
      _ = (E : Matrix H H ℂ)ᴴ*A*((E : Matrix H H ℂ)*(E : Matrix H H ℂ)ᴴ)*A*E := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEE]; simp only [Matrix.mul_one,Matrix.mul_assoc]
  rw [hprod,Matrix.mul_smul,Matrix.smul_mul,hd] at hh
  have hi : hA.eigenvalues i = a ∨ hA.eigenvalues i = 0 := by
    simpa [realDiagonal] using congrArg (fun B : Matrix H H ℂ => (B i i).re) hh
  exact hi.symm


/-- The strict cutoff of a positive scalar projector is literal: a cutoff
at the positive endpoint is already empty, while the zero mode never enters
at a nonnegative threshold. -/
theorem strict_cutoff_scaled_projection
    (P : Matrix H H ℂ) (hP : P * P = P) (a : ℝ) (ha : 0 < a)
    (A : Matrix H H ℂ) (hA : A.IsHermitian) (heq : A = a • P) (t : ℝ) (ht : 0 ≤ t) :
    (hA.eigenvectorUnitary : Matrix H H ℂ)*
        strictRateProjection hA.eigenvalues t*
        (hA.eigenvectorUnitary : Matrix H H ℂ)ᴴ =
      if t<a then P else 0 := by
  have hquad : A*A=a • A := by
    rw [heq]
    simp only [Matrix.smul_mul,Matrix.mul_smul,hP,smul_smul]
  have he := eigenvalues_of_quadratic A hA a hquad
  have hs : (hA.eigenvectorUnitary : Matrix H H ℂ)*
      realDiagonal hA.eigenvalues*(hA.eigenvectorUnitary : Matrix H H ℂ)ᴴ=A := by
    simpa only [conjStarAlgAut_apply,realDiagonal,Function.comp_def,
      star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem.symm
  by_cases hta : t<a
  · rw [ite_eq_left hta]
    have hd : strictRateProjection hA.eigenvalues t = a⁻¹ • realDiagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i=j
      · subst j
        rcases he i with hz | hz <;>
          simp [strictRateProjection, realDiagonal, hz, hta, not_lt.mpr ht, ha.ne']
      · simp [strictRateProjection,realDiagonal,hij]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul,hs,heq,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  · rw [ite_eq_right hta]
    have hd : strictRateProjection hA.eigenvalues t=0 := by
      ext i j
      by_cases hij : i=j
      · subst j
        rcases he i with hz|hz <;> simp [strictRateProjection,hz,hta,not_lt.mpr ht]
      · simp [strictRateProjection,hij]
    rw [hd,Matrix.mul_zero,Matrix.zero_mul]


/-- Block form of the full two-label strict projector, before any compression. -/
lemma block_cutoff_fromBlocks
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ) (t : ℝ) :
    (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ)*
      strictRateProjection (Sum.elim rho₀ rho₁) t*
      (blockUnitary E₀ E₁ : Matrix (H ⊕ H) (H ⊕ H) ℂ)ᴴ =
    fromBlocks ((E₀ : Matrix H H ℂ)*strictRateProjection rho₀ t*(E₀ : Matrix H H ℂ)ᴴ) 0 0
      ((E₁ : Matrix H H ℂ)*strictRateProjection rho₁ t*(E₁ : Matrix H H ℂ)ᴴ) := by
  have hd : strictRateProjection (Sum.elim rho₀ rho₁) t =
      fromBlocks (strictRateProjection rho₀ t) 0 0 (strictRateProjection rho₁ t) := by
    ext i j
    cases i <;> cases j <;>
      simp [strictRateProjection, Matrix.fromBlocks, Matrix.diagonal] <;> rfl
  change fromBlocks (E₀ : Matrix H H ℂ) 0 0 (E₁ : Matrix H H ℂ)*_*
    (fromBlocks (E₀ : Matrix H H ℂ) 0 0 (E₁ : Matrix H H ℂ))ᴴ = _
  rw [hd]
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    mul_zero,zero_mul,add_zero,zero_add]

/-- Equality of the ordinary threshold projectors transports the actual
inverse-dual physical mass, with no change of comparison or scalar premise. -/
theorem cutoff_mass_eq_frames
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (E₀ E₁ : Matrix.unitaryGroup H ℂ) (rho₀ rho₁ : H → ℝ) (t : ℝ)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (h₀ : (E₀ : Matrix H H ℂ) * strictRateProjection rho₀ t * (E₀ : Matrix H H ℂ)ᴴ = U * Uᴴ)
    (h₁ : (E₁ : Matrix H H ℂ) * strictRateProjection rho₁ t * (E₁ : Matrix H H ℂ)ᴴ = Z * Zᴴ) :
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
      (C149.PhysicalHS.cqVectors c)ᴴ)*
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c)
          (cutFrame E₀ (rateCut rho₀ t)) (cutFrame E₁ (rateCut rho₁ t)))) =
    rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
      (C149.PhysicalHS.cqVectors c)ᴴ)*
      C149.ThresholdMass.rangeProjection
        (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U Z)) := by
  rw [← block_cutoff_support _ (C149.PhysicalHS.cqVectors_isUnit hc hc1),
    block_cutoff_fromBlocks,h₀,h₁]
  have hh : fromBlocks (U*Uᴴ) 0 0 (Z*Zᴴ) =
      C149.DualGram.helperColumns U Z*(C149.DualGram.helperColumns U Z)ᴴ := by
    simp [C149.DualGram.helperColumns,fromBlocks_conjTranspose,fromBlocks_multiply]
  rw [hh,gramSupport_mul_isometry _
    (Matrix.isUnit_nonsing_inv_iff.mpr
      ((Matrix.isUnit_conjTranspose _).mpr (C149.PhysicalHS.cqVectors_isUnit hc hc1)))
    _ (helperColumns_isometry U Z hU hZ)]
  rfl

omit [Fintype H] [DecidableEq H] in
/-- A constant list of raw rates caps to a scalar times its actual frame
projector, independently of the rank and including empty frames. -/
lemma rawExponent_const {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix H I ℂ) (r : ℝ) : rawExponent U (fun _ => r)=r • (U*Uᴴ) := by
  have hd : realDiagonal (fun _ : I => r)=r • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i=j <;> simp [realDiagonal,h]
  change U*realDiagonal (fun _ : I => r)*Uᴴ = _
  rw [hd,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

/-- Literal constant-raw-rate eigenframe cutoff; both zero and cap thresholds
are handled by the strict comparison rather than an a.e. convention. -/
theorem constant_rate_cutoff {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix H I ℂ) (hU : Uᴴ * U = 1) (gamma cap : ℝ)
    (hr : 0 < min gamma cap) (t : ℝ) (ht : 0 ≤ t) :
    ((cappedGeneratorHermitian U (fun _ => gamma) cap).eigenvectorUnitary : Matrix H H ℂ)*
      strictRateProjection (cappedGeneratorHermitian U (fun _ => gamma) cap).eigenvalues t*
      ((cappedGeneratorHermitian U (fun _ => gamma) cap).eigenvectorUnitary : Matrix H H ℂ)ᴴ =
      if t < min gamma cap then U*Uᴴ else 0 := by
  have hP : (U*Uᴴ)*(U*Uᴴ)=U*Uᴴ := by
    calc
      _ = U*(Uᴴ*U)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  have he : rawExponent U (fun _ : I => min gamma cap)=min gamma cap • (U*Uᴴ) :=
    rawExponent_const U (min gamma cap)
  exact strict_cutoff_scaled_projection (U*Uᴴ) hP (min gamma cap) hr
    _ (cappedGeneratorHermitian U (fun _ => gamma) cap) he t ht


variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The unchanged physical inverse-dual comparison mass of rectangular frames. -/
def frameMass (C₀ C₁ : Matrix H H ℂ) (c : ℝ)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) : ℝ :=
  rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference C₀ C₁*
    (C149.PhysicalHS.cqVectors c)ᴴ)*C149.ThresholdMass.rangeProjection
      (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U Z))

/-- Physical comparison mass at the strict spectral cut of each capped generator. -/
def nativeIntegrand (C₀ C₁ : Matrix H H ℂ) (c : ℝ)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) (g₀ g₁ alpha beta t : ℝ) : ℝ :=
  frameMass C₀ C₁ c
    (cutFrame (cappedGeneratorHermitian U (fun _ => g₀) beta).eigenvectorUnitary
      (rateCut (cappedGeneratorHermitian U (fun _ => g₀) beta).eigenvalues t))
    (cutFrame (cappedGeneratorHermitian Z (fun _ => g₁) alpha).eigenvectorUnitary
      (rateCut (cappedGeneratorHermitian Z (fun _ => g₁) alpha).eigenvalues t))

/-- Pointwise four-case physical mass. Strict endpoints are explicit, and
all comparison coherences and inverse-dual normalization are unchanged. -/
theorem nativeIntegrand_cases
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (g₀ g₁ alpha beta : ℝ) (h₀ : 0 < min g₀ beta) (h₁ : 0 < min g₁ alpha)
    (t : ℝ) (ht : 0 ≤ t) :
    nativeIntegrand C₀ C₁ c U Z g₀ g₁ alpha beta t =
      if t < min g₀ beta then
        if t < min g₁ alpha then frameMass C₀ C₁ c U Z
        else frameMass C₀ C₁ c U (0 : Matrix H (Fin 0) ℂ)
      else
        if t < min g₁ alpha then frameMass C₀ C₁ c (0 : Matrix H (Fin 0) ℂ) Z
        else frameMass C₀ C₁ c (0 : Matrix H (Fin 0) ℂ) (0 : Matrix H (Fin 0) ℂ) := by
  have hcut₀ := constant_rate_cutoff U hU g₀ beta h₀ t ht
  have hcut₁ := constant_rate_cutoff Z hZ g₁ alpha h₁ t ht
  have hempty : (0 : Matrix H (Fin 0) ℂ)ᴴ*(0 : Matrix H (Fin 0) ℂ)=1 := by
    ext i; exact Fin.elim0 i
  unfold nativeIntegrand frameMass
  split_ifs with ht₀ ht₁ ht₁
  · exact cutoff_mass_eq_frames C₀ C₁ c hc hc1 _ _ _ _ t U Z hU hZ
      (by simpa [ht₀] using hcut₀) (by simpa [ht₁] using hcut₁)
  · exact cutoff_mass_eq_frames C₀ C₁ c hc hc1 _ _ _ _ t U 0 hU hempty
      (by simpa [ht₀] using hcut₀) (by simpa [ht₁] using hcut₁)
  · exact cutoff_mass_eq_frames C₀ C₁ c hc hc1 _ _ _ _ t 0 Z hempty hZ
      (by simpa [ht₀] using hcut₀) (by simpa [ht₁] using hcut₁)
  · exact cutoff_mass_eq_frames C₀ C₁ c hc hc1 _ _ _ _ t 0 0 hempty hempty
      (by simpa [ht₀] using hcut₀) (by simpa [ht₁] using hcut₁)

lemma frameMass_empty (C₀ C₁ : Matrix H H ℂ) (c : ℝ) :
    frameMass C₀ C₁ c (0 : Matrix H (Fin 0) ℂ) (0 : Matrix H (Fin 0) ℂ)=0 := by
  simp [frameMass,C149.DualGram.dualColumns,C149.DualGram.helperColumns,
    C149.ThresholdMass.rangeProjection, rTr]

lemma nativeIntegrand_integrable
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) (g₀ g₁ alpha beta u v : ℝ) :
    IntervalIntegrable (nativeIntegrand C₀ C₁ c U Z g₀ g₁ alpha beta) volume u v := by
  let E₀ := (cappedGeneratorHermitian U (fun _ => g₀) beta).eigenvectorUnitary
  let E₁ := (cappedGeneratorHermitian Z (fun _ => g₁) alpha).eigenvectorUnitary
  let rho₀ := (cappedGeneratorHermitian U (fun _ => g₀) beta).eigenvalues
  let rho₁ := (cappedGeneratorHermitian Z (fun _ => g₁) alpha).eigenvalues
  have he : nativeIntegrand C₀ C₁ c U Z g₀ g₁ alpha beta =
      fun t => comparisonMass C₀ C₁ c (cutFrame E₀ (rateCut rho₀ t))
        (cutFrame E₁ (rateCut rho₁ t)) := by
    funext t
    exact physical_mass_eq C₀ C₁ c hc hc1 _ _ (cutFrame_isometry E₀ _) (cutFrame_isometry E₁ _)
  rw [he]
  exact finite_cut_integrable rho₀ rho₁
    (fun S => comparisonMass C₀ C₁ c (cutFrame E₀ S.1) (cutFrame E₁ S.2)) u v

/-- Integrating two plateaus and the final empty cut; no false pointwise
claim is made at any boundary. Equal cuts simply give a zero middle interval. -/
lemma integral_two_cuts (f : ℝ → ℝ) (a b B M N : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbB : b ≤ B)
    (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hfirst : ∀ t ∈ Set.Ioo 0 a, f t = M)
    (hsecond : ∀ t ∈ Set.Ioo a b, f t = N)
    (hlast : ∀ t ∈ Set.Ioo b B, f t = 0) :
    (∫ t in 0..B,f t)=a*M+(b-a)*N := by
  have h₀ : (∫ t in 0..a,f t)=a*M := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha hfirst,intervalIntegral.integral_const]
    simp
  have h₁ : (∫ t in a..b,f t)=(b-a)*N := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hab hsecond,intervalIntegral.integral_const]
    simp
  have h₂ : (∫ t in b..B,f t)=0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hbB hlast]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b B),h₂,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),h₀,h₁,add_zero]

/-- Exact native eigenframe Y for arbitrary positive constant raw rates.
Both orders and equal capped rates are included; rates may exceed either cap. -/
theorem nativeY_constant_rates
    (tau C₀ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (g₀ g₁ alpha beta : ℝ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (ha : 0 < alpha) (hab : alpha ≤ beta) :
    nativeY tau C₀ c U Z (fun _ => g₀) (fun _ => g₁) alpha beta =
      min (min g₀ beta) (min g₁ alpha)*frameMass C₀ (tau-C₀) c U Z+
      (min g₀ beta-min (min g₀ beta) (min g₁ alpha))*
        frameMass C₀ (tau-C₀) c U (0 : Matrix H (Fin 0) ℂ)+
      (min g₁ alpha-min (min g₀ beta) (min g₁ alpha))*
        frameMass C₀ (tau-C₀) c (0 : Matrix H (Fin 0) ℂ) Z := by
  let r₀ := min g₀ beta
  let r₁ := min g₁ alpha
  let f := nativeIntegrand C₀ (tau-C₀) c U Z g₀ g₁ alpha beta
  have hr₀ : 0<r₀ := lt_min hg₀ (ha.trans_le hab)
  have hr₁ : 0<r₁ := lt_min hg₁ ha
  have hpoint := nativeIntegrand_cases C₀ (tau-C₀) c hc hc1 U Z hU hZ
    g₀ g₁ alpha beta hr₀ hr₁
  have hp (t : ℝ) (ht : 0≤t) : f t =
      if t<r₀ then
        if t<r₁ then frameMass C₀ (tau-C₀) c U Z
        else frameMass C₀ (tau-C₀) c U (0 : Matrix H (Fin 0) ℂ)
      else
        if t<r₁ then frameMass C₀ (tau-C₀) c (0 : Matrix H (Fin 0) ℂ) Z
        else frameMass C₀ (tau-C₀) c (0 : Matrix H (Fin 0) ℂ) (0 : Matrix H (Fin 0) ℂ) :=
    hpoint t ht
  have hi := nativeIntegrand_integrable C₀ (tau-C₀) c hc hc1 U Z g₀ g₁ alpha beta
  change (∫ t in 0..beta,f t)=
    min r₀ r₁*frameMass C₀ (tau-C₀) c U Z+
      (r₀-min r₀ r₁)*frameMass C₀ (tau-C₀) c U (0 : Matrix H (Fin 0) ℂ)+
      (r₁-min r₀ r₁)*frameMass C₀ (tau-C₀) c (0 : Matrix H (Fin 0) ℂ) Z
  by_cases horder : r₁≤r₀
  · have he := integral_two_cuts f r₁ r₀ beta
      (frameMass C₀ (tau-C₀) c U Z)
      (frameMass C₀ (tau-C₀) c U (0 : Matrix H (Fin 0) ℂ))
      hr₁.le horder (min_le_right g₀ beta) hi
      (by
        intro t ht
        simpa only [ite_true,ite_false,show t<r₀ from ht.2.trans_le horder,ht.2] using
          hp t ht.1.le)
      (by
        intro t ht
        simpa only [ite_true,ite_false,ht.2,not_lt.mpr ht.1.le] using
          hp t (hr₁.le.trans ht.1.le))
      (by intro t ht; simpa only [ite_true,ite_false,not_lt.mpr ht.1.le,
        not_lt.mpr (horder.trans ht.1.le),frameMass_empty] using hp t (hr₀.le.trans ht.1.le))
    simpa only [min_eq_right horder,sub_self,zero_mul,add_zero] using he
  · have hrev : r₀≤r₁ := le_of_not_ge horder
    have he := integral_two_cuts f r₀ r₁ beta
      (frameMass C₀ (tau-C₀) c U Z)
      (frameMass C₀ (tau-C₀) c (0 : Matrix H (Fin 0) ℂ) Z)
      hr₀.le hrev ((min_le_right g₁ alpha).trans hab) hi
      (by
        intro t ht
        simpa only [ite_true,ite_false,ht.2,show t<r₁ from ht.2.trans_le hrev] using
          hp t ht.1.le)
      (by
        intro t ht
        simpa only [ite_true,ite_false,ht.2,not_lt.mpr ht.1.le] using
          hp t (hr₀.le.trans ht.1.le))
      (by intro t ht; simpa only [ite_true,ite_false,not_lt.mpr ht.1.le,
        not_lt.mpr (hrev.trans ht.1.le),frameMass_empty] using hp t (hr₁.le.trans ht.1.le))
    simpa only [min_eq_left hrev,sub_self,zero_mul,add_zero,zero_add] using he



open C149.DRE43Completion C149.DRE43GramCompression

omit [DecidableEq H] in
/-- The other empty-label formula, needed when the capped raw rates occur
in the reverse order. The source normalization is retained. -/
lemma comparisonMass_empty_left [IsEmpty I]
    (C₀ C₁ : Matrix H H ℂ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (U : Matrix H I ℂ) (Z : Matrix H J ℂ) :
    comparisonMass C₀ C₁ c U Z=(1-c^2)*mass C₁ Z := by
  have ha : 0<1-c^2 := by nlinarith
  have hcore : C149.DualGram.core c (Uᴴ*Z)=(1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
    ext i j
    cases i with
    | inl i => exact isEmptyElim i
    | inr i => cases j with
      | inl j => exact isEmptyElim j
      | inr j => simp [C149.DualGram.core,Matrix.fromBlocks,Matrix.one_apply]
  have hinv : (C149.DRE43GramCompression.gram c (Uᴴ * Z))⁻¹ =
      (1 - c^2) • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) := by
    rw [C149.DRE43GramCompression.gram, hcore,
      C149.PhysicalHS.inv_real_smul isUnit_one (inv_ne_zero ha.ne')]
    simp
  rw [comparisonMass,hinv,Matrix.mul_smul,Matrix.mul_one,rTr_smul,comparisonWeight_trace]
  have hz : mass C₀ U=0 := by simp [mass_eq_compressed_trace,rTr,Matrix.trace]
  rw [hz,zero_add]

open C149.DRE44OnePlane C149.OnePlaneScalar

lemma sub_min_eq_positive_part (a b : ℝ) : a-min a b=max (a-b) 0 := by
  by_cases h : b≤a
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  · have hab : a≤b := le_of_not_ge h
    rw [min_eq_left hab,max_eq_right (sub_nonpos.mpr hab),sub_self]

/-- DRE39 (39.16), for the oriented opposite split and crossed caps.
The rate arguments remain RAW: neither is assumed below a noise cap. -/
def twoCutScalar (p q c z g₀ g₁ alpha beta : ℝ) : ℝ :=
  C149.DRE43LocalPhysicalObjective.bValue c z*z*min (min g₀ beta) (min g₁ alpha)+
    (1-c^2)*(mPlus p q z*max (min g₀ beta-min g₁ alpha) 0+
      (z-mPlus p q z)*max (min g₁ alpha-min g₀ beta) 0)

/-- The actual accepted nativeY eigenframe integral equals the literal
DRE39 two-cut scalar. The proof uses actual complex F/W frames, exact opposite
comparison blocks and their inverse-dual masses. It assumes no native-Y identity.
Equal raw/capped rates, zero/positive threshold endpoints and above-cap rates
are all covered. -/
theorem one_plane_nativeY
    (p q t c z g₀ g₁ alpha beta : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 ≤ c) (hc1 : c < 1)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hz : zAngle p q t = z) (hm : kMass p q t = mPlus p q z) :
    nativeY (tau p q) (C0 p q t) c (F p q t) (W p q t)
      (fun _ => g₀) (fun _ => g₁) alpha beta =
      twoCutScalar p q c z g₀ g₁ alpha beta := by
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  have hs := (comparison_split p q t hp hq ht0 ht1).2.2
  have hsub : tau p q-C0 p q t=C1 p q t := by rw [← hs]; abel
  obtain ⟨hs₀,hs₁⟩ := comparison_saturates p q t hp hq ht0 ht1
  obtain ⟨hm₀,hm₁⟩ := frame_masses p q t hp hq hqp ht0 ht1
  have hmass₀ : mass (C0 p q t) (F p q t)=mPlus p q z := by
    rw [mass_eq_compressed_trace,hs₀,← mass_eq_compressed_trace,hm₀,hm]
  have hmass₁ : mass (C1 p q t) (W p q t)=z-mPlus p q z := by
    rw [mass_eq_compressed_trace,hs₁,← mass_eq_compressed_trace,hm₁]
    have hsum : kMass p q t+lMass p q t=z := hz
    linarith
  have hempty : (0 : Matrix (Fin 2) (Fin 0) ℂ)ᴴ*(0 : Matrix (Fin 2) (Fin 0) ℂ)=1 := by
    ext i; exact Fin.elim0 i
  have hboth : frameMass (C0 p q t) (C1 p q t) c (F p q t) (W p q t)=
      C149.DRE43LocalPhysicalObjective.bValue c z*z := by
    rw [frameMass,physical_mass_eq _ _ c hc hc1 _ _ hF hW]
    exact comparison_mass p q t c z hp hq hqp hpq ht0 ht1 hc hc1 hz
  have hsingle₀ : frameMass (C0 p q t) (C1 p q t) c (F p q t)
      (0 : Matrix (Fin 2) (Fin 0) ℂ)=(1-c^2)*mPlus p q z := by
    rw [frameMass,physical_mass_eq _ _ c hc hc1 _ _ hF hempty,
      comparisonMass_empty_right _ _ c hc hc1,hmass₀]
  have hsingle₁ : frameMass (C0 p q t) (C1 p q t) c
      (0 : Matrix (Fin 2) (Fin 0) ℂ) (W p q t)=(1-c^2)*(z-mPlus p q z) := by
    rw [frameMass,physical_mass_eq _ _ c hc hc1 _ _ hempty hW,
      comparisonMass_empty_left _ _ c hc hc1,hmass₁]
  have hy := nativeY_constant_rates (tau p q) (C0 p q t) c hc hc1
    (F p q t) (W p q t) hF hW g₀ g₁ alpha beta hg₀ hg₁ ha hab
  rw [hsub,hboth,hsingle₀,hsingle₁] at hy
  rw [hy]
  unfold twoCutScalar
  have hd₀ := sub_min_eq_positive_part (min g₀ beta) (min g₁ alpha)
  have hd₁ : min g₁ alpha-min (min g₀ beta) (min g₁ alpha)=
      max (min g₁ alpha-min g₀ beta) 0 := by
    rw [min_comm (min g₀ beta) (min g₁ alpha)]
    exact sub_min_eq_positive_part _ _
  rw [hd₀,hd₁]
  ring

/-- Every z in the full closed source interval has one accepted oriented
physical split for which the native-Y identity holds at ALL positive raw rates. -/
theorem exists_oriented_nativeY
    (p q c alpha beta z : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) :
    ∃ t : ℝ, 0≤t ∧ t≤1/2 ∧ zAngle p q t=z ∧ kMass p q t=mPlus p q z ∧
      ∀ g₀ g₁ : ℝ, 0<g₀ → 0<g₁ →
        nativeY (tau p q) (C0 p q t) c (F p q t) (W p q t)
          (fun _ => g₀) (fun _ => g₁) alpha beta =
          twoCutScalar p q c z g₀ g₁ alpha beta := by
  obtain ⟨t,ht0,htHalf,hz,hm⟩ := exists_oriented_angle p q z hp hq hqp hpq hzlo hzhi
  refine ⟨t,ht0,htHalf,hz,hm,?_⟩
  intro g₀ g₁ hg₀ hg₁
  exact one_plane_nativeY p q t c z g₀ g₁ alpha beta hp hq hqp hpq ht0
    (by linarith) hc hc1 hg₀ hg₁ ha hab hz hm

/-- First raw-rate branch used by the prescribed-input lower construction. -/
theorem twoCutScalar_equal (p q c z gamma alpha beta : ℝ)
    (hg : gamma ≤ alpha) (hab : alpha ≤ beta) :
    twoCutScalar p q c z gamma gamma alpha beta=
      gamma*C149.DRE43LocalPhysicalObjective.bValue c z*z := by
  unfold twoCutScalar
  rw [min_eq_left (hg.trans hab),min_eq_left hg]
  simp only [min_self, sub_self, max_self, mul_zero, add_zero]
  ring

/-- Second raw-rate branch, including arbitrary input padding beyond beta.
Its output increment is capped while its raw input rate remains unbounded. -/
theorem twoCutScalar_padded (p q c z gamma alpha beta : ℝ)
    (hg : alpha ≤ gamma) (hab : alpha ≤ beta) :
    twoCutScalar p q c z gamma alpha alpha beta=
      alpha*C149.DRE43LocalPhysicalObjective.bValue c z*z+
        (1-c^2)*mPlus p q z*(min gamma beta-alpha) := by
  have hr : alpha ≤ min gamma beta := le_min hg hab
  unfold twoCutScalar
  rw [min_self,min_eq_right hr,max_eq_left (sub_nonneg.mpr hr),
    max_eq_right (sub_nonpos.mpr hr)]
  ring


end C149.DRE44.OnePlaneNativeY
