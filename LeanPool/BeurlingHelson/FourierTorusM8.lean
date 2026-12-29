/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierTorusLine
public import LeanPool.BeurlingHelson.FourierExactSeriesTransfer
public import LeanPool.BeurlingHelson.FourierGlobalDefect
public import LeanPool.BeurlingHelson.FourierCircleCoefficients

/-! # Spectral measures for real-frequency series -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierTorusM8
open MeasureTheory UnitAddTorus FourierHitCover FourierGlobalDefect FourierDiagonalInduction
open FourierMeasureTransfer FourierTorusLine FourierM8Exponent FourierCircleCoefficients
open scoped BigOperators ENNReal
/-- The unit circle carries its normalized Haar measure. -/
local instance haarMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Countable ι] [Nonempty ι]

/-- The discrete measure with mass `‖c k‖` at each frequency `f k`. -/
def realSpectralMeasure (c : ι → ℂ) (f : ι → ℝ) : Measure ℝ :=
  Measure.sum (fun k : ι=> ENNReal.ofReal ‖c k‖ • Measure.dirac (f k))

/-- The unit phase of the coefficient at a preimage of `x` under `f`, and zero outside the range of
`f`. -/
def realSpectralPhase (c : ι → ℂ) (f : ι → ℝ) (x : ℝ) : ℂ := by
  classical
  exact if x ∈ Set.range f then c (Function.invFun f x) / (‖c (Function.invFun f x)‖:ℂ) else 0

theorem realSpectralPhase_measurable (c : ι → ℂ) (f : ι → ℝ) : Measurable
    (realSpectralPhase c f) := by
  apply Measurable.measurable_of_countable_ne (measurable_const (a:=(0:ℂ)))
  exact (Set.countable_range f).mono (fun x hx=>by
    by_contra h
    exact hx (by simp [realSpectralPhase,h]))

omit [Countable ι] in
theorem realSpectralPhase_norm (c : ι → ℂ) (f : ι → ℝ) (x : ℝ) : ‖realSpectralPhase c f x‖≤1 := by
  classical
  unfold realSpectralPhase
  split
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : ‖c (Function.invFun f x)‖=0
    · simp [h]
    · rw [div_self h]
  · simp

omit [Countable ι] [Nonempty ι] in
theorem realSpectralMeasure_mass (c : ι → ℂ) (f : ι → ℝ) (hs : Summable (fun k => ‖c k‖)) :
    realSpectralMeasure c f Set.univ=ENNReal.ofReal (∑' k,‖c k‖) := by
  rw [realSpectralMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) hs).symm

omit [Countable ι] [Nonempty ι] in
theorem realSpectralMeasure_finite (c : ι → ℂ) (f : ι → ℝ) (hs : Summable (fun k => ‖c k‖)) :
    IsFiniteMeasure (realSpectralMeasure c f) :=
  ⟨by rw [realSpectralMeasure_mass c f hs]; exact ENNReal.ofReal_lt_top⟩

theorem realSpectralMeasure_transform (c : ι → ℂ) (f : ι → ℝ) (hf : Function.Injective f) (t : ℝ) :
    maskedFourier (realSpectralMeasure c f) (realSpectralPhase c f) (fun _=>1) t =
      ∑' k,c k*χ t (f k) := by
  classical
  unfold maskedFourier realSpectralMeasure
  rw [integral_sum_dirac (fun _=>ENNReal.ofReal_ne_top)]
  congr with k
  simp only [ENNReal.toReal_ofReal (norm_nonneg _),Complex.real_smul,mul_one,
    realSpectralPhase,Set.mem_range_self,ite_true, Function.leftInverse_invFun hf k]
  by_cases h : c k=0
  · simp [h]
  · have hn : (‖c k‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

theorem real_frequency_bound (c : ι → ℂ) (f : ι → ℝ) (hf : Function.Injective f)
    (hs : Summable (fun k => ‖c k‖)) (p : ℝ → ℝ) (hp : UniformContinuous p)
    (he : ∀ t, phaseExp (p t) = ∑' k, c k * χ t (f k)) :
    ∀ t,Real.log (2+phaseDefect p t)≤realLineConstant*(∑' k,‖c k‖)^8*(Real.log
        (2*(∑' k,‖c k‖)))^2 := by
  let ν := realSpectralMeasure c f
  let : IsFiniteMeasure ν := realSpectralMeasure_finite c f hs
  let M := ∑' k,‖c k‖
  have hn : ∀ k,‖c k*χ 0 (f k)‖=‖c k‖ := by intro k; rw [norm_mul,χ_norm,mul_one]
  have hsum : Summable (fun k=>‖c k*χ 0 (f k)‖) := by simpa only [hn] using hs
  have hM : 1≤M := by
    have hh := norm_tsum_le_tsum_norm hsum
    rw [←he 0] at hh
    unfold phaseExp at hh
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_self,Real.exp_zero,hn] at hh
    exact hh
  have hMass : ν Set.univ≤ENNReal.ofReal M := le_of_eq (realSpectralMeasure_mass c f hs)
  apply real_line_m8 ν M p hM hMass (realSpectralPhase c f) (realSpectralPhase_measurable c f)
      (realSpectralPhase_norm c f) hp
  intro x
  rw [realSpectralMeasure_transform c f hf,he]

variable {d : Type*} [Fintype d]

theorem line_chi (v : d → ℝ) (n : d → ℤ) (x : ℝ) :
    mFourier n (line v x) = χ x (2*Real.pi*frequency v n) := by
  rw [line_fourier]
  unfold χ phaseExp
  push_cast
  congr 1
  ring

theorem torus_series_identity (f : C(UnitAddTorus d, ℂ)) (v : d → ℝ)
    (hs : Summable (fun k => ‖mFourierCoeff f k‖)) (x : ℝ) :
    f (line v x)=∑' k,mFourierCoeff f k*χ x (2*Real.pi*frequency v k) := by
  have hh := (hasSum_mFourier_series_apply_of_summable (f:=f) hs.of_norm (line v x)).tsum_eq.symm
  simpa only [smul_eq_mul,line_chi] using hh

omit [Fintype d] in
theorem line_continuous (v : d → ℝ) : Continuous (line v) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' 1).comp (continuous_id.mul continuous_const)

omit [Fintype d] in
theorem line_uniformContinuous (v : d → ℝ) : UniformContinuous (line v) := by
  let hom : ℝ→+UnitAddTorus d :=
      { toFun := line v, map_zero' := line_zero v, map_add' := line_add v }
  exact uniformContinuous_of_continuousAt_zero hom
      (show ContinuousAt (line v) 0 from (line_continuous v).continuousAt)

omit [Fintype d] in
theorem torus_pullback_nonaffine (p : C(UnitAddTorus d, ℝ)) (v : d → ℝ)
    (hd : DenseRange (line v)) (hn : ¬∃ b : ℝ,∀ x,p x=b) :
    ¬∃ a b : ℝ,∀ t,p (line v t)=a*t+b := by
  rintro ⟨a,b,hab⟩
  have hR : BddAbove (Set.range p) := (isCompact_range p.continuous).bddAbove
  obtain ⟨B,hB⟩ := hR
  have ha : a=0 := by
    by_contra hne
    let t := (B+1-b)/a
    have hh := hB (Set.mem_range_self (line v t))
    rw [hab] at hh
    have ht : a*t+b=B+1 := by dsimp [t]; field_simp; ring
    rw [ht] at hh
    linarith
  apply hn
  refine ⟨b,?_⟩
  have hc : IsClosed {x : UnitAddTorus d | p x=b} := isClosed_eq p.continuous continuous_const
  have hsub : Set.range (line v) ⊆ {x : UnitAddTorus d | p x=b} := by
    rintro x ⟨t,rfl⟩
    simp [hab,ha]
  have h := closure_minimal hsub hc
  rw [hd.closure_range] at h
  exact fun x=>h (Set.mem_univ x)

theorem finite_torus_every_power (r : ℕ) (p : C(UnitAddTorus (Fin r), ℝ))
    (f : C(UnitAddTorus (Fin r), ℂ)) (hlift : ∀ x, phaseExp (p x) = f x)
    (hn : ¬∃ b : ℝ,∀ x,p x=b) :
    ∃ D>0,∀ n : ℕ, Summable (fun k=>‖mFourierCoeff (f^n) k‖) →
      Real.exp 1≤Real.log (2+(n:ℝ)*D) →
      Real.log (2+(n:ℝ)*D)/(4*realLineConstant*(Real.log (Real.log (2+(n:ℝ)*D)))^2)≤
        (∑' k,‖mFourierCoeff (f^n) k‖)^8 := by
  let v := finiteDirection r
  let q : ℝ→ℝ := fun t=>p (line v t)
  have hq : UniformContinuous q := (CompactSpace.uniformContinuous_of_continuous p.continuous).comp
      (line_uniformContinuous v)
  have hna := torus_pullback_nonaffine p v (finiteDirection_dense r) hn
  obtain ⟨t,ht⟩ := nonaffine_positive_defect q hq hna
  refine ⟨phaseDefect q t,ht,?_⟩
  intro n hs hLarge
  let c : (Fin r→ℤ)→ℂ := mFourierCoeff (f^n)
  let F : (Fin r→ℤ)→ℝ := fun k=>2*Real.pi*frequency v k
  have hF : Function.Injective F := by
    intro k l he
    apply independent_frequency_injective v (finiteDirection_independent r)
    exact mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) he
  have H : ∀ x,phaseExp ((n:ℝ)*q x)=∑' k,c k*χ x (F k) := by
    intro x
    rw [phaseExp_nsmul,show phaseExp (q x)=f (line v x) from hlift _,←ContinuousMap.pow_apply]
    exact torus_series_identity (f^n) v hs x
  have he := real_frequency_bound c F hF hs _ (uniform_scaled q hq (n:ℝ)) H t
  rw [defect_scale q hq,abs_of_nonneg (Nat.cast_nonneg n)] at he
  have hM : 1≤∑' k,‖c k‖ := by
    have hnorm : ∀ k, ‖c k*χ 0 (F k)‖=‖c k‖ := by intro k; rw [norm_mul,χ_norm,mul_one]
    have hh := norm_tsum_le_tsum_norm (show Summable (fun k=>‖c k*χ 0 (F k)‖) by
        simpa only [hnorm,c,ContinuousMap.coe_pow] using hs)
    rw [←H 0] at hh
    unfold phaseExp at hh
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,mul_zero,zero_mul,sub_self,Real.exp_zero,hnorm] at hh
    exact hh
  exact invert_m8 _ _ _ hM realLineConstant_ge_one hLarge he

end FourierTorusM8

end
end FourierBank
