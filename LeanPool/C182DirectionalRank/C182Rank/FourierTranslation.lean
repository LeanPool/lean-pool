/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative

/-! The true Haar-volume unitary L² Fourier translation equation. The forward
sign for x ↦ f(x+s) is +2πi⟪ξ,s⟫. This is not a pointwise formula on
arbitrary L² representatives: its output is an almost-everywhere equality. -/

@[expose] public section
noncomputable section
namespace C182Rank
open MeasureTheory FourierTransform SchwartzMap
open scoped Real FourierTransform ENNReal
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Complex L² space with respect to the volume measure. -/
abbrev SpatialL2 (Y : Type*) [MeasureSpace Y] : Type _ := ↥(Lp ℂ 2 (volume : Measure Y))

/-- Linear isometry induced by the spatial translation `x ↦ x + s`. -/
def spatialShiftL2 (s : X) : SpatialL2 X →ₗᵢ[ℂ] SpatialL2 X :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : X => x+s) (measurePreserving_add_right volume s)

theorem spatialShiftL2_ae (s : X) (f : SpatialL2 X) :
    ((spatialShiftL2 s f) : X → ℂ) =ᵐ[volume] fun x => f (x+s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume s)

/-- Fourier phase `exp(2π i ⟪ξ, s⟫)` for translation by `s`. -/
def translationPhase (s ξ : X) : ℂ := Complex.exp ((((2*Real.pi*inner ℝ ξ s) : ℝ) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem translationPhase_norm (s ξ : X) : ‖translationPhase s ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem translationPhase_continuous (s : X) : Continuous (translationPhase s) := by
  unfold translationPhase
  fun_prop

theorem C182PortInternal_C182Rank_FourierTranslation_phase_memLp (s : X) {g : X → ℂ} (hg : MemLp g
    2 (volume : Measure X)) :
    MemLp (fun ξ => translationPhase s ξ * g ξ) 2 (volume : Measure X) := by
  refine hg.congr_norm ((translationPhase_continuous s).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards with ξ
  simp [translationPhase_norm]

/-- L² class obtained by multiplying by the translation phase at each frequency. -/
def frequencyPhaseField (s : X) (f : SpatialL2 X) : SpatialL2 X :=
  (C182PortInternal_C182Rank_FourierTranslation_phase_memLp s (Lp.memLp f)).toLp _

private theorem phaseFun_ae (s : X) (f : SpatialL2 X) :
    (frequencyPhaseField s f : X →
        ℂ) =ᵐ[volume] fun ξ => translationPhase s ξ * f ξ :=
  (C182PortInternal_C182Rank_FourierTranslation_phase_memLp s (Lp.memLp f)).coeFn_toLp

/-- Frequency-space linear isometry given by multiplication by the unit translation phase. -/
def frequencyPhaseL2 (s : X) : SpatialL2 X →ₗᵢ[ℂ] SpatialL2 X where
  toFun := frequencyPhaseField s
  map_add' f g := by
    apply Lp.ext
    filter_upwards [phaseFun_ae s (f+g),phaseFun_ae s f,phaseFun_ae s g,
      Lp.coeFn_add f g,Lp.coeFn_add (frequencyPhaseField s
          f) (frequencyPhaseField s g)] with ξ hfg hf hg ha hb
    rw [hfg,hb,ha]
    simp only [Pi.add_apply,hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [phaseFun_ae s (c • f),phaseFun_ae s f,Lp.coeFn_smul c f,
        Lp.coeFn_smul c (frequencyPhaseField s f)]
      with ξ hh hf ha hb
    rw [hh,RingHom.id_apply,hb,ha]
    simp only [Pi.smul_apply,hf,smul_eq_mul]
    ring
  norm_map' f := by
    have he : ∀ᵐ ξ ∂(volume : Measure X), ‖frequencyPhaseField s
        f ξ‖ = ‖f ξ‖ := by
      filter_upwards [phaseFun_ae s f] with ξ hξ
      simp [hξ,translationPhase_norm]
    change ‖frequencyPhaseField s f‖ = ‖f‖
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.le)))
      (Lp.norm_le_norm_of_ae_le (he.mono (fun _ h => h.ge)))

theorem frequencyPhaseL2_ae (s : X) (f : SpatialL2 X) :
    (frequencyPhaseL2 s f : X → ℂ) =ᵐ[volume] fun ξ => translationPhase s ξ * f ξ := phaseFun_ae s f

private theorem classical_inverse_phase (s : X) (g : X → ℂ) (x : X) :
    (𝓕⁻ (fun ξ => translationPhase s ξ * g ξ) : X → ℂ) x = (𝓕⁻ g : X → ℂ) (x+s) := by
  simp only [Real.fourierInv_eq',smul_eq_mul,translationPhase,inner_add_right]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem spatialShift_fourierInv_on_integrable (s : X) {g : X → ℂ}
    (h₁ : Integrable g) (h₂ : MemLp g 2 (volume : Measure X)) :
    spatialShiftL2 s (𝓕⁻ (h₂.toLp g)) = 𝓕⁻ (frequencyPhaseL2 s (h₂.toLp g)) := by
  let q (ξ : X) := translationPhase s ξ * g ξ
  have hq₁ : Integrable q := by
    apply h₁.bdd_mul (c := 1) (translationPhase_continuous s).aestronglyMeasurable
    exact ae_of_all _ (fun ξ => (translationPhase_norm s ξ).le)
  have hq₂ : MemLp q 2 (volume : Measure X) :=
    C182PortInternal_C182Rank_FourierTranslation_phase_memLp s h₂
  have hrep : frequencyPhaseL2 s (h₂.toLp g) = hq₂.toLp q := by
    apply Lp.ext
    filter_upwards [frequencyPhaseL2_ae s (h₂.toLp g),h₂.coeFn_toLp,hq₂.coeFn_toLp] with ξ ha hb hc
    rw [ha,hb,hc]
  rw [hrep]
  apply Lp.ext
  have hp := (measurePreserving_add_right (volume : Measure X) s).quasiMeasurePreserving
  filter_upwards [spatialShiftL2_ae s (𝓕⁻ (h₂.toLp g)),
    hp.ae (unitary_eq_classical_inverse_ae h₁ h₂),
    unitary_eq_classical_inverse_ae hq₁ hq₂] with x ha hb hc
  rw [ha,hb,hc]
  exact (classical_inverse_phase s g x).symm

theorem spatialShift_fourierInv (s : X) (g : SpatialL2 X) :
    spatialShiftL2 s (𝓕⁻ g) = 𝓕⁻ (frequencyPhaseL2 s g) := by
  refine DenseRange.induction_on
    (p := fun g : SpatialL2 X => spatialShiftL2 s (𝓕⁻ g) = 𝓕⁻ (frequencyPhaseL2 s g))
    (SchwartzMap.denseRange_toLpCLM (E := X) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) g ?_ ?_
  · exact isClosed_eq ((spatialShiftL2 s).continuous.comp continuous_fourierInv)
      (continuous_fourierInv.comp (frequencyPhaseL2 s).continuous)
  intro a
  change spatialShiftL2 s (𝓕⁻ (a.toLp 2 volume)) =
    𝓕⁻ (frequencyPhaseL2 s (a.toLp 2 volume))
  rw [SchwartzMap.toLp_of_ne_zero a (p := 2) (by norm_num)]
  exact spatialShift_fourierInv_on_integrable s a.integrable (a.memLp 2 (by norm_num) volume)

theorem fourier_spatialShift (s : X) (f : SpatialL2 X) :
    (𝓕 (spatialShiftL2 s f) : SpatialL2 X) = frequencyPhaseL2 s (𝓕 f) := by
  have h := congrArg (fun w : SpatialL2 X => (𝓕 w : SpatialL2 X))
    (spatialShift_fourierInv s (𝓕 f))
  simpa only [fourierInv_fourier_eq,fourier_fourierInv_eq] using h

theorem fourier_spatialShift_ae (s : X) (f : SpatialL2 X) :
    ((𝓕 (spatialShiftL2 s f) : SpatialL2 X) : X → ℂ) =ᵐ[volume]
      fun ξ => translationPhase s ξ * (𝓕 f : SpatialL2 X) ξ := by
  rw [fourier_spatialShift]
  exact frequencyPhaseL2_ae s (𝓕 f)

end C182Rank
