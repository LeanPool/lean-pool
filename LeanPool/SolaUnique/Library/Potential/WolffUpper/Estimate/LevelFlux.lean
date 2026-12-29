/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.TestingAndLocalBounds
public import LeanPool.SolaUnique.Library.Potential.WolffUpper.Estimate.SobolevLevelBounds
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# Flux and supremum bounds for the level increment

The clipped test bounds the flux from below. Local supremum and
annular energy estimates control the flux on the shell.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ENNReal ContDiff

/-- A choice of a small `δ ∈ (0, 1)` with `δ^e ≤ T₁` and `δ^f ≤ T₂, T₃`. -/
theorem WU2_exists_small {e f T₁ T₂ T₃ : ℝ} (he : 0 < e) (hf : 0 < f) (h₁ : 0 < T₁)
    (h₂ : 0 < T₂) (h₃ : 0 < T₃) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ^ e ≤ T₁ ∧ δ ^ f ≤ T₂ ∧ δ ^ f ≤ T₃ := by
  set δ := min (1 / 2) (min (T₁ ^ (1 / e)) (min (T₂ ^ (1 / f)) (T₃ ^ (1 / f)))) with hδ
  have hpos : 0 < δ := lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos h₁ _)
    (lt_min (Real.rpow_pos_of_pos h₂ _) (Real.rpow_pos_of_pos h₃ _)))
  have hroot : ∀ {T g : ℝ}, 0 < T → 0 < g → δ ≤ T ^ (1 / g) → δ ^ g ≤ T := by
    intro T g hT hg hle
    calc δ ^ g ≤ (T ^ (1 / g)) ^ g := Real.rpow_le_rpow hpos.le hle hg.le
      _ = T := by rw [← Real.rpow_mul hT.le, one_div_mul_cancel hg.ne', Real.rpow_one]
  refine ⟨δ, hpos, (min_le_left _ _).trans_lt (by norm_num), hroot h₁ he ?_, hroot h₂ hf ?_,
    hroot h₃ hf ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- The band function lies in `[0, 1]`. -/
theorem WU2_band_bounds {a a' t : ℝ} (h : a < a') :
    0 ≤ (max (t - a) 0 - max (t - a') 0) / (a' - a) ∧
      (max (t - a) 0 - max (t - a') 0) / (a' - a) ≤ 1 := by
  have hΔ : 0 < a' - a := by linarith
  constructor
  · refine div_nonneg ?_ hΔ.le
    rcases le_total t a' with h1 | h1
    · rw [max_eq_right (by linarith : t - a' ≤ 0)]
      simp
    · rw [max_eq_left (by linarith : 0 ≤ t - a), max_eq_left (by linarith : 0 ≤ t - a')]
      linarith
  · rw [div_le_one hΔ]
    rcases le_total t a with h1 | h1
    · rw [max_eq_right (by linarith : t - a ≤ 0), max_eq_right (by linarith : t - a' ≤ 0)]
      linarith
    rcases le_total t a' with h2 | h2
    · rw [max_eq_left (by linarith : 0 ≤ t - a), max_eq_right (by linarith : t - a' ≤ 0)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ t - a), max_eq_left (by linarith : 0 ≤ t - a')]
      linarith

/-- `len(G)^p` is integrable when `G ∈ Lᵖ`. -/
theorem WU2_integrable_len_rpow {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} (hp : 0 < p)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLp G (ENNReal.ofReal p) μ) :
    Integrable (fun y => len (G y) ^ p) μ := by
  have h1 := (PLaplace.memLp_len hG).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top
  refine h1.congr (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (PLaplace.len_nonneg _)]

/-- The gradient of a smooth function vanishes where the function is locally constant. -/
theorem WU2_fderiv_eq_zero_of_eventually {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
    {c : ℝ} (h : φ =ᶠ[𝓝 y] fun _ => c) : fderiv ℝ φ y = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply c

private theorem WU2_fderiv_pow {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (m : ℕ)
    (y : Fin n → ℝ) : (fun i => fderiv ℝ (fun y => φ y ^ m) y (Pi.single i 1)) =
      ((m : ℝ) * φ y ^ (m - 1)) • (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
  have h := fderiv_pow (𝕜 := ℝ) (f := φ) m (hφ y)
  funext i
  change fderiv ℝ (φ ^ m) y (Pi.single i 1) = _
  rw [h]
  simp [nsmul_eq_mul]

/-- Integration of a pointwise lower bound by a combination of three terms. -/
private theorem WU2_integral_combination_le {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {F₁ F₂ F₃ F : (Fin n → ℝ) → ℝ} {c₁ c₂ c₃ : ℝ} (h₁ : Integrable F₁ μ) (h₂ : Integrable F₂ μ)
    (h₃ : Integrable F₃ μ) (hF : Integrable F μ)
    (h : ∀ᵐ y ∂μ, c₁ * F₁ y - c₂ * F₂ y - c₃ * F₃ y ≤ F y) :
    c₁ * ∫ y, F₁ y ∂μ - c₂ * ∫ y, F₂ y ∂μ - c₃ * ∫ y, F₃ y ∂μ ≤ ∫ y, F y ∂μ := by
  have i₁ : Integrable (fun y => c₁ * F₁ y) μ := h₁.const_mul _
  have i₂ : Integrable (fun y => c₂ * F₂ y) μ := h₂.const_mul _
  have i₃ : Integrable (fun y => c₃ * F₃ y) μ := h₃.const_mul _
  have i₁₂ : Integrable (fun y => c₁ * F₁ y - c₂ * F₂ y) μ := i₁.sub i₂
  have i₁₂₃ : Integrable (fun y => c₁ * F₁ y - c₂ * F₂ y - c₃ * F₃ y) μ := i₁₂.sub i₃
  have h' := integral_mono_ae i₁₂₃ hF h
  rwa [integral_sub i₁₂ i₃, integral_sub i₁ i₂, integral_const_mul, integral_const_mul,
    integral_const_mul] at h'

section WU2LevelFlux

variable {n : ℕ} {p ν Λ : ℝ} (hp1 : 1 < p) (hν : 0 < ν) (hΛ : 0 < Λ) {mm : ℕ}
    (hpm : p ≤ mm) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {B4 : TopologicalSpace.Opens (Fin n → ℝ)} (hb : Positive.StructureOn B4 p ν Λ b)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKB4 : K ⊆ (B4 : Set (Fin n → ℝ)))
    {v : (Fin n → ℝ) → ℝ} {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hjet : MemSobolevLoc B4 p hp1.le v Gv) {μ₀ : ℝ}
    (hmass : ∀ (ψ : (Fin n → ℝ) → ℝ) (Ψ : (Fin n → ℝ) → (Fin n → ℝ)), (∀ y, 0 ≤ ψ y) →
      (∀ y, ψ y ≤ 1) → (∀ y, y ∉ K → ψ y = 0) → (∀ y, y ∉ K → Ψ y = 0) →
      LocallyIntegrable ψ volume → MemLp Ψ (ENNReal.ofReal p) volume →
      HasWeakGradient B4 ψ Ψ →
      ∫ y in (B4 : Set (Fin n → ℝ)), dot (b y (Gv y)) (Ψ y) ≤ μ₀)

include hp1 hν hΛ hpm hb hK hKB4 hvm hjet hmass

/-- The flux inequality of the level step: testing the mass bound with `ψ = φ^mm V`,
`V = ((v - a)₊ - (v - a')₊)/(a' - a)`, and the pointwise bound `WU2_pointwise`, integrated. -/
theorem WU2_level_flux
    {φ : (Fin n → ℝ) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφt : tsupport φ ⊆ K)
    (hφ0 : ∀ y, 0 ≤ φ y) (hφ1 : ∀ y, φ y ≤ 1) {L : ℝ}
    (hφL : ∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ L) {a a' : ℝ} (hΔ : a < a') :
    Integrable (fun y => φ y ^ mm * len ((1 / (a' - a)) •
        ((if a < v y then Gv y else 0) - (if a' < v y then Gv y else 0))) ^ p)
        (volume.restrict (B4 : Set (Fin n → ℝ))) ∧
      Integrable (fun y => (if a < v y then (1 : ℝ) else 0) *
        len (fun i => fderiv ℝ φ y (Pi.single i 1)) ^ p)
        (volume.restrict (B4 : Set (Fin n → ℝ))) ∧
      Integrable (fun y => len (if a' < v y then Gv y else 0) ^ (p - 1) *
        len (fun i => fderiv ℝ φ y (Pi.single i 1)))
        (volume.restrict (B4 : Set (Fin n → ℝ))) ∧
      ν * (a' - a) ^ (p - 1) / 2 * (∫ y in (B4 : Set (Fin n → ℝ)), φ y ^ mm *
          len ((1 / (a' - a)) •
            ((if a < v y then Gv y else 0) - (if a' < v y then Gv y else 0))) ^ p) -
        (2 / ν) ^ (p - 1) * (Λ * mm) ^ p * (a' - a) ^ (p - 1) *
          (∫ y in (B4 : Set (Fin n → ℝ)), (if a < v y then (1 : ℝ) else 0) *
            len (fun i => fderiv ℝ φ y (Pi.single i 1)) ^ p) -
        Λ * mm * (∫ y in (B4 : Set (Fin n → ℝ)), len (if a' < v y then Gv y else 0) ^ (p - 1) *
          len (fun i => fderiv ℝ φ y (Pi.single i 1))) ≤ μ₀ := by
  have hp0 : 0 < p := by linarith
  have hmm0 : mm ≠ 0 := by
    intro h
    simp [h] at hpm
    linarith
  have hKm : MeasurableSet K := hK.measurableSet
  have hφK : ∀ y, y ∉ K → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hφt h)
  have hDφK : ∀ y, y ∉ K → (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := fun y hy => by
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem hφt hy]
    rfl
  have hDφc : Continuous fun y => (fun i => fderiv ℝ φ y (Pi.single i 1)) :=
    continuous_pi fun i => (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the test function `ψ = φ^mm V`
  obtain ⟨θ, hθdef⟩ : ∃ θ : (Fin n → ℝ) → ℝ, θ = fun y => φ y ^ mm := ⟨_, rfl⟩
  have hθs : ContDiff ℝ ∞ θ := hθdef ▸ hφs.pow mm
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => by rw [hθdef]; exact pow_nonneg (hφ0 y) _
  have hθ1 : ∀ y, θ y ≤ 1 := fun y => by rw [hθdef]; exact pow_le_one₀ (hφ0 y) (hφ1 y)
  have hθK : ∀ y, y ∉ K → θ y = 0 := fun y hy => by
    simp only [hθdef, hφK y hy]
    exact zero_pow hmm0
  have hDθ : ∀ y, (fun i => fderiv ℝ θ y (Pi.single i 1)) =
      ((mm : ℝ) * φ y ^ (mm - 1)) • (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    rw [hθdef]
    exact WU2_fderiv_pow (hφs.differentiable (by simp)) mm
  have hVjet := WU2_band_locJet hp1.le hjet a a'
  obtain ⟨V, hVdef⟩ : ∃ V : (Fin n → ℝ) → ℝ,
      V = fun y => (max (v y - a) 0 - max (v y - a') 0) / (a' - a) := ⟨_, rfl⟩
  obtain ⟨GV, hGVdef⟩ : ∃ GV : (Fin n → ℝ) → (Fin n → ℝ), GV = fun y => (1 / (a' - a)) •
      ((if a < v y then Gv y else 0) - (if a' < v y then Gv y else 0)) := ⟨_, rfl⟩
  rw [← hVdef, ← hGVdef] at hVjet
  have hV01 : ∀ y, 0 ≤ V y ∧ V y ≤ 1 := fun y => by rw [hVdef]; exact WU2_band_bounds hΔ
  have hVm : Measurable V := by
    rw [hVdef]
    exact (((hvm.sub_const a).max measurable_const).sub
      ((hvm.sub_const a').max measurable_const)).div_const _
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : (Fin n → ℝ) → ℝ, ψ = fun y => θ y * V y := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (Fin n → ℝ) → (Fin n → ℝ), Ψ = fun y => θ y • GV y + V y •
      (fun i => fderiv ℝ θ y (Pi.single i 1)) := ⟨_, rfl⟩
  have hW : HasWeakGradient B4 ψ Ψ := by
    rw [hψdef, hΨdef]
    exact PLaplace.hasWeakGradient_smooth_mul hVjet.2.2
      (fun L' hL' hL'Q => PLaplace.integrableOn_of_isCompact hVjet.1 hL' hL'Q) hθs
  have hDθc : Continuous fun y => (fun i => fderiv ℝ θ y (Pi.single i 1)) :=
    continuous_pi fun i => (hθs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDθK : ∀ y, y ∉ K → (fun i => fderiv ℝ θ y (Pi.single i 1)) = 0 := fun y hy => by
    rw [hDθ y, hDφK y hy, smul_zero]
  have hΨK : ∀ y, y ∉ K → Ψ y = 0 := fun y hy => by
    simp only [hΨdef, hθK y hy, hDθK y hy, zero_smul, smul_zero, add_zero]
  have hψK : ∀ y, y ∉ K → ψ y = 0 := fun y hy => by
    simp only [hψdef, hθK y hy, zero_mul]
  -- integrability on `K`
  have hGVK : MemLp GV (ENNReal.ofReal p) (volume.restrict K) :=
    PLaplace.memLp_of_isCompact hVjet.2.1 hK hKB4
  have hGvK : MemLp Gv (ENNReal.ofReal p) (volume.restrict K) :=
    PLaplace.memLp_of_isCompact hjet.2.1 hK hKB4
  have hKfin : volume K < ⊤ := hK.measure_lt_top
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKfin.ne
  obtain ⟨CD, hCD⟩ := hDθc.bounded_above_of_compact_support
    (HasCompactSupport.intro hK fun y hy => hDθK y hy)
  have hΨKm : MemLp Ψ (ENNReal.ofReal p) (volume.restrict K) := by
    rw [hΨdef]
    refine MemLp.add ?_ ?_
    · refine hGVK.norm.mono' (hθs.continuous.aestronglyMeasurable.smul hGVK.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hθ0 y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 y)
    · refine MemLp.of_bound (hVm.aestronglyMeasurable.smul hDθc.aestronglyMeasurable) CD
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hV01 y).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hV01 y).2).trans (hCD y)
  have hΨm : MemLp Ψ (ENNReal.ofReal p) volume := by
    have := PLaplace.memLp_of_vanish Set.univ hKm hΨKm hΨK
    rwa [Measure.restrict_univ] at this
  have hψloc : LocallyIntegrable ψ volume := by
    refine Integrable.locallyIntegrable ?_
    rw [hψdef]
    refine (hθs.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => hθK y hy)).mono'
      (hθs.continuous.aestronglyMeasurable.mul hVm.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hθ0 y) (hV01 y).1)]
    exact mul_le_of_le_one_right (hθ0 y) (hV01 y).2
  -- the mass bound
  have hmass' := hmass ψ Ψ (fun y => by rw [hψdef]; exact mul_nonneg (hθ0 y) (hV01 y).1)
    (fun y => by
      rw [hψdef]
      exact (mul_le_mul (hθ1 y) (hV01 y).2 (hV01 y).1 zero_le_one).trans (by norm_num))
    hψK hΨK hψloc hΨm hW
  -- the pointwise lower bound, integrated
  obtain ⟨Dφ, hDφdef⟩ : ∃ Dφ : (Fin n → ℝ) → (Fin n → ℝ),
      Dφ = fun y i => fderiv ℝ φ y (Pi.single i 1) := ⟨_, rfl⟩
  have hB4m : MeasurableSet (B4 : Set (Fin n → ℝ)) := B4.isOpen.measurableSet
  have hof : ∀ {f : (Fin n → ℝ) → ℝ}, IntegrableOn f K → (∀ y, y ∉ K → f y = 0) →
      Integrable f (volume.restrict (B4 : Set (Fin n → ℝ))) := fun hf h0 =>
    hf.of_forall_sdiff_eq_zero hB4m fun y hy => h0 y hy.2
  have hlenGVp := WU2_integrable_len_rpow hp0 hGVK
  have hlenGvp := WU2_integrable_len_rpow hp0 hGvK
  have hlenDφc : Continuous fun y => len (Dφ y) := by
    rw [hDφdef]
    exact (PLaplace.continuous_len_sub 0).comp hDφc |>.congr fun y => by simp
  have hDφL : ∀ y, len (Dφ y) ≤ L := fun y => by rw [hDφdef]; exact hφL y
  have hDφK' : ∀ y, y ∉ K → Dφ y = 0 := fun y hy => by rw [hDφdef]; exact hDφK y hy
  have iF1 : Integrable (fun y => θ y * len (GV y) ^ p)
      (volume.restrict (B4 : Set (Fin n → ℝ))) := by
    refine hof (hlenGVp.mono' (hθs.continuous.aestronglyMeasurable.mul
      hlenGVp.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)) fun y hy => ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (hθ0 y) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (PLaplace.len_nonneg _) _) (hθ1 y)
    · simp only [hθK y hy, zero_mul]
  have hindm : Measurable fun y => if a < v y then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hvm) measurable_const measurable_const
  have iF2 : Integrable (fun y => (if a < v y then (1 : ℝ) else 0) * len (Dφ y) ^ p)
      (volume.restrict (B4 : Set (Fin n → ℝ))) := by
    refine hof ((integrable_const (L ^ p)).mono' (hindm.aestronglyMeasurable.mul
      (hlenDφc.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)) fun y hy => ?_
    · have h1 : (if a < v y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h0 : 0 ≤ (if a < v y then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (PLaplace.len_nonneg _) _) h1).trans
        (Real.rpow_le_rpow (PLaplace.len_nonneg _) (hDφL y) hp0.le)
    · rw [hDφK' y hy, PLaplace.len_zero, Real.zero_rpow hp0.ne', mul_zero]
  have i1Gv : AEStronglyMeasurable (fun y => if a' < v y then Gv y else 0)
      (volume.restrict K) :=
    PLaplace.aestronglyMeasurable_ite hvm.aestronglyMeasurable hGvK.aestronglyMeasurable a'
  have iF3 : Integrable (fun y => len (if a' < v y then Gv y else 0) ^ (p - 1) * len (Dφ y))
      (volume.restrict (B4 : Set (Fin n → ℝ))) := by
    refine hof ((((integrable_const 1).add hlenGvp).const_mul L).mono'
      (((((PLaplace.continuous_len_sub 0).comp_aestronglyMeasurable i1Gv).congr
        (Eventually.of_forall fun y => by simp)).aemeasurable.pow_const (p -
            1)).aestronglyMeasurable
          |>.mul hlenDφc.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)) fun y hy => ?_
    · have hl0 := PLaplace.len_nonneg (if a' < v y then Gv y else 0)
      have hle : len (if a' < v y then Gv y else 0) ≤ len (Gv y) := by
        split_ifs
        · exact le_rfl
        · rw [PLaplace.len_zero]; exact PLaplace.len_nonneg _
      have hpow : len (if a' < v y then Gv y else 0) ^ (p - 1) ≤ 1 + len (Gv y) ^ p := by
        rcases le_total (len (if a' < v y then Gv y else 0)) 1 with h | h
        · have := Real.rpow_le_one hl0 h (by linarith : (0 : ℝ) ≤ p - 1)
          linarith [Real.rpow_nonneg (PLaplace.len_nonneg (Gv y)) p]
        · calc len (if a' < v y then Gv y else 0) ^ (p - 1)
              ≤ len (if a' < v y then Gv y else 0) ^ p :=
                Real.rpow_le_rpow_of_exponent_le h (by linarith)
            _ ≤ len (Gv y) ^ p := Real.rpow_le_rpow hl0 hle hp0.le
            _ ≤ 1 + len (Gv y) ^ p := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hl0 _) (PLaplace.len_nonneg _))]
      calc len (if a' < v y then Gv y else 0) ^ (p - 1) * len (Dφ y)
          ≤ (1 + len (Gv y) ^ p) * L :=
            mul_le_mul hpow (hDφL y) (PLaplace.len_nonneg _)
              (by linarith [Real.rpow_nonneg (PLaplace.len_nonneg (Gv y)) p])
        _ = L * (1 + len (Gv y) ^ p) := by ring
    · rw [hDφK' y hy, PLaplace.len_zero, mul_zero]
  have hbGK : MemLp (fun y => b y (Gv y)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict K) :=
    PLaplace.memLp_flux_on_compact hb hΛ.le hjet.2.1 hK hKB4
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have iDot : Integrable (fun y => dot (b y (Gv y)) (Ψ y))
      (volume.restrict (B4 : Set (Fin n → ℝ))) :=
    hof (PLaplace.integrable_dot hbGK hΨKm) fun y hy => by rw [hΨK y hy, PLaplace.dot_zero]
  have hpt : ∀ᵐ y ∂(volume.restrict (B4 : Set (Fin n → ℝ))),
      ν * (a' - a) ^ (p - 1) / 2 * (θ y * len (GV y) ^ p) -
        (2 / ν) ^ (p - 1) * (Λ * mm) ^ p * (a' - a) ^ (p - 1) *
          ((if a < v y then (1 : ℝ) else 0) * len (Dφ y) ^ p) -
        Λ * mm * (len (if a' < v y then Gv y else 0) ^ (p - 1) * len (Dφ y)) ≤
        dot (b y (Gv y)) (Ψ y) := by
    filter_upwards [hb.2.2] with y hy
    have hΨy : Ψ y = φ y ^ mm • GV y + V y • (((mm : ℝ) * φ y ^ (mm - 1)) • Dφ y) := by
      rw [hΨdef, hDφdef]
      simp only
      rw [hDθ y, hθdef]
    rw [hΨy, hθdef, hGVdef, hVdef]
    exact WU2_pointwise (m := mm) (t := v y) hp1 hpm hν hΛ.le hΔ (hφ0 y) (hφ1 y)
      (hy (Gv y)).1 (hy (Gv y)).2
  have h := WU2_integral_combination_le iF1 iF2 iF3 iDot hpt
  subst hθdef hGVdef hDφdef
  exact ⟨iF1, iF2, iF3, h.trans hmass'⟩

end WU2LevelFlux

/-- The supremum bound of the level step on the closed annulus `13ρ/12 ≤ |y - x| ≤ 17ρ/12`: the
local `L^q`–`L^∞` bound on the balls `B(y, ρ/30)`, the reverse Hölder bound on `{v > a'}`, and the
weak Harnack mean bound give `(v - a')₊ ≤ C_q 30^{n/q} C_Z δ^{(1-q)/q} m`. -/
theorem WU2_level_sup {n : ℕ} {p κ q Cq CZ ν : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCq : 1 ≤ Cq)
    (hCZ : 1 ≤ CZ) (hν : 0 < ν)
    (hsupb : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), Positive.IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
            ((Cq * (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) :
              ℝ) : EReal))
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {A : TopologicalSpace.Opens (Fin n → ℝ)}
    (hAann : ∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ)))
    (hbA : Positive.StructureOn A p ν (κ * ν) b) {v : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hsubA : Positive.IsSubsolution A p b v Gv) {a' M m δ : ℝ} (hm0 : 0 ≤ m) (hδ0 : 0 < δ)
    (ha'M : M ≤ a')
    (hZint : IntegrableOn (fun y => max (v y - M) 0) (euclidBall x (2 * ρ) : Set (Fin n → ℝ))
      volume)
    (hm'avg : ⨍ y in (euclidBall x (2 * ρ) : Set (Fin n → ℝ)), max (v y - M) 0 ≤ CZ * m)
    (hvolS : volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) ≤
      δ * volume.real (euclidBall x (2 * ρ) : Set (Fin n → ℝ))) :
    ∀ᵐ z ∂(volume.restrict {y | 13 * ρ / 12 ≤ len (y - x) ∧ len (y - x) ≤ 17 * ρ / 12}),
      max (v z - a') 0 ≤ Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ * δ ^ ((1 - q) / q) * m := by
  obtain ⟨B2, hB2⟩ : ∃ B2 : TopologicalSpace.Opens (Fin n → ℝ), B2 = euclidBall x (2 * ρ) :=
    ⟨_, rfl⟩
  rw [← hB2] at hZint hm'avg hvolS
  obtain ⟨Vb, hVbdef⟩ : ∃ Vb : ℝ,
      Vb = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨_, rfl⟩
  have hVb : 0 < Vb := hVbdef ▸ WU2_unitBall_pos n
  have hmemB : ∀ (s : ℝ) (y : Fin n → ℝ), y ∈ (euclidBall x s : Set (Fin n → ℝ)) ↔
      len (y - x) < s := fun s y => Iff.rfl
  set A2 : Set (Fin n → ℝ) := {y | 13 * ρ / 12 ≤ len (y - x) ∧ len (y - x) ≤ 17 * ρ / 12}
    with hA2def
  have hA2c : IsCompact A2 := (PLaplace.isCompact_euclidClosedBall x (17 * ρ /
      12)).of_isClosed_subset
    ((isClosed_le continuous_const (PLaplace.continuous_len_sub x)).inter
      (isClosed_le (PLaplace.continuous_len_sub x) continuous_const)) fun y hy => hy.2
  obtain ⟨w, hwdef⟩ : ∃ w : (Fin n → ℝ) → ℝ, w = fun z => max (v z - a') 0 := ⟨_, rfl⟩
  have hwz : ∀ z, w z = max (v z - a') 0 := fun z => by rw [hwdef]
  have hwm : Measurable w := hwdef ▸ (hvm.sub_const a').max measurable_const
  have hw0 : ∀ z, 0 ≤ w z := fun z => by rw [hwz]; exact le_max_right _ _
  have hwle : ∀ z, w z ≤ max (v z - M) 0 := fun z => by
    rw [hwz]
    exact max_le_max (by linarith) le_rfl
  have hB2fin : volume (B2 : Set (Fin n → ℝ)) < ⊤ := by
    rw [hB2, PLaplace.volume_euclidBall x (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (B2 : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hB2fin.ne
  have hwint : Integrable w (volume.restrict (B2 : Set (Fin n → ℝ))) :=
    hZint.mono' hwm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hw0 z)]
      exact hwle z)
  have hwq : Integrable (fun z => w z ^ q) (volume.restrict (B2 : Set (Fin n → ℝ))) := by
    refine (hwint.add (integrable_const 1)).mono' (hwm.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hw0 z) _)]
    change w z ^ q ≤ w z + 1
    rcases le_total (w z) 1 with h | h
    · have := Real.rpow_le_one (hw0 z) h hq0.le
      linarith [hw0 z]
    · have := Real.rpow_le_rpow_of_exponent_le h hq1.le
      rw [Real.rpow_one] at this
      linarith
  have hVB2e : volume.real (B2 : Set (Fin n → ℝ)) = (2 * ρ) ^ n * Vb := by
    rw [hB2, hVbdef]
    exact PLaplace.volume_real_euclidBall x (by positivity)
  have hVB2 : 0 < volume.real (B2 : Set (Fin n → ℝ)) := by
    rw [hVB2e]
    positivity
  have hCZm : 0 ≤ CZ * m := by
    have : (0 : ℝ) ≤ CZ := by linarith
    positivity
  have hwqI : ∫ z in (B2 : Set (Fin n → ℝ)), w z ^ q ≤
      volume.real (B2 : Set (Fin n → ℝ)) * ((CZ * m) ^ q * δ ^ (1 - q)) := by
    have hwI : ∫ z in (B2 : Set (Fin n → ℝ)), w z ≤
        volume.real (B2 : Set (Fin n → ℝ)) * (CZ * m) := by
      calc ∫ z in (B2 : Set (Fin n → ℝ)), w z
          ≤ ∫ z in (B2 : Set (Fin n → ℝ)), max (v z - M) 0 := integral_mono hwint hZint hwle
        _ = volume.real (B2 : Set (Fin n → ℝ)) *
            ⨍ z in (B2 : Set (Fin n → ℝ)), max (v z - M) 0 := by
            rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hVB2.ne', one_mul]
        _ ≤ volume.real (B2 : Set (Fin n → ℝ)) * (CZ * m) :=
            mul_le_mul_of_nonneg_left hm'avg hVB2.le
    have hS : MeasurableSet {z | a' < v z} := measurableSet_lt measurable_const hvm
    have h1 := WU2_integral_rpow_le (μ := volume.restrict (B2 : Set (Fin n → ℝ))) hq0 hq1 hw0
      hwint hS (measure_lt_top _ _) fun z hz => by
        rw [hwz]
        exact max_eq_right (by
          have : ¬ a' < v z := hz
          linarith [not_lt.1 this])
    have h2 : (volume.restrict (B2 : Set (Fin n → ℝ))).real {z | a' < v z} ≤
        δ * volume.real (B2 : Set (Fin n → ℝ)) := by
      refine le_trans (le_of_eq ?_) hvolS
      rw [measureReal_def, Measure.restrict_apply hS, ← measureReal_def]
    have hI0 : 0 ≤ ∫ z in (B2 : Set (Fin n → ℝ)), w z := integral_nonneg hw0
    calc ∫ z in (B2 : Set (Fin n → ℝ)), w z ^ q
        ≤ (∫ z in (B2 : Set (Fin n → ℝ)), w z) ^ q *
            (volume.restrict (B2 : Set (Fin n → ℝ))).real {z | a' < v z} ^ (1 - q) := h1
      _ ≤ (volume.real (B2 : Set (Fin n → ℝ)) * (CZ * m)) ^ q *
            (δ * volume.real (B2 : Set (Fin n → ℝ))) ^ (1 - q) := by
          gcongr
      _ = volume.real (B2 : Set (Fin n → ℝ)) * ((CZ * m) ^ q * δ ^ (1 - q)) := by
          rw [Real.mul_rpow hVB2.le hCZm, Real.mul_rpow hδ0.le hVB2.le]
          have : volume.real (B2 : Set (Fin n → ℝ)) ^ q *
              volume.real (B2 : Set (Fin n → ℝ)) ^ (1 - q) = volume.real (B2 : Set (Fin n → ℝ))
                  := by
            rw [← Real.rpow_add hVB2, show q + (1 - q) = 1 by ring, Real.rpow_one]
          linear_combination ((CZ * m) ^ q * δ ^ (1 - q)) * this
  have hsubA' : Positive.IsSubsolution A p b (fun z => v z - a') Gv := by
    have := WU2_isSubsolution_add_const hsubA (-a')
    simpa [sub_eq_add_neg] using this
  have hloc : ∀ y ∈ A2, ∀ᵐ z ∂(volume.restrict (euclidBall y (ρ / 30) : Set (Fin n → ℝ))),
      w z ≤ Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ * δ ^ ((1 - q) / q) * m := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hball : {z : Fin n → ℝ | len (z - y) ≤ 2 * (ρ / 30)} ⊆ (A : Set (Fin n → ℝ)) := by
      intro z hz
      have hz' : len (z - y) ≤ 2 * (ρ / 30) := hz
      have h1 := WU2_len_sub_le x y z
      have h2 := WU2_len_sub_le x z y
      rw [WU2_len_sub_comm y z] at h2
      exact hAann z (by linarith only [h2, hz', hy1, hρ]) (by linarith only [h1, hz', hy2, hρ])
    obtain ⟨-, hess⟩ := hsupb A b ν hν hbA (fun z => v z - a') Gv hsubA' y (ρ / 30)
      (by positivity) hball
    have hsmallB : (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)) ⊆ B2 := by
      intro z hz
      have hz' : len (z - y) < 2 * (ρ / 30) := hz
      have h1 := WU2_len_sub_le x y z
      rw [hB2, hmemB]
      linarith only [h1, hz', hy2, hρ]
    have hVy : volume.real (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)) =
        (2 * (ρ / 30)) ^ n * Vb := by
      rw [hVbdef]
      exact PLaplace.volume_real_euclidBall y (by positivity)
    have havg : ⨍ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q ≤
        30 ^ n * ((CZ * m) ^ q * δ ^ (1 - q)) := by
      rw [setAverage_eq, smul_eq_mul]
      have h1 : ∫ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q ≤
          ∫ z in (B2 : Set (Fin n → ℝ)), w z ^ q :=
        setIntegral_mono_set hwq (Eventually.of_forall fun z => Real.rpow_nonneg (hw0 z) _)
          (ae_of_all _ hsmallB)
      have hpos : 0 < volume.real (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)) := by
        rw [hVy]
        positivity
      rw [inv_mul_le_iff₀ hpos]
      calc ∫ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q
          ≤ volume.real (B2 : Set (Fin n → ℝ)) * ((CZ * m) ^ q * δ ^ (1 - q)) := h1.trans hwqI
        _ = volume.real (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)) *
            (30 ^ n * ((CZ * m) ^ q * δ ^ (1 - q))) := by
          rw [hVy, hVB2e, show 2 * ρ = 30 * (2 * (ρ / 30)) by ring, mul_pow]
          ring
    have hval : Cq * (⨍ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q) ^ (1 / q) ≤
        Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ * δ ^ ((1 - q) / q) * m := by
      have hA0 : 0 ≤ ⨍ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q := by
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
          (integral_nonneg fun z => Real.rpow_nonneg (hw0 z) _)
      have h1 := Real.rpow_le_rpow hA0 havg (by positivity : (0 : ℝ) ≤ 1 / q)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hCZm _) (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hCZm, mul_one_div_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul hδ0.le,
        mul_one_div] at h1
      have hCq0 : (0 : ℝ) ≤ Cq := by linarith [hCq]
      calc Cq * (⨍ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q) ^ (1 / q)
          ≤ Cq * (((30 : ℝ) ^ n) ^ (1 / q) * (CZ * m * δ ^ ((1 - q) / q))) :=
            mul_le_mul_of_nonneg_left h1 hCq0
        _ = Cq * ((30 : ℝ) ^ n) ^ (1 / q) * CZ * δ ^ ((1 - q) / q) * m := by ring
    have hess' : essSup (fun z => ((w z : ℝ) : EReal))
        (volume.restrict (euclidBall y (ρ / 30) : Set (Fin n → ℝ))) ≤
        ((Cq * (⨍ z in (euclidBall y (2 * (ρ / 30)) : Set (Fin n → ℝ)), w z ^ q) ^ (1 / q) :
          ℝ) : EReal) := by
      rw [hwdef]
      exact hess
    filter_upwards [ae_le_essSup (f := fun z => ((w z : ℝ) : EReal))
      (μ := volume.restrict (euclidBall y (ρ / 30) : Set (Fin n → ℝ)))] with z hz
    exact EReal.coe_le_coe_iff.1 (hz.trans (hess'.trans (EReal.coe_le_coe_iff.2 hval)))
  have hSb := WU2_ae_of_local hA2c (fun y => (euclidBall y (ρ / 30) : Set (Fin n → ℝ)))
    (fun y _ => (euclidBall y (ρ / 30)).isOpen.mem_nhds (show len (y - y) < ρ / 30 by
      rw [sub_self, PLaplace.len_zero]; exact div_pos hρ (by norm_num))) hloc
  filter_upwards [hSb] with z hz
  rw [hwz] at hz
  exact hz

/-- The real-number algebra of the shell term:
`(A_c (36 M S/ρ)^p (3ρ/2)ⁿ V)^{(p-1)/p} ((6M/ρ)^p F)^{1/p} ≤ a₁^{(p-1)/p} a₂^{1/p} K^{p-1} δ
ρ^{n-p} m^{p-1}`
for `F ≤ δ (2ρ)ⁿ V` and `S = K δ^{1/p} m`. -/
theorem WU2_shell_algebra {n : ℕ} {p Ac Mc ρ KS δ m Vb VF S : ℝ} (hp1 : 1 < p) (hAc : 0 ≤ Ac)
    (hMc : 0 ≤ Mc) (hρ : 0 < ρ) (hKS : 0 ≤ KS) (hδ : 0 < δ) (hm : 0 ≤ m) (hVb : 0 ≤ Vb)
    (hVF0 : 0 ≤ VF) (hVF : VF ≤ δ * ((2 * ρ) ^ n * Vb)) (hS : S = KS * δ ^ (1 / p) * m) :
    (Ac * (36 * Mc / ρ * S) ^ p * ((3 * ρ / 2) ^ n * Vb)) ^ ((p - 1) / p) *
        ((6 * Mc / ρ) ^ p * VF) ^ (1 / p) ≤
      (Ac * (36 * Mc) ^ p * (Vb * (3 / 2) ^ n)) ^ ((p - 1) / p) *
        ((6 * Mc) ^ p * (Vb * 2 ^ n)) ^ (1 / p) * KS ^ (p - 1) * δ *
          ρ ^ ((n : ℝ) - p) * m ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := Real.rpow_pos_of_pos hδ (1 / p)
    positivity
  set ρ' := ρ ^ ((n : ℝ) - p) with hρ'def
  have hρ' : 0 < ρ' := Real.rpow_pos_of_pos hρ _
  set a1 := Ac * (36 * Mc) ^ p * (Vb * (3 / 2) ^ n) with ha1
  set a2 := (6 * Mc) ^ p * (Vb * 2 ^ n) with ha2
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have e3 : ρ' = ρ ^ n / ρ ^ p := by rw [hρ'def, Real.rpow_sub hρ, Real.rpow_natCast]
  have hρp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
  have hX : Ac * (36 * Mc / ρ * S) ^ p * ((3 * ρ / 2) ^ n * Vb) = a1 * ρ' * S ^ p := by
    have e2 : (3 * ρ / 2) ^ n = (3 / 2) ^ n * ρ ^ n := by
      rw [show 3 * ρ / 2 = 3 / 2 * ρ by ring, mul_pow]
    rw [div_mul_eq_mul_div, Real.div_rpow (by positivity) hρ.le,
      Real.mul_rpow (by positivity) hS0, e3, e2, ha1]
    field_simp
  have hY : (6 * Mc / ρ) ^ p * VF ≤ a2 * δ * ρ' := by
    calc (6 * Mc / ρ) ^ p * VF ≤ (6 * Mc / ρ) ^ p * (δ * ((2 * ρ) ^ n * Vb)) :=
          mul_le_mul_of_nonneg_left hVF (Real.rpow_nonneg (by positivity) _)
      _ = a2 * δ * ρ' := by
          rw [Real.div_rpow (by positivity) hρ.le, e3, mul_pow, ha2]
          field_simp
  set e := (p - 1) / p with hedef
  have he0 : 0 ≤ e := div_nonneg (by linarith) hp0.le
  have f1 : (a1 * ρ' * S ^ p) ^ e = a1 ^ e * ρ' ^ e * S ^ (p - 1) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS0 _),
      Real.mul_rpow ha10 hρ'.le, ← Real.rpow_mul hS0, hedef, mul_div_cancel₀ _ hp0.ne']
  have f2 : (a2 * δ * ρ') ^ (1 / p) = a2 ^ (1 / p) * δ ^ (1 / p) * ρ' ^ (1 / p) := by
    rw [Real.mul_rpow (by positivity) hρ'.le, Real.mul_rpow ha20 hδ.le]
  have f3 : ρ' ^ e * ρ' ^ (1 / p) = ρ' := by
    rw [← Real.rpow_add hρ', hedef, show (p - 1) / p + 1 / p = 1 by field_simp; ring,
      Real.rpow_one]
  have f4 : S ^ (p - 1) = KS ^ (p - 1) * δ ^ e * m ^ (p - 1) := by
    rw [hS, Real.mul_rpow (by have := Real.rpow_pos_of_pos hδ (1 / p); positivity) hm,
      Real.mul_rpow hKS (Real.rpow_pos_of_pos hδ _).le, ← Real.rpow_mul hδ.le, hedef,
      show 1 / p * (p - 1) = (p - 1) / p by ring]
  have f5 : δ ^ e * δ ^ (1 / p) = δ := by
    rw [← Real.rpow_add hδ, hedef, show (p - 1) / p + 1 / p = 1 by field_simp; ring,
      Real.rpow_one]
  rw [hX]
  calc (a1 * ρ' * S ^ p) ^ e * ((6 * Mc / ρ) ^ p * VF) ^ (1 / p)
      ≤ (a1 * ρ' * S ^ p) ^ e * (a2 * δ * ρ') ^ (1 / p) := by
        gcongr
    _ = a1 ^ e * a2 ^ (1 / p) * KS ^ (p - 1) * m ^ (p - 1) * (δ ^ e * δ ^ (1 / p)) *
          (ρ' ^ e * ρ' ^ (1 / p)) := by
        rw [f1, f2, f4]
        ring
    _ = a1 ^ e * a2 ^ (1 / p) * KS ^ (p - 1) * δ * ρ' * m ^ (p - 1) := by
        rw [f3, f5]
        ring

/-- The gradient of a product of smooth functions, in coordinates. -/
theorem WU2_grad_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (y : Fin n → ℝ) :
    (fun i => fderiv ℝ (fun z => f z * g z) y (Pi.single i 1)) =
      f y • (fun i => fderiv ℝ g y (Pi.single i 1)) +
        g y • (fun i => fderiv ℝ f y (Pi.single i 1)) := by
  funext i
  have h := fderiv_mul (𝕜 := ℝ) (c := f) (d := g) (x := y)
    ((hf.differentiable (by simp)) y) ((hg.differentiable (by simp)) y)
  have h' : fderiv ℝ (fun z => f z * g z) y = fderiv ℝ (f * g) y := rfl
  rw [h', h]
  simp

private theorem WU2_shell_holder {n : ℕ} {p Ac Mc ρ L a' S : ℝ}
    (hp1 : 1 < p) {x : Fin n → ℝ} (hρ : 0 < ρ)
    {A B4 : TopologicalSpace.Opens (Fin n → ℝ)} (hAB : (A : Set (Fin n → ℝ)) ⊆ B4)
    (hB2B4 : ∀ y, len (y - x) < 2 * ρ → y ∈ (B4 : Set (Fin n → ℝ)))
    (hB4fin : volume (B4 : Set (Fin n → ℝ)) < ⊤)
    {v : (Fin n → ℝ) → ℝ} {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hjet : MemSobolevLoc B4 p hp1.le v Gv)
    {φ η : (Fin n → ℝ) → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφL : ∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ L)
    (hφsh : ∀ y, (fun i => fderiv ℝ φ y (Pi.single i 1)) ≠ 0 →
      7 * ρ / 6 ≤ len (y - x) ∧ len (y - x) ≤ 4 * ρ / 3)
    {K3 : Set (Fin n → ℝ)} (hK3c : IsCompact K3) (hK3m : MeasurableSet K3)
    (hK3A : K3 ⊆ (A : Set (Fin n → ℝ))) (hηs : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, 0 ≤ η y) (hη1 : ∀ y, η y ≤ 1)
    (hηone : ∀ y, 7 * ρ / 6 ≤ len (y - x) → len (y - x) ≤ 4 * ρ / 3 → η y = 1)
    (hηK : ∀ y, y ∉ K3 → η y = 0) (hAc : 0 < Ac)
    (hC : ∫ y in (A : Set (Fin n → ℝ)), η y ^ p * len (if a' < v y then Gv y else 0) ^ p ≤
      Ac * ∫ z in (A : Set (Fin n → ℝ)), max (v z - a') 0 ^ p *
        len (fun i => fderiv ℝ η z (Pi.single i 1)) ^ p)
    (hRHS : ∫ z in (A : Set (Fin n → ℝ)), max (v z - a') 0 ^ p *
      len (fun i => fderiv ℝ η z (Pi.single i 1)) ^ p ≤
      (36 * Mc / ρ * S) ^ p * volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ))) :
    ∫ y in (B4 : Set (Fin n → ℝ)), len (if a' < v y then Gv y else 0) ^ (p - 1) *
        len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
      (Ac * (36 * Mc / ρ * S) ^ p *
          volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ))) ^ ((p - 1) / p) *
        (L ^ p * volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))) ^
          (1 / p) := by
  have hp0 : 0 < p := by linarith
  -- Hölder
  set D : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ φ y (Pi.single i 1) with hDdef
  have hDc : Continuous D :=
    continuous_pi fun i => (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlenDc : Continuous fun y => len (D y) :=
    (PLaplace.continuous_len_sub 0).comp hDc |>.congr fun y => by simp
  set G1 : (Fin n → ℝ) → ℝ := fun y => η y * len (if a' < v y then Gv y else 0) with hG1def
  set g : (Fin n → ℝ) → ℝ := fun y => len (D y) * (if a' < v y then (1 : ℝ) else 0)
    with hgdef
  have hG10 : ∀ y, 0 ≤ G1 y := fun y => mul_nonneg (hη0 y) (PLaplace.len_nonneg _)
  have hg0 : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (PLaplace.len_nonneg _) (by split_ifs <;> norm_num)
  have hsplit : ∀ y, len (if a' < v y then Gv y else 0) ^ (p - 1) * len (D y) =
      G1 y ^ (p - 1) * g y := by
    intro y
    by_cases hD : D y = 0
    · simp only [hG1def, hgdef, hD, PLaplace.len_zero, mul_zero, zero_mul]
    · obtain ⟨h1, h2⟩ := hφsh y hD
      simp only [hG1def, hgdef, hηone y h1 h2, one_mul]
      by_cases hv : a' < v y
      · simp only [hv, ↓reduceIte, mul_one]
      · simp only [hv, ↓reduceIte, PLaplace.len_zero, mul_zero, Real.zero_rpow (by linarith : p
          - 1 ≠ 0),
          zero_mul]
  have hB4m : MeasurableSet (B4 : Set (Fin n → ℝ)) := B4.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (B4 : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hB4fin.ne
  have hK3B4 : K3 ⊆ (B4 : Set (Fin n → ℝ)) := hK3A.trans hAB
  have hGvK : MemLp Gv (ENNReal.ofReal p) (volume.restrict K3) :=
    PLaplace.memLp_of_isCompact hjet.2.1 hK3c hK3B4
  have hite : AEStronglyMeasurable (fun y => if a' < v y then Gv y else 0)
      (volume.restrict K3) :=
    PLaplace.aestronglyMeasurable_ite hvm.aestronglyMeasurable hGvK.aestronglyMeasurable a'
  have hG1K : MemLp G1 (ENNReal.ofReal p) (volume.restrict K3) := by
    refine (PLaplace.memLp_len hGvK).mono' (hηs.continuous.aestronglyMeasurable.mul
      (((PLaplace.continuous_len_sub 0).comp_aestronglyMeasurable hite).congr
        (Eventually.of_forall fun y => by simp))) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hG10 y)]
    have hle : len (if a' < v y then Gv y else 0) ≤ len (Gv y) := by
      split_ifs
      · exact le_rfl
      · rw [PLaplace.len_zero]; exact PLaplace.len_nonneg _
    exact (mul_le_of_le_one_left (PLaplace.len_nonneg _) (hη1 y)).trans hle
  have hG1 : MemLp G1 (ENNReal.ofReal p) (volume.restrict (B4 : Set (Fin n → ℝ))) :=
    PLaplace.memLp_of_vanish _ hK3m hG1K fun y hy => by simp only [hG1def, hηK y hy, zero_mul]
  have hf : MemLp (fun y => G1 y ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B4 : Set (Fin n → ℝ))) := by
    have h := hG1.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [(ENNReal.ofReal_div_of_pos (by linarith)).symm, ENNReal.toReal_ofReal (by linarith)] at h
    exact h.ae_eq (Eventually.of_forall fun y => by simp only [Real.norm_of_nonneg (hG10 y)])
  have hgm : Measurable fun y => (if a' < v y then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hvm) measurable_const measurable_const
  have hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (B4 : Set (Fin n → ℝ))) :=
    MemLp.of_bound (hlenDc.aestronglyMeasurable.mul hgm.aestronglyMeasurable) L
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hg0 y)]
        have h1 : (if a' < v y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h0 : (0 : ℝ) ≤ (if a' < v y then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        exact (mul_le_of_le_one_right (PLaplace.len_nonneg _) h1).trans (hφL y))
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun y => Real.rpow_nonneg (hG10 y) _)
    (Eventually.of_forall hg0) hf hgL
  -- the first factor
  have hfp : ∀ y, (G1 y ^ (p - 1)) ^ (p / (p - 1)) = G1 y ^ p := fun y => by
    rw [← Real.rpow_mul (hG10 y), mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  have hI1 : ∫ y in (B4 : Set (Fin n → ℝ)), (G1 y ^ (p - 1)) ^ (p / (p - 1)) ≤
      Ac * (36 * Mc / ρ * S) ^ p * volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ)) := by
    simp only [hfp]
    have e : ∫ y in (B4 : Set (Fin n → ℝ)), G1 y ^ p =
        ∫ y in (A : Set (Fin n → ℝ)), η y ^ p * len (if a' < v y then Gv y else 0) ^ p := by
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB4m hAB fun y hy => ?_]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hG1def]
        rw [Real.mul_rpow (hη0 y) (PLaplace.len_nonneg _)]
      · have hyK : y ∉ K3 := fun h => hy.2 (hK3A h)
        simp only [hηK y hyK, Real.zero_rpow hp0.ne', zero_mul]
    rw [e]
    exact hC.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hRHS hAc.le)
  -- the second factor
  set F' : Set (Fin n → ℝ) := {y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ))
    with hF'def
  have hF'm : MeasurableSet F' :=
    (measurableSet_lt measurable_const hvm).inter (euclidBall x (2 * ρ)).isOpen.measurableSet
  have hF'B4 : F' ⊆ (B4 : Set (Fin n → ℝ)) := fun y hy => hB2B4 y hy.2
  have hI2 : ∫ y in (B4 : Set (Fin n → ℝ)), g y ^ p ≤ L ^ p * volume.real F' := by
    have hint : Integrable (F'.indicator fun _ => L ^ p) (volume.restrict (B4 : Set (Fin n → ℝ))) :=
      (integrable_indicator_iff hF'm).2 (integrableOn_const
        ((Measure.restrict_apply hF'm).trans_le (measure_mono Set.inter_subset_right)
          |>.trans_lt hB4fin).ne)
    calc ∫ y in (B4 : Set (Fin n → ℝ)), g y ^ p
        ≤ ∫ y in (B4 : Set (Fin n → ℝ)), F'.indicator (fun _ => L ^ p) y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
            Real.rpow_nonneg (hg0 y) _) hint (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ F'
          · rw [Set.indicator_of_mem hy]
            refine Real.rpow_le_rpow (hg0 y) ?_ hp0.le
            have h1 : (if a' < v y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            exact (mul_le_of_le_one_right (PLaplace.len_nonneg _) h1).trans (hφL y)
          · rw [Set.indicator_of_notMem hy]
            have hgy : g y = 0 := by
              by_cases hv : a' < v y
              · have hD : D y = 0 := by
                  by_contra hD
                  obtain ⟨-, h2⟩ := hφsh y hD
                  exact hy ⟨hv, show len (y - x) < 2 * ρ by linarith⟩
                simp only [hgdef, hD, PLaplace.len_zero, zero_mul]
              · simp only [hgdef, hv, ↓reduceIte, mul_zero]
            change g y ^ p ≤ 0
            rw [hgy, Real.zero_rpow hp0.ne']
      _ = L ^ p * volume.real F' := by
          rw [integral_indicator hF'm, setIntegral_const, smul_eq_mul, measureReal_def,
            Measure.restrict_apply hF'm, Set.inter_eq_left.2 hF'B4, ← measureReal_def, mul_comm]
  -- combine
  have hX0 : 0 ≤ ∫ y in (B4 : Set (Fin n → ℝ)), (G1 y ^ (p - 1)) ^ (p / (p - 1)) :=
    integral_nonneg fun y => Real.rpow_nonneg (Real.rpow_nonneg (hG10 y) _) _
  have hY0 : 0 ≤ ∫ y in (B4 : Set (Fin n → ℝ)), g y ^ p :=
    integral_nonneg fun y => Real.rpow_nonneg (hg0 y) _
  have hexp : 1 / (p / (p - 1)) = (p - 1) / p := by
    field_simp
  rw [hexp] at hH
  calc ∫ y in (B4 : Set (Fin n → ℝ)), len (if a' < v y then Gv y else 0) ^ (p - 1) *
        len (fun i => fderiv ℝ φ y (Pi.single i 1))
      = ∫ y in (B4 : Set (Fin n → ℝ)), G1 y ^ (p - 1) * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact hsplit y
    _ ≤ (∫ y in (B4 : Set (Fin n → ℝ)), (G1 y ^ (p - 1)) ^ (p / (p - 1))) ^ ((p - 1) / p) *
          (∫ y in (B4 : Set (Fin n → ℝ)), g y ^ p) ^ (1 / p) := hH
    _ ≤ (Ac * (36 * Mc / ρ * S) ^ p *
          volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ))) ^ ((p - 1) / p) *
        (L ^ p * volume.real F') ^ (1 / p) := by
        gcongr
        exact Real.rpow_nonneg (hX0.trans hI1) _

/-- The shell term of the level step: Caccioppoli on the annulus for `(v - a')₊`, the bound
`(v - a')₊ ≤ S` on the closed annulus `13ρ/12 ≤ |y - x| ≤ 17ρ/12`, and Hölder,
`∫ |1_{v > a'} ∇v|^{p-1} |∇φ| ≤ (A_c (36 M S/ρ)^p |B(x, 3ρ/2)|)^{(p-1)/p} (L^p |F|)^{1/p}`. -/
theorem WU2_level_shell {n : ℕ} {p κ ν Ac Mc : ℝ} (hp1 : 1 < p) (hν : 0 < ν) (hMc : 0 < Mc)
    (hcut : ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ Mc / (R - r))
    (hCacc : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), Positive.IsSubsolution Q p b v G →
      ∀ (k : ℝ) (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (if k < v x then G x else 0) ^ p) ≤
          Ac * ∫ x in (Q : Set (Fin n → ℝ)),
            max (v x - k) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p)
    (hAc : 0 < Ac) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {A B4 : TopologicalSpace.Opens (Fin n → ℝ)}
    (hAB : (A : Set (Fin n → ℝ)) ⊆ B4)
    (hAann : ∀ y, ρ < len (y - x) → len (y - x) < 3 * ρ / 2 → y ∈ (A : Set (Fin n → ℝ)))
    (hB2B4 : ∀ y, len (y - x) < 2 * ρ → y ∈ (B4 : Set (Fin n → ℝ)))
    (hB4fin : volume (B4 : Set (Fin n → ℝ)) < ⊤)
    (hbA : Positive.StructureOn A p ν (κ * ν) b) {v : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hvm : Measurable v)
    (hsubA : Positive.IsSubsolution A p b v Gv) (hjet : MemSobolevLoc B4 p hp1.le v Gv)
    {φ : (Fin n → ℝ) → ℝ} (hφs : ContDiff ℝ ∞ φ) {L : ℝ}
    (hφL : ∀ y, len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤ L)
    (hφsh : ∀ y, (fun i => fderiv ℝ φ y (Pi.single i 1)) ≠ 0 →
      7 * ρ / 6 ≤ len (y - x) ∧ len (y - x) ≤ 4 * ρ / 3)
    {a' S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ᵐ z ∂(volume.restrict {y | 13 * ρ / 12 ≤ len (y - x) ∧ len (y - x) ≤ 17 * ρ / 12}),
      max (v z - a') 0 ≤ S) :
    ∫ y in (B4 : Set (Fin n → ℝ)), len (if a' < v y then Gv y else 0) ^ (p - 1) *
        len (fun i => fderiv ℝ φ y (Pi.single i 1)) ≤
      (Ac * (36 * Mc / ρ * S) ^ p *
          volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ))) ^ ((p - 1) / p) *
        (L ^ p * volume.real ({y | a' < v y} ∩ (euclidBall x (2 * ρ) : Set (Fin n → ℝ)))) ^
          (1 / p) := by
  have hp0 : 0 < p := by linarith
  -- the closed annulus `K3` and the annular cutoff `η₃`
  set K3 : Set (Fin n → ℝ) := {y | 13 * ρ / 12 ≤ len (y - x) ∧ len (y - x) ≤ 17 * ρ / 12}
    with hK3def
  have hK3closed : IsClosed K3 := (isClosed_le continuous_const (PLaplace.continuous_len_sub
      x)).inter
    (isClosed_le (PLaplace.continuous_len_sub x) continuous_const)
  have hK3c : IsCompact K3 :=
    (PLaplace.isCompact_euclidClosedBall x (17 * ρ / 12)).of_isClosed_subset hK3closed fun y hy
        => hy.2
  have hK3m : MeasurableSet K3 := hK3closed.measurableSet
  have hK3A : K3 ⊆ (A : Set (Fin n → ℝ)) := fun y hy =>
    hAann y (by linarith [hy.1]) (by linarith [hy.2])
  obtain ⟨φo, hφos, -, hφot, hφo0, hφo1, hφoone, hφoD⟩ :=
    hcut x (4 * ρ / 3) (17 * ρ / 12) (by positivity) (by linarith)
  obtain ⟨φi, hφis, -, hφit, hφi0, hφi1, hφione, hφiD⟩ :=
    hcut x (13 * ρ / 12) (9 * ρ / 8) (by positivity) (by linarith)
  obtain ⟨η, hηdef⟩ : ∃ η : (Fin n → ℝ) → ℝ, η = fun y => φo y * (1 - φi y) := ⟨_, rfl⟩
  have hηs : ContDiff ℝ ∞ η := hηdef ▸ hφos.mul (contDiff_const.sub hφis)
  have hη0 : ∀ y, 0 ≤ η y := fun y => by
    rw [hηdef]
    exact mul_nonneg (hφo0 y) (by linarith [hφi1 y])
  have hη1 : ∀ y, η y ≤ 1 := fun y => by
    rw [hηdef]
    calc φo y * (1 - φi y) ≤ 1 * 1 :=
          mul_le_mul (hφo1 y) (by linarith [hφi0 y]) (by linarith [hφi1 y]) zero_le_one
      _ = 1 := one_mul 1
  have hηt : tsupport η ⊆ K3 := by
    refine closure_minimal (fun y hy => ?_) hK3closed
    have hy' : φo y * (1 - φi y) ≠ 0 := by rw [hηdef] at hy; exact hy
    have h1 : φo y ≠ 0 := left_ne_zero_of_mul hy'
    have h2 : 1 - φi y ≠ 0 := right_ne_zero_of_mul hy'
    refine ⟨?_, hφot (subset_tsupport _ h1)⟩
    by_contra h
    exact h2 (by rw [hφione y (le_of_lt (not_le.1 h))]; ring)
  have hηc : HasCompactSupport η := hK3c.of_isClosed_subset (isClosed_tsupport _) hηt
  have hηone : ∀ y, 7 * ρ / 6 ≤ len (y - x) → len (y - x) ≤ 4 * ρ / 3 → η y = 1 := by
    intro y h1 h2
    have hi : φi y = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have : len (y - x) ≤ 9 * ρ / 8 := hφit h
      linarith
    rw [hηdef]
    simp only [hφoone y h2, hi, sub_zero, mul_one]
  have hDη : ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ 36 * Mc / ρ := by
    intro y
    have hg : (fun i => fderiv ℝ η y (Pi.single i 1)) =
        φo y • (fun i => fderiv ℝ (fun z => 1 - φi z) y (Pi.single i 1)) +
          (1 - φi y) • (fun i => fderiv ℝ φo y (Pi.single i 1)) := by
      rw [hηdef]
      exact WU2_grad_mul hφos (contDiff_const.sub hφis) y
    have hneg : (fun i => fderiv ℝ (fun z => 1 - φi z) y (Pi.single i 1)) =
        (-1 : ℝ) • (fun i => fderiv ℝ φi y (Pi.single i 1)) := by
      funext i
      rw [fderiv_const_sub]
      simp
    rw [hg, hneg]
    refine (PLaplace.len_add_le _ _).trans ?_
    rw [PLaplace.len_smul, PLaplace.len_smul, PLaplace.len_smul, abs_of_nonneg (hφo0 y),
      abs_of_nonneg (by linarith [hφi1 y] : (0 : ℝ) ≤ 1 - φi y)]
    have h1 := hφoD y
    have h2 := hφiD y
    have e1 : Mc / (17 * ρ / 12 - 4 * ρ / 3) = 12 * Mc / ρ := by field_simp; ring
    have e2 : Mc / (9 * ρ / 8 - 13 * ρ / 12) = 24 * Mc / ρ := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have hl1 := PLaplace.len_nonneg (fun i => fderiv ℝ φo y (Pi.single i 1))
    have hl2 := PLaplace.len_nonneg (fun i => fderiv ℝ φi y (Pi.single i 1))
    have e3 : 36 * Mc / ρ = 24 * Mc / ρ + 12 * Mc / ρ := by ring
    rw [e3]
    have h3 : φo y * (|(-1 : ℝ)| * len (fun i => fderiv ℝ φi y (Pi.single i 1))) ≤
        24 * Mc / ρ := by
      rw [abs_neg, abs_one, one_mul]
      exact (mul_le_of_le_one_left hl2 (hφo1 y)).trans h2
    have h4 : (1 - φi y) * len (fun i => fderiv ℝ φo y (Pi.single i 1)) ≤ 12 * Mc / ρ :=
      (mul_le_of_le_one_left hl1 (by linarith [hφi0 y])).trans h1
    linarith
  have hDηK : ∀ y, y ∉ K3 → (fun i => fderiv ℝ η y (Pi.single i 1)) = 0 := fun y hy => by
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem hηt hy]
    rfl
  have hηK : ∀ y, y ∉ K3 → η y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hηt h)
  -- Caccioppoli
  have hC := hCacc A b ν hν hbA v Gv hsubA a' η hηs hηc (hηt.trans hK3A) hη0
  -- the bound on the right side of Caccioppoli
  have hball : K3 ⊆ (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ)) := fun y hy => by
    change len (y - x) < 3 * ρ / 2
    linarith [hy.2]
  have hballfin : volume (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ)) < ⊤ := by
    rw [PLaplace.volume_euclidBall x (by positivity)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hAm : MeasurableSet (A : Set (Fin n → ℝ)) := A.isOpen.measurableSet
  have hRHS : ∫ z in (A : Set (Fin n → ℝ)), max (v z - a') 0 ^ p *
      len (fun i => fderiv ℝ η z (Pi.single i 1)) ^ p ≤
      (36 * Mc / ρ * S) ^ p * volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ)) := by
    have hint : Integrable (K3.indicator fun _ => (36 * Mc / ρ * S) ^ p)
        (volume.restrict (A : Set (Fin n → ℝ))) :=
      (integrable_indicator_iff hK3m).2 (integrableOn_const
        ((Measure.restrict_apply hK3m).trans_le (measure_mono Set.inter_subset_left)
          |>.trans_lt hK3c.measure_lt_top).ne)
    have hS' : ∀ᵐ z ∂(volume.restrict (A : Set (Fin n → ℝ))), z ∈ K3 →
        max (v z - a') 0 ≤ S :=
      ae_restrict_of_ae ((ae_restrict_iff' hK3m).1 hS)
    calc ∫ z in (A : Set (Fin n → ℝ)), max (v z - a') 0 ^ p *
          len (fun i => fderiv ℝ η z (Pi.single i 1)) ^ p
        ≤ ∫ z in (A : Set (Fin n → ℝ)), K3.indicator (fun _ => (36 * Mc / ρ * S) ^ p) z := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg
            (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
            hint ?_
          filter_upwards [hS'] with z hz
          by_cases hzK : z ∈ K3
          · rw [Set.indicator_of_mem hzK, Real.mul_rpow (by positivity) hS0, mul_comm]
            exact mul_le_mul (Real.rpow_le_rpow (PLaplace.len_nonneg _) (hDη z) hp0.le)
              (Real.rpow_le_rpow (le_max_right _ _) (hz hzK) hp0.le)
              (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (by positivity) _)
          · rw [Set.indicator_of_notMem hzK, hDηK z hzK, PLaplace.len_zero, Real.zero_rpow hp0.ne',
              mul_zero]
      _ = (36 * Mc / ρ * S) ^ p * volume.real K3 := by
          rw [integral_indicator hK3m, setIntegral_const, smul_eq_mul, measureReal_def,
            Measure.restrict_apply hK3m, Set.inter_eq_left.2 hK3A, ← measureReal_def, mul_comm]
      _ ≤ (36 * Mc / ρ * S) ^ p * volume.real (euclidBall x (3 * ρ / 2) : Set (Fin n → ℝ)) :=
          mul_le_mul_of_nonneg_left (measureReal_mono hball hballfin.ne)
            (Real.rpow_nonneg (by positivity) _)
  exact WU2_shell_holder hp1 hρ hAB hB2B4 hB4fin hvm hjet hφs hφL hφsh
    hK3c hK3m hK3A hηs hη0 hη1 hηone hηK hAc hC hRHS

end PLaplace

end
