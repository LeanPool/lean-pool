/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149SameFrameGeneratorJoin
public import LeanPool.C149.C149PhysicalSortedModelJoin
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! The physical sorted low-projector convergence in DRE41 Eq. (41.9).
The native unsorted Y identity and output profile remain separate. -/

@[expose] public section


noncomputable section
open Filter Topology Matrix Unitary
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace C149.DRE44.ThresholdGapContinuity
open C149.DRE41.OutputLog
open C003B.QuantumEntropy
open C149.DRE41.SortedOutputLog C149.DRE41.NoisyOutputOrder
open C149.DRE41.PhysicalWitness C149.DRE44.PhysicalCrossedExtraction
open C149.DRE44.PhysicalSortedModelJoin

/-- The entire finite inverse-dual rate operator has exactly the source rate
spectrum, even when rates tie or vanish. The QR unitary is constructed by the
accepted ordered inverse-dual theorem, so no spectral gap is assumed. -/
theorem rate_layer_real_spectrum_eq_range
    {n : ℕ} (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V) :
    spectrum ℝ (rateLayerOperator rho E V) = Set.range rho := by
  have hmono : Monotone (fun i => Real.exp (-(1 : ℝ) * rho i)) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    have hh := hrho hij
    nlinarith
  obtain ⟨U, hflags⟩ := C149.InverseDualFlags.ordered_inverse_dual_flags
    (fun i => Real.exp (-(1 : ℝ) * rho i)) hmono E V hV
  have hK := rateLayerOperator_eq_unitary rho hrho E U V 1 (by norm_num) hflags
  ext x
  rw [hK, ← spectrum.algebraMap_mem_iff ℂ]
  change (x : ℂ) ∈ spectrum ℂ
      ((U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) *
        Matrix.diagonal (fun i => (rho i : ℂ)) *
        star (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) ↔ _
  rw [Unitary.spectrum_star_right_conjugate (U := U)]
  simp only [spectrum_diagonal, Set.mem_range]
  simp

/-- The strict spectral projector of the accepted finite inverse-dual rate
operator is exactly its fixed source inverse-dual range projector whenever the
threshold avoids all rates. This includes arbitrary repeated and zero rates
away from the selected cut. -/
theorem rate_layer_cfc_eq_dualRateProjection
    {n : ℕ} (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (t : ℝ) (ht : ∀ i, rho i ≠ t) :
    cfc (fun x : ℝ => if t < x then 1 else 0)
      (rateLayerOperator rho E V) = dualRateProjection rho E V t := by
  have hmono : Monotone (fun i => Real.exp (-(1 : ℝ) * rho i)) := by
    intro i j hij
    apply Real.exp_le_exp.mpr
    have hh := hrho hij
    nlinarith
  obtain ⟨U, hflags⟩ := C149.InverseDualFlags.ordered_inverse_dual_flags
    (fun i => Real.exp (-(1 : ℝ) * rho i)) hmono E V hV
  have hK := rateLayerOperator_eq_unitary rho hrho E U V 1 (by norm_num) hflags
  have hdiag : realDiagonal ((fun x : ℝ => if t < x then 1 else 0) ∘ rho) =
      rateProjection rho t := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hlt : t < rho i
      · simp [realDiagonal, rateProjection, hlt, hlt.le]
      · have hnle : ¬ t ≤ rho i := by
          intro hle
          exact ht i (le_antisymm (le_of_not_gt hlt) hle)
        simp [realDiagonal, rateProjection, hlt, hnle]
    · simp [realDiagonal, rateProjection, hij]
  have hcfc : cfc (fun x : ℝ => if t < x then 1 else 0)
      (rateLayerOperator rho E V) =
      (U : Matrix _ _ ℂ) * rateProjection rho t * (U : Matrix _ _ ℂ)ᴴ := by
    rw [hK]
    change cfc (fun x : ℝ => if t < x then 1 else 0)
      (conjStarAlgAut ℂ _ U (realDiagonal rho)) = _
    rw [cfc_unitary_conjugate _ U (realDiagonal_isHermitian rho),
      cfc_realDiagonal, hdiag]
    rfl
  have hflags_t := hflags (Real.exp (-(1 : ℝ) * t))
  rw [cutoffProjection_exp_eq_rateProjection rho 1 t (by norm_num)] at hflags_t
  rw [hcfc]
  exact hflags_t.symm

/-- Norm convergence of finite matrices and a threshold outside the limit's
real spectrum give one compact spectral set uniformly avoiding that threshold
on a tail. This is the spectral-gap premise needed for continuous functional
calculus of the strict threshold indicator, derived from the limit rather than
assumed for the moving physical model. -/
theorem eventually_compact_spectral_gap
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : ℕ → Matrix J J ℂ) (K : Matrix J J ℂ)
    (hA : Tendsto A atTop (𝓝 K)) (t : ℝ)
    (ht : t ∉ spectrum ℝ K) :
    ∃ s : Set ℝ, IsCompact s ∧ s ⊆ ({t}ᶜ : Set ℝ) ∧
      spectrum ℝ K ⊆ s ∧
      ∀ᶠ k in atTop, spectrum ℝ (A k) ⊆ s := by
  have hU : ({t}ᶜ : Set ℝ) ∈ 𝓝ˢ (spectrum ℝ K) :=
    isOpen_compl_singleton.mem_nhdsSet.mpr (by
      intro x hx hxt
      exact ht (hxt ▸ hx))
  have hcompact := ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) K
  obtain ⟨s, ⟨hsnear, hscompact⟩, hsU⟩ := hcompact.nhdsSet_basis_isCompact.mem_iff.mp hU
  have hnear : ∀ᶠ B in 𝓝 K, s ∈ 𝓝ˢ (spectrum ℝ B) :=
    (upperHemicontinuous_spectrum ℝ (Matrix J J ℂ)).upperHemicontinuousAt K s hsnear
  refine ⟨s, hscompact, hsU, subset_of_mem_nhdsSet hsnear, ?_⟩
  filter_upwards [hA.eventually hnear] with k hk
  exact subset_of_mem_nhdsSet hk

/-- The strict spectral indicator is continuous under a convergent Hermitian
matrix sequence whenever its threshold avoids the limiting spectrum. This
supplies the nontrivial gap-continuity half of source Eq. (41.9), without
assuming an eventual spectral gap or a limiting projector. -/
theorem strict_cutoff_cfc_tendsto
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : ℕ → Matrix J J ℂ) (K : Matrix J J ℂ)
    (hA : Tendsto A atTop (𝓝 K))
    (hAH : ∀ k, (A k).IsHermitian) (hKH : K.IsHermitian)
    (t : ℝ) (ht : t ∉ spectrum ℝ K) :
    Tendsto (fun k => cfc (fun x : ℝ => if t < x then 1 else 0) (A k))
      atTop (𝓝 (cfc (fun x : ℝ => if t < x then 1 else 0) K)) := by
  obtain ⟨s, hscompact, hst, hsK, hsA⟩ :=
    eventually_compact_spectral_gap A K hA t ht
  have hcont : ContinuousOn (fun x : ℝ => if t < x then (1 : ℝ) else 0) ({t}ᶜ : Set ℝ) := by
    intro x hx
    have hxt : x ≠ t := by simpa using hx
    rcases lt_trichotomy x t with hlt | heq | hgt
    · have hmem : Set.Iio t ∈ 𝓝 x := isOpen_Iio.mem_nhds hlt
      have hevent : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x]
          (fun y : ℝ => if t < y then 1 else 0) := by
        filter_upwards [hmem] with y hy
        change y < t at hy
        simp [not_lt.mpr hy.le]
      exact (continuousAt_const.congr hevent).continuousWithinAt
    · exact False.elim (hxt heq)
    · have hmem : Set.Ioi t ∈ 𝓝 x := isOpen_Ioi.mem_nhds hgt
      have hevent : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 x]
          (fun y : ℝ => if t < y then 1 else 0) := by
        filter_upwards [hmem] with y hy
        change t < y at hy
        simp [hy]
      exact (continuousAt_const.congr hevent).continuousWithinAt
  exact hA.cfc hscompact (fun x : ℝ => if t < x then 1 else 0)
    hsA (Filter.Eventually.of_forall hAH) hsK hKH (hcont.mono hst)

/-- The rate operator's cutoff is a stable limit at every threshold outside
the finite source rates, including repeated and zero rates elsewhere. This
does not yet identify the CFC cutoff with the inverse-dual range projector. -/
theorem rate_layer_cutoff_cfc_tendsto
    {n : ℕ} (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (hrho0 : ∀ i, 0 ≤ rho i)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (A : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hAH : ∀ k, (A k).IsHermitian)
    (hA : Tendsto A atTop (𝓝 (rateLayerOperator rho E V)))
    (t : ℝ) (ht : ∀ i, rho i ≠ t) :
    Tendsto (fun k => cfc (fun x : ℝ => if t < x then 1 else 0) (A k))
      atTop (𝓝 (cfc (fun x : ℝ => if t < x then 1 else 0)
        (rateLayerOperator rho E V))) := by
  have hK : (rateLayerOperator rho E V).IsHermitian := by
    exact (rateLayerOperator_posSemidef rho hrho hrho0 E V hV).isHermitian
  have hnot : t ∉ spectrum ℝ (rateLayerOperator rho E V) := by
    rw [rate_layer_real_spectrum_eq_range rho hrho E V hV]
    rintro ⟨i, hi⟩
    exact ht i hi
  exact strict_cutoff_cfc_tendsto A (rateLayerOperator rho E V)
    hA hAH hK t hnot

/-- Exact inverse-dual projector limit for any Hermitian normalized-log
sequence already known to approach the physical finite rate-layer operator.
The finite-time spectral-cutoff-to-log-CFC equality is a separate source step. -/
theorem rate_layer_dual_cutoff_tendsto
    {n : ℕ} (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (hrho0 : ∀ i, 0 ≤ rho i)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (A : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hAH : ∀ k, (A k).IsHermitian)
    (hA : Tendsto A atTop (𝓝 (rateLayerOperator rho E V)))
    (t : ℝ) (ht : ∀ i, rho i ≠ t) :
    Tendsto (fun k => cfc (fun x : ℝ => if t < x then 1 else 0) (A k))
      atTop (𝓝 (dualRateProjection rho E V t)) := by
  simpa only [rate_layer_cfc_eq_dualRateProjection rho hrho E V hV t ht] using
    rate_layer_cutoff_cfc_tendsto rho hrho hrho0 E V hV A hAH hA t ht

/-- Exact finite-time strict low cutoff of a positive physical model equals
the strict high cutoff of its normalized negative operator logarithm. Equality
is spectral, with no eigen-gap or simple-spectrum assumption. -/
theorem positive_model_low_cutoff_eq_log_cutoff
    {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (hM : M.PosDef)
    (T t : ℝ) (hT : 0 < T) :
    cfc (fun x : ℝ => if x < Real.exp (-T*t) then 1 else 0) M =
      cfc (fun x : ℝ => if t < x then 1 else 0) ((-(T⁻¹)) • CFC.log M) := by
  let f : ℝ → ℝ := fun x => -(T⁻¹) * Real.log x
  let g : ℝ → ℝ := fun x => if t < x then 1 else 0
  have hf : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have hg : ContinuousOn g (f '' spectrum ℝ M) :=
    (M.finite_real_spectrum.image f).continuousOn g
  have hcomp := cfc_comp' g f M hg hf hM.isHermitian.isSelfAdjoint
  have hscale : cfc f M = (-(T⁻¹)) • CFC.log M := by
    change cfc (fun x : ℝ => -(T⁻¹) * Real.log x) M = _
    rw [cfc_const_mul (-(T⁻¹)) Real.log M
      (M.finite_real_spectrum.continuousOn Real.log)]
    rfl
  have hscalar (x : ℝ) (hx : x ∈ spectrum ℝ M) :
      (if x < Real.exp (-T*t) then (1 : ℝ) else 0) = g (f x) := by
    rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, hi⟩ := hx
    have hx0 : 0 < x := by rw [← hi]; exact hM.eigenvalues_pos i
    have hlog : x < Real.exp (-T*t) ↔ Real.log x < -T*t := by
      rw [← Real.log_lt_log_iff hx0 (Real.exp_pos _), Real.log_exp]
    have hscale' : Real.log x < -T*t ↔ t < f x := by
      dsimp [f]
      constructor
      · intro h
        have hdiv : Real.log x / T < -t := (div_lt_iff₀ hT).mpr (by nlinarith)
        have hmul : -(T⁻¹) * Real.log x = -(Real.log x / T) := by field_simp
        rw [hmul]
        linarith
      · intro h
        have hmul : -(T⁻¹) * Real.log x = -(Real.log x / T) := by field_simp
        rw [hmul] at h
        have hdiv : Real.log x / T < -t := by linarith
        have := (div_lt_iff₀ hT).mp hdiv
        nlinarith
    simp only [g, hlog, hscale']
  rw [← hscale]
  exact (cfc_congr hscalar).trans hcomp

/-- Source Eq. (41.9), in strict CFC spectral-projection form, for every
positive-definite finite model whose normalized operator logarithm converges
to the accepted inverse-dual rate operator. No finite-time eigenbasis
convergence, rate separation, or output projector limit is assumed. -/
theorem inverse_dual_low_cutoff_limit_of_normalized_log
    {n : ℕ} (rho : Fin (n + 1) → ℝ) (hrho : Antitone rho)
    (hrho0 : ∀ i, 0 ≤ rho i)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (M : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : ∀ k, (M k).PosDef)
    (time : ℕ → ℝ) (htime : ∀ k, 0 < time k)
    (hlog : Tendsto (fun k => (-(time k)⁻¹) • CFC.log (M k))
      atTop (𝓝 (rateLayerOperator rho E V)))
    (t : ℝ) (ht : ∀ i, rho i ≠ t) :
    Tendsto (fun k => cfc (fun x : ℝ => if x < Real.exp (-(time k)*t) then 1 else 0)
      (M k)) atTop (𝓝 (dualRateProjection rho E V t)) := by
  have hAH (k : ℕ) : ((-(time k)⁻¹) • CFC.log (M k)).IsHermitian := by
    have hh : (CFC.log (M k)).IsHermitian := by
      change IsSelfAdjoint (CFC.log (M k))
      exact cfc_predicate Real.log (M k)
    exact hh.smul (show IsSelfAdjoint (-(time k)⁻¹) from isSelfAdjoint_iff.mpr rfl)
  have hlim := rate_layer_dual_cutoff_tendsto rho hrho hrho0 E V hV
    (fun k => (-(time k)⁻¹) • CFC.log (M k)) hAH hlog t ht
  have heq : (fun k => cfc (fun x : ℝ => if x < Real.exp (-(time k)*t) then 1 else 0)
      (M k)) =
      (fun k => cfc (fun x : ℝ => if t < x then 1 else 0)
        ((-(time k)⁻¹) • CFC.log (M k))) := by
    funext k
    exact positive_model_low_cutoff_eq_log_cutoff (M k) (hM k)
      (time k) t (htime k)
  rw [heq]
  exact hlim

/-- The accepted sorted exponential model is strictly positive at every
finite positive time for an invertible physical congruence, including all
zero and tied limiting rates. -/
theorem exponentialModel_posDef
    {n : ℕ} (rho : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hV : IsUnit V)
    (T : ℝ) : (exponentialModel rho E V T).PosDef := by
  have h := hV.posDef_star_right_conjugate_iff.mpr
    (spectralState_posDef E (fun i => Real.exp (-T*rho i))
      (fun i => Real.exp_pos _))
  simpa only [exponentialModel, spectralState, realDiagonal,
    conjStarAlgAut_apply, Matrix.mul_assoc, star_eq_conjTranspose] using h

/-- The source Eq. (41.9) threshold limit is instantiated on one actual
physical crossed-floor subsequence carrying the same admissible G pair and
moving comparison. Sorting is fixed only after physical extraction; ties and
pre-floor singular blocks remain allowed. This theorem does not yet transport
the sorted inverse-dual limit to the native unsorted Y_G(C) trace integral. -/
theorem physical_crossed_threshold_with_admissible_pair
    {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    let raw k := crossedRawRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let rho k := crossedSortedRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := crossedSortedFrame
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := fullCoordinateEquiv (H := H)
    let e k := sortedIndexEquiv e₀ (raw k)
    let W k := Matrix.reindex (e k) (e k)
      (frame (H := H) (canonicalQubitFrame c))
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (C₀lim G₀ G₁ : Matrix H H ℂ),
      StrictMono φ ∧
      Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      Matrix.reindex eInf eInf (blockState G₀ G₁) =
        spectralState EInf rhoInf ∧
      ∀ t : ℝ, (∀ i, rhoInf i ≠ t) →
        Tendsto (fun k => cfc
          (fun x : ℝ => if x < Real.exp (-(time (φ k))*t) then 1 else 0)
          (exponentialModel (rho (φ k)) (E (φ k)) (W (φ k))
            (time (φ k)))) atTop
          (𝓝 (dualRateProjection rhoInf EInf
            (Matrix.reindex eInf eInf
              (frame (H := H) (canonicalQubitFrame c))) t)) := by
  dsimp only
  let raw k := crossedRawRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let rho k := crossedSortedRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := fullCoordinateEquiv (H := H)
  let e k := sortedIndexEquiv e₀ (raw k)
  let W k := Matrix.reindex (e k) (e k)
    (frame (H := H) (canonicalQubitFrame c))
  have hframe : IsUnit (frame (H := H) (canonicalQubitFrame c)) := by
    rw [canonical_frame_eq]
    exact (native_frame_gram_bounds (H := H) c hc hc1).1
  obtain ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, he, ht, hraw, hE, hC, hG₀, hG₁,
    hbounds, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, hsame⟩ :=
    C149.DRE44.SameFrameGeneratorJoin.physical_crossed_same_frame_admissible_subsequence
      A₀ A₁ C₀ τ hA₀ hA₁ hsum hC₀ hτ1 time htime htime1
      α β hα hαβ (canonicalQubitFrame c) hframe
  have he' (k : ℕ) : e (φ k) = eInf := he k
  have hrho : Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) := by
    have hcont : Continuous (fun f : (H ⊕ H) → ℝ => f ∘ eInf.symm) := by
      apply continuous_pi
      intro i
      exact continuous_apply (eInf.symm i)
    have h := (hcont.tendsto (rhoInf ∘ eInf)).comp hraw
    have heq : (fun k => raw (φ k) ∘ eInf.symm) = rho ∘ φ := by
      funext k
      change raw (φ k) ∘ eInf.symm =
        raw (φ k) ∘ (e (φ k)).symm
      rw [he' k]
    have hlim : (rhoInf ∘ eInf) ∘ eInf.symm = rhoInf := by
      funext i
      simp [Function.comp_apply]
    change Tendsto (fun k => raw (φ k) ∘ eInf.symm) atTop
      (𝓝 ((rhoInf ∘ eInf) ∘ eInf.symm)) at h
    rw [heq, hlim] at h
    exact h
  have hrho_k (k : ℕ) : Antitone (rho (φ k)) := sortedRates_antitone _ _
  have hrhoInf : Antitone rhoInf :=
    antitone_limit_of_sorted_rates (rho ∘ φ) rhoInf hrho_k hrho
  have hrho0 (i) : 0 ≤ rhoInf i := by
    simpa only [Equiv.apply_symm_apply] using (hbounds (eInf.symm i)).1
  let WInf := Matrix.reindex eInf eInf
    (frame (H := H) (canonicalQubitFrame c))
  have hWeq (k : ℕ) : W (φ k) = WInf := by
    dsimp only [W, WInf]
    rw [he' k]
  have hWlim : Tendsto (fun k => W (φ k)) atTop (𝓝 WInf) := by
    simpa only [hWeq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => WInf) atTop (𝓝 WInf))
  have hWunit (k : ℕ) : IsUnit (W (φ k)) := by
    exact (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).1
  have hWInf : IsUnit WInf := by
    exact (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 eInf).1
  have hlo (k : ℕ) :
      (1-c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) ≤
        (W (φ k))ᴴ * W (φ k) :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).2.1
  have hhi (k : ℕ) :
      (W (φ k))ᴴ * W (φ k) ≤
      (1+c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) :=
    (canonical_sorted_frame_gram_bounds (H := H) c hc hc1 (e (φ k))).2.2
  have hlog := C149.DRE44.MovingModelLimit.moving_normalized_log_tendsto
    (time ∘ φ) ht (rho ∘ φ) rhoInf (E ∘ φ) EInf (W ∘ φ) WInf
    hrho_k hrhoInf hWunit hWInf (1-c) (1+c)
    (by linarith) (by linarith) hlo hhi hrho hE hWlim
  have hM (k : ℕ) :
      (exponentialModel (rho (φ k)) (E (φ k)) (W (φ k))
        (time (φ k))).PosDef :=
    exponentialModel_posDef (rho (φ k)) (E (φ k)) (W (φ k))
      (hWunit k) (time (φ k))
  refine ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, hC, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, hsame, ?_⟩
  intro t hnot
  exact inverse_dual_low_cutoff_limit_of_normalized_log
    rhoInf hrhoInf hrho0 EInf WInf hWInf
    (fun k => exponentialModel (rho (φ k)) (E (φ k)) (W (φ k))
      (time (φ k))) hM (time ∘ φ) (fun k => lt_of_lt_of_le zero_lt_one (htime1 (φ k)))
    (by simpa only [Function.comp_apply] using hlog) t hnot

end C149.DRE44.ThresholdGapContinuity
