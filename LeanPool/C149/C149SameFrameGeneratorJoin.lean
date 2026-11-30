/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RawRateAdmissibility
public import LeanPool.C149.C149RateLayerContinuity

/-! Exact identification of the physical raw generator and sorted spectral frame.
The limiting theorem will retain the same subsequence throughout. -/

@[expose] public section


noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Topology

namespace C149.DRE44.SameFrameGeneratorJoin
open C149.DRE41.OutputLog C149.DRE41.TwoLabelFixedModel
open C149.DRE41.PhysicalWitness C003B.QuantumEntropy
open C149.DRE41.SortedOutputLog C149.DRE44.PhysicalCrossedExtraction
open C149.DRE44.RawRateAdmissibility

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
variable {K L : Type*} [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

private theorem reindex_spectralState (e : K ≃ L)
    (E : Matrix.unitaryGroup K ℂ) (rho : K → ℝ) :
    Matrix.reindex e e (spectralState E rho) =
      spectralState (reindexUnitary e E) (rho ∘ e.symm) := by
  let φ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hd : φ (realDiagonal rho) = realDiagonal (rho ∘ e.symm) := by
    ext i j
    simp [φ, realDiagonal, Matrix.reindex_apply, Matrix.diagonal_apply,
      e.symm.injective.eq_iff]
  change φ (spectralState E rho) = _
  unfold spectralState
  rw [conjStarAlgAut_apply, map_mul, map_mul, map_star, hd]
  simp only [conjStarAlgAut_apply, reindexUnitary_coe, φ,
    C149.FiniteIndexTransport.reindexStarAlgEquiv_apply,
    star_eq_conjTranspose]

/-- At every physical time, the block raw logarithmic generator is exactly
represented in the corresponding sorted full spectral frame. -/
theorem crossed_raw_generator_sorted_spectral
    (A₀ A₁ : Matrix H H ℂ) (hA₀ : A₀.PosSemidef)
    (hA₁ : A₁.PosSemidef) (α β T : ℝ) :
    let raw := crossedRawRates A₀ A₁ hA₀ hA₁ α β T
    let e₀ := fullCoordinateEquiv (H := H)
    let e := sortedIndexEquiv e₀ raw
    Matrix.reindex e e
      (blockState (rawGenerator A₀ β T) (rawGenerator A₁ α T)) =
      spectralState (crossedSortedFrame A₀ A₁ hA₀ hA₁ α β T)
        (crossedSortedRates A₀ A₁ hA₀ hA₁ α β T) := by
  dsimp only
  let raw := crossedRawRates A₀ A₁ hA₀ hA₁ α β T
  let e₀ := fullCoordinateEquiv (H := H)
  let e := sortedIndexEquiv e₀ raw
  have hblock : blockState (rawGenerator A₀ β T) (rawGenerator A₁ α T) =
      spectralState (crossedRawFrame A₀ A₁ hA₀ hA₁ α β T) raw := by
    rw [rawGenerator_eq_spectral_rates hA₀,
      rawGenerator_eq_spectral_rates hA₁]
    exact block_spectral _ _ _ _
  rw [hblock]
  exact reindex_spectralState e _ raw


private theorem spectralState_tendsto
    (E : ℕ → Matrix.unitaryGroup L ℂ) (EInf : Matrix.unitaryGroup L ℂ)
    (rho : ℕ → L → ℝ) (rhoInf : L → ℝ)
    (hE : Tendsto (fun k => (E k : Matrix L L ℂ)) atTop
      (𝓝 (EInf : Matrix L L ℂ)))
    (hrho : Tendsto rho atTop (𝓝 rhoInf)) :
    Tendsto (fun k => spectralState (E k) (rho k)) atTop
      (𝓝 (spectralState EInf rhoInf)) := by
  have hdiag : Tendsto (fun k => realDiagonal (rho k)) atTop
      (𝓝 (realDiagonal rhoInf)) := by
    have hc : Continuous (fun f : L → ℝ => realDiagonal f) := by
      unfold realDiagonal
      fun_prop
    exact (hc.tendsto rhoInf).comp hrho
  have hstar : Tendsto (fun k => ((E k : Matrix L L ℂ)ᴴ)) atTop
      (𝓝 ((EInf : Matrix L L ℂ)ᴴ)) :=
    (continuous_id.matrix_conjTranspose.tendsto (EInf : Matrix L L ℂ)).comp hE
  have hmul := (hE.mul hdiag).mul hstar
  simpa only [spectralState, conjStarAlgAut_apply, star_eq_conjTranspose]
    using hmul

omit [Fintype H] [DecidableEq H] [Nonempty H] in
private theorem blockState_tendsto
    (A₀ A₁ : ℕ → Matrix H H ℂ) (G₀ G₁ : Matrix H H ℂ)
    (h₀ : Tendsto A₀ atTop (𝓝 G₀)) (h₁ : Tendsto A₁ atTop (𝓝 G₁)) :
    Tendsto (fun k => blockState (A₀ k) (A₁ k)) atTop
      (𝓝 (blockState G₀ G₁)) := by
  have hc : Continuous (fun p : Matrix H H ℂ × Matrix H H ℂ =>
      blockState p.1 p.2) := by
    unfold blockState
    fun_prop
  exact (hc.tendsto (G₀, G₁)).comp (h₀.prodMk_nhds h₁)


/-- The raw admissible block generators and the sorted spectral frame are
identified on one and the same physical subsequence. This uses no spectral
simplicity and imposes no extra rate positivity assumption. -/
theorem physical_same_frame_generator_limit
    (A₀ A₁ : ℕ → Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (time : ℕ → ℝ) (α β : ℝ)
    (φ : ℕ → ℕ)
    (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
    (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
    (EInf : Matrix.unitaryGroup
      (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
    (G₀ G₁ : Matrix H H ℂ)
    (hsort : ∀ k, sortedIndexEquiv (fullCoordinateEquiv (H := H))
      (crossedRawRates (A₀ (φ k)) (A₁ (φ k))
        (hA₀ (φ k)) (hA₁ (φ k)) α β (time (φ k))) = eInf)
    (hraw : Tendsto (fun k => crossedRawRates (A₀ (φ k)) (A₁ (φ k))
      (hA₀ (φ k)) (hA₁ (φ k)) α β (time (φ k))) atTop
      (𝓝 (rhoInf ∘ eInf)))
    (hE : Tendsto (fun k =>
      (crossedSortedFrame (A₀ (φ k)) (A₁ (φ k))
        (hA₀ (φ k)) (hA₁ (φ k)) α β (time (φ k)) :
          Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
            (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) atTop
      (𝓝 (EInf : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)))
    (hG₀ : Tendsto (fun k => rawGenerator (A₀ (φ k)) β (time (φ k)))
      atTop (𝓝 G₀))
    (hG₁ : Tendsto (fun k => rawGenerator (A₁ (φ k)) α (time (φ k)))
      atTop (𝓝 G₁)) :
    Matrix.reindex eInf eInf (blockState G₀ G₁) =
      spectralState EInf rhoInf := by
  let raw k := crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame (A₀ k) (A₁ k)
    (hA₀ k) (hA₁ k) α β (time k)
  have hrho : Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) := by
    have hc : Continuous (fun f : (H ⊕ H) → ℝ => f ∘ eInf.symm) := by
      apply continuous_pi
      intro i
      exact continuous_apply (eInf.symm i)
    have h := (hc.tendsto (rhoInf ∘ eInf)).comp hraw
    have heq : (fun k => raw (φ k) ∘ eInf.symm) = rho ∘ φ := by
      funext k
      simp only [Function.comp_apply]
      change raw (φ k) ∘ eInf.symm =
        raw (φ k) ∘
          (sortedIndexEquiv (fullCoordinateEquiv (H := H)) (raw (φ k))).symm
      rw [hsort k]
    have hlim : (rhoInf ∘ eInf) ∘ eInf.symm = rhoInf := by
      funext i
      simp [Function.comp_apply]
    change Tendsto (fun k => raw (φ k) ∘ eInf.symm) atTop
      (𝓝 ((rhoInf ∘ eInf) ∘ eInf.symm)) at h
    rw [heq, hlim] at h
    exact h
  have hblock := blockState_tendsto
    (fun k => rawGenerator (A₀ (φ k)) β (time (φ k)))
    (fun k => rawGenerator (A₁ (φ k)) α (time (φ k))) G₀ G₁ hG₀ hG₁
  have hleft : Tendsto (fun k => Matrix.reindex eInf eInf
      (blockState (rawGenerator (A₀ (φ k)) β (time (φ k)))
        (rawGenerator (A₁ (φ k)) α (time (φ k))))) atTop
      (𝓝 (Matrix.reindex eInf eInf (blockState G₀ G₁))) :=
    ((continuous_id.matrix_reindex eInf eInf).tendsto (blockState G₀ G₁)).comp hblock
  have hright : Tendsto (fun k => spectralState (E (φ k)) (rho (φ k)))
      atTop (𝓝 (spectralState EInf rhoInf)) :=
    spectralState_tendsto (E ∘ φ) EInf (rho ∘ φ) rhoInf hE hrho
  have heq : (fun k => Matrix.reindex eInf eInf
      (blockState (rawGenerator (A₀ (φ k)) β (time (φ k)))
        (rawGenerator (A₁ (φ k)) α (time (φ k))))) =
      (fun k => spectralState (E (φ k)) (rho (φ k))) := by
    funext k
    have hk := crossed_raw_generator_sorted_spectral
      (A₀ (φ k)) (A₁ (φ k)) (hA₀ (φ k)) (hA₁ (φ k))
      α β (time (φ k))
    dsimp only at hk
    rw [hsort k] at hk
    exact hk
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

theorem physical_crossed_same_frame_admissible_subsequence
    (A₀ A₁ C₀ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef) (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ)
    (hC₀ : ∀ k, (C₀ k).PosSemidef ∧ C₀ k ≤ τ)
    (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : IsUnit (C149.DRE41.NoisyOutputOrder.frame (H := H) V)) :
    let raw k := crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let sortedFrame k := crossedSortedFrame (A₀ k) (A₁ k)
      (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
    let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ (raw k)
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (C₀lim G₀ G₁ : Matrix H H ℂ),
      StrictMono φ ∧ (∀ k, e (φ k) = eInf) ∧
      Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) ∧
      Tendsto (fun k => (sortedFrame (φ k) : Matrix
        (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) atTop
        (𝓝 (EInf : Matrix _ _ ℂ)) ∧
      Tendsto (C₀ ∘ φ) atTop (𝓝 C₀lim) ∧
      Tendsto (fun k => rawGenerator (A₀ (φ k)) β (time (φ k))) atTop (𝓝 G₀) ∧
      Tendsto (fun k => rawGenerator (A₁ (φ k)) α (time (φ k))) atTop (𝓝 G₁) ∧
      (∀ i : H ⊕ H, 0 ≤ rhoInf (eInf i) ∧
        rhoInf (eInf i) ≤ Sum.elim (fun _ : H => β) (fun _ : H => α) i) ∧
      0 ≤ G₀ ∧ G₀ ≤ β • (1 : Matrix H H ℂ) ∧
      0 ≤ G₁ ∧ G₁ ≤ α • (1 : Matrix H H ℂ) ∧
      G₀ * τ * G₁ = 0 ∧
      Matrix.reindex eInf eInf (blockState G₀ G₁) =
        spectralState EInf rhoInf := by
  dsimp only
  obtain ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, he, ht, hraw, hE, hC₀, hG₀, hG₁,
    hbounds, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap, hcompat⟩ :=
    physical_crossed_raw_admissible_subsequence A₀ A₁ C₀ τ
      hA₀ hA₁ hsum hC₀ hτ1 time htime htime1 α β hα hαβ V hV
  refine ⟨φ, eInf, rhoInf, EInf, C₀lim, G₀, G₁,
    hφ, he, ht, hraw, hE, hC₀, hG₀, hG₁,
    hbounds, hG₀nonneg, hG₀cap, hG₁nonneg, hG₁cap,
    hcompat, ?_⟩
  exact physical_same_frame_generator_limit A₀ A₁ hA₀ hA₁ time α β
    φ eInf rhoInf EInf G₀ G₁ he hraw hE hG₀ hG₁


end C149.DRE44.SameFrameGeneratorJoin
