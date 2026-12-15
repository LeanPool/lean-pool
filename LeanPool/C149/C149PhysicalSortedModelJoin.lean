/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingSortedCongruence
public import LeanPool.C149.C149MovingModelLimit

/-! Source V₂ Gram bounds and sorted-rate monotonicity transported to the
actual time-dependent crossed-floor sorting. The inverse-dual threshold and
native output functional remain separate. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.PhysicalSortedModelJoin
open C149.DRE41.SortedOutputLog C149.DRE41.NoisyOutputOrder C149.DRE41.OutputLog
open C149.DRE44.PhysicalCrossedExtraction

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
/-- The already verified native qubit frame bounds survive any sorting of the
full helper space, uniformly over a moving sequence of permutations. -/
theorem canonical_sorted_frame_gram_bounds
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (e : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1)) :
    let W := Matrix.reindex e e (frame (H := H) (canonicalQubitFrame c))
    IsUnit W ∧
      (1-c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) ≤ Wᴴ*W ∧
      Wᴴ*W ≤ (1+c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) := by
  dsimp only
  obtain ⟨hV, hlo, hhi⟩ := native_frame_gram_bounds (H := H) c hc hc1
  have hframe : frame (H := H) (canonicalQubitFrame c) =
      C149.PhysicalHS.cqVectors c := canonical_frame_eq c
  rw [hframe]
  refine ⟨hV.map (Matrix.reindexAlgEquiv ℂ ℂ e), ?_, ?_⟩
  · simpa only [reindex_real_smul_one, reindex_gram] using reindex_order e hlo
  · simpa only [reindex_real_smul_one, reindex_gram] using reindex_order e hhi

/-- Antitonicity of finite sorted rate vectors survives their pointwise
convergent physical subsequence. -/
theorem antitone_limit_of_sorted_rates
    {n : ℕ} (rho : ℕ → Fin (n + 1) → ℝ) (rhoInf : Fin (n + 1) → ℝ)
    (hrho : ∀ k, Antitone (rho k))
    (hlim : Tendsto rho atTop (𝓝 rhoInf)) : Antitone rhoInf := by
  intro i j hij
  have hi : Tendsto (fun k => rho k i) atTop (𝓝 (rhoInf i)) :=
    ((continuous_apply i).tendsto rhoInf).comp hlim
  have hj : Tendsto (fun k => rho k j) atTop (𝓝 (rhoInf j)) :=
    ((continuous_apply j).tendsto rhoInf).comp hlim
  exact le_of_tendsto_of_tendsto' hj hi (fun k => hrho k hij)


/-- The actual physical crossed-floor sorted model has a subsequential
normalized-log layer limit for the literal source V₂. The input blocks may
move and be singular before flooring; sorting and full eigenframes may jump
at ties. The inverse-dual threshold and native Y_G(C) are not identified here. -/
theorem physical_crossed_canonical_model_log_subsequence
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := fullCoordinateEquiv (H := H)
    let e k := sortedIndexEquiv e₀
      (crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
    let W k := Matrix.reindex (e k) (e k) (frame (H := H) (canonicalQubitFrame c))
    ∃ (φ : ℕ → ℕ)
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (WInf : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ),
      StrictMono φ ∧
      Tendsto (fun k => (-((time (φ k))⁻¹)) •
        CFC.log (exponentialModel (rho (φ k)) (E (φ k)) (W (φ k))
          (time (φ k)))) atTop
        (𝓝 (rateLayerOperator rhoInf EInf WInf)) := by
  dsimp only
  let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := fullCoordinateEquiv (H := H)
  let e k := sortedIndexEquiv e₀
    (crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
  let W k := Matrix.reindex (e k) (e k) (frame (H := H) (canonicalQubitFrame c))
  have hframe : IsUnit (frame (H := H) (canonicalQubitFrame c)) := by
    rw [canonical_frame_eq]
    exact (native_frame_gram_bounds (H := H) c hc hc1).1
  obtain ⟨φ, rhoInf, EInf, WInf, hφ, ht, hrho, hE, hW, hWinf, _⟩ :=
    C149.DRE44.MovingSortedCongruence.physical_crossed_sorted_congruence_subsequence
      A₀ A₁ τ hA₀ hA₁ hsum hτ1 time htime htime1 α β hα hαβ
      (canonicalQubitFrame c) hframe
  have hrho_k (k : ℕ) : Antitone (rho (φ k)) := by
    exact sortedRates_antitone _ _
  have hrhoInf : Antitone rhoInf :=
    antitone_limit_of_sorted_rates (rho ∘ φ) rhoInf hrho_k hrho
  have hbound (k : ℕ) := canonical_sorted_frame_gram_bounds
    (H := H) c hc hc1 (e (φ k))
  have hWunit (k : ℕ) : IsUnit (W (φ k)) := (hbound k).1
  have hlo (k : ℕ) :
      (1-c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) ≤
        (W (φ k))ᴴ * W (φ k) := (hbound k).2.1
  have hhi (k : ℕ) :
      (W (φ k))ᴴ * W (φ k) ≤
      (1+c) • (1 : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ) := (hbound k).2.2
  have hlog := C149.DRE44.MovingModelLimit.moving_normalized_log_tendsto
    (time ∘ φ) ht (rho ∘ φ) rhoInf (E ∘ φ) EInf (W ∘ φ) WInf
    hrho_k hrhoInf hWunit hWinf (1-c) (1+c)
    (by linarith) (by linarith) hlo hhi hrho hE hW
  refine ⟨φ, rhoInf, EInf, WInf, hφ, ?_⟩
  simpa only [Function.comp_apply] using hlog


end C149.DRE44.PhysicalSortedModelJoin
