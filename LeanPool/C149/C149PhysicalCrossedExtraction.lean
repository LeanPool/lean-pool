/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PhysicalRateFrame

/-! Joint compactness of literal time-varying crossed-floor sorted spectral
rates and full eigenframes. The exact finite-time model is already proved in
`C149MovingCrossedSpectrum`; native threshold identification is separate. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.PhysicalCrossedExtraction
open C149.ClippedInputCost C149.DRE41.TwoLabelFixedModel
open C149.DRE41.SortedOutputLog C149.DRE44.MovingRateFrameCompact
open C149.DRE44.PhysicalRateFrame

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Exact unsorted rates of the two physical crossed additive floors. -/
def crossedRawRates (A₀ A₁ : Matrix H H ℂ)
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) : H ⊕ H → ℝ :=
  let hB₀ := additive_floor_posDef hA₀ β T
  let hB₁ := additive_floor_posDef hA₁ α T
  Sum.elim (fun i => -Real.log (hB₀.isHermitian.eigenvalues i) / T)
    (fun i => -Real.log (hB₁.isHermitian.eigenvalues i) / T)

/-- Literal full eigenframe of the two physical additive floors. -/
def crossedRawFrame (A₀ A₁ : Matrix H H ℂ)
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) : Matrix.unitaryGroup (H ⊕ H) ℂ :=
  let hB₀ := additive_floor_posDef hA₀ β T
  let hB₁ := additive_floor_posDef hA₁ α T
  blockUnitary hB₀.isHermitian.eigenvectorUnitary
    hB₁.isHermitian.eigenvectorUnitary

/-- The fixed equivalence from the two-label helper index to its finite coordinate range before
sorting the rates. -/
def e₀ : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1) :=
  fullCoordinateEquiv (H := H)

/-- Exact time-dependent sorting used by the accepted finite-time model. -/
def crossedSortedRates (A₀ A₁ : Matrix H H ℂ)
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ :=
  sortedRates e₀ (crossedRawRates A₀ A₁ hA₀ hA₁ α β T)

/-- The full physical eigenframe after the same time-dependent sorting. -/
def crossedSortedFrame (A₀ A₁ : Matrix H H ℂ)
    (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) :
    Matrix.unitaryGroup (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ :=
  let rho := crossedRawRates A₀ A₁ hA₀ hA₁ α β T
  reindexUnitary (sortedIndexEquiv e₀ rho)
    (crossedRawFrame A₀ A₁ hA₀ hA₁ α β T)

/-- Every physical sorted crossed-floor rate lies in one time-uniform compact
interval; the right block is capped by alpha and hence beta. -/
theorem crossed_sorted_rates_bounds
    {A₀ A₁ : Matrix H H ℂ} (hA₀ : A₀.PosSemidef)
    (hA₁ : A₁.PosSemidef) (hA₀1 : A₀ ≤ 1) (hA₁1 : A₁ ≤ 1)
    {α β T : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hT : 1 ≤ T)
    (i : Fin (Fintype.card (H ⊕ H) - 1 + 1)) :
    -Real.log 2 ≤ crossedSortedRates A₀ A₁ hA₀ hA₁ α β T i ∧
      crossedSortedRates A₀ A₁ hA₀ hA₁ α β T i ≤ β := by
  have hβ : 0 ≤ β := hα.trans hαβ
  have hraw (j : H ⊕ H) :
      -Real.log 2 ≤ crossedRawRates A₀ A₁ hA₀ hA₁ α β T j ∧
        crossedRawRates A₀ A₁ hA₀ hA₁ α β T j ≤ β := by
    cases j with
    | inl j =>
        simpa only [crossedRawRates, Sum.elim_inl] using
          additive_floor_eigen_rate_bounds hA₀ hA₀1 hβ hT j
    | inr j =>
        have h := additive_floor_eigen_rate_bounds hA₁ hA₁1 hα hT j
        change -Real.log 2 ≤ _ ∧ _ ≤ β
        exact ⟨h.1, h.2.trans hαβ⟩
  exact hraw ((sortedIndexEquiv e₀
    (crossedRawRates A₀ A₁ hA₀ hA₁ α β T)).symm i)

/-- Joint subsequence for the actual physical two-block source model. The
finite-time sorted rates and full frames can vary arbitrarily and spectra may
be tied or singular before the floor. There is no limit premise for them. -/
theorem physical_crossed_sorted_rate_frame_subsequence
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    ∃ (φ : ℕ → ℕ)
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ),
      StrictMono φ ∧ Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) ∧
      Tendsto (fun k => (E (φ k) : Matrix
        (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ))
        atTop (𝓝 (EInf : Matrix
          (Fin (Fintype.card (H ⊕ H) - 1 + 1))
          (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) ∧
      (∀ i, -Real.log 2 ≤ rhoInf i ∧ rhoInf i ≤ β) := by
  dsimp only
  let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  have hbound (k) (i) : -Real.log 2 ≤ rho k i ∧ rho k i ≤ β := by
    have h0 : A₀ k ≤ 1 := by
      calc
        A₀ k ≤ A₀ k + A₁ k := le_add_of_nonneg_right (hA₁ k).nonneg
        _ = τ := hsum k
        _ ≤ 1 := hτ1
    have h1 : A₁ k ≤ 1 := by
      calc
        A₁ k ≤ A₀ k + A₁ k := le_add_of_nonneg_left (hA₀ k).nonneg
        _ = τ := hsum k
        _ ≤ 1 := hτ1
    exact crossed_sorted_rates_bounds (hA₀ k) (hA₁ k) h0 h1 hα hαβ (htime1 k) i
  obtain ⟨φ, rhoInf, EInf, hφ, hrho, hE, hlimbound⟩ :=
    bounded_sorted_rate_frame_subsequence rho E (-Real.log 2) β hbound
  refine ⟨φ, rhoInf, EInf, hφ, htime.comp hφ.tendsto_atTop, hrho, hE, hlimbound⟩

end C149.DRE44.PhysicalCrossedExtraction
