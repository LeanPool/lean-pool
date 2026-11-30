/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PhysicalSortedModelJoin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Finset.Basic

/-! A moving finite spectral sorting can be stabilized on one subsequence,
without a generic-spectrum or no-ties assumption. This is needed before
unsorting the physical moving rate-layer limit to the native two-label Y. -/

@[expose] public section


noncomputable section
open Filter Matrix
open scoped Topology ComplexOrder MatrixOrder
namespace C149.DRE44.FiniteSortYBridge

variable {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] in
/-- A sequence of finite index equivalences has a strictly increasing
subsequence with one constant equivalence, even if the original sorting
jumps forever at ties. -/
theorem finite_sort_constant_subsequence [Finite K] (e : ℕ → K ≃ L) :
    ∃ (eInf : K ≃ L) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, e (φ k) = eInf := by
  obtain ⟨eInf, hInf⟩ := Finite.exists_infinite_fiber e
  have hInf' : (e ⁻¹' {eInf}).Infinite := Set.infinite_coe_iff.mp hInf
  have hP : ∀ N : ℕ, ∃ n > N, e n = eInf := by
    intro N
    obtain ⟨n, hn, hgt⟩ := hInf'.exists_gt N
    exact ⟨n, hgt, by simpa using hn⟩
  obtain ⟨φ, hφ, he⟩ := Nat.exists_strictMono_subsequence hP
  exact ⟨eInf, φ, hφ, he⟩


/-- The physical crossed-floor extraction can be refined until the exact
finite-time sorting permutation is constant. This exposes an unsorting map
for the native two-label rate/frame and Y integral. No limiting rate, frame,
or sort is assumed; tied spectra and singular pre-floor blocks are allowed. -/
theorem physical_crossed_constant_sort_subsequence
    {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : IsUnit (C149.DRE41.NoisyOutputOrder.frame (H := H) V)) :
    let rho k := C149.DRE44.PhysicalCrossedExtraction.crossedSortedRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := C149.DRE44.PhysicalCrossedExtraction.crossedSortedFrame
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
    let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀
      (C149.DRE44.PhysicalCrossedExtraction.crossedRawRates
        (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ),
      StrictMono φ ∧
      (∀ k, e (φ k) = eInf) ∧
      Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) ∧
      Tendsto (fun k => (E (φ k) : Matrix
          (Fin (Fintype.card (H ⊕ H) - 1 + 1))
          (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) atTop
        (𝓝 (EInf : Matrix
          (Fin (Fintype.card (H ⊕ H) - 1 + 1))
          (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) ∧
      (∀ i, -Real.log 2 ≤ rhoInf i ∧ rhoInf i ≤ β) := by
  dsimp only
  let rho k := C149.DRE44.PhysicalCrossedExtraction.crossedSortedRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := C149.DRE44.PhysicalCrossedExtraction.crossedSortedFrame
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
  let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀
    (C149.DRE44.PhysicalCrossedExtraction.crossedRawRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
  obtain ⟨φ, rhoInf, EInf, _, hφ, ht, hrho, hE, _, _, hbound⟩ :=
    C149.DRE44.MovingSortedCongruence.physical_crossed_sorted_congruence_subsequence
      A₀ A₁ τ hA₀ hA₁ hsum hτ1 time htime htime1 α β hα hαβ V hV
  obtain ⟨eInf, ψ, hψ, he⟩ :=
    finite_sort_constant_subsequence (fun k => e (φ k))
  refine ⟨φ ∘ ψ, eInf, rhoInf, EInf, hφ.comp hψ, ?_,
    ht.comp hψ.tendsto_atTop, hrho.comp hψ.tendsto_atTop,
    hE.comp hψ.tendsto_atTop, hbound⟩
  intro k
  exact he k


omit [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] in
/-- Once a moving finite sort is constant on a subsequence, convergence of
sorted rates gives convergence of the original unsorted full two-label rates.
No distinct-rate or stable-sort hypothesis is needed. -/
theorem unsorted_rates_tendsto_of_constant_sort
    (e : ℕ → K ≃ L) (raw : ℕ → K → ℝ) (rho : ℕ → L → ℝ)
    (hdef : ∀ k, rho k = raw k ∘ (e k).symm)
    (φ : ℕ → ℕ) (eInf : K ≃ L) (rhoInf : L → ℝ)
    (hsort : ∀ k, e (φ k) = eInf)
    (hrho : Tendsto (rho ∘ φ) atTop (𝓝 rhoInf)) :
    Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hcoord : Tendsto (fun k => rho (φ k) (eInf i)) atTop (𝓝 (rhoInf (eInf i))) :=
    ((continuous_apply (eInf i)).tendsto rhoInf).comp hrho
  convert hcoord using 1
  · funext k
    have hh := congrArg (fun f : L → ℝ => f (eInf i)) (hdef (φ k))
    simpa only [hsort k, Function.comp_apply, Equiv.symm_apply_apply] using hh.symm
  · rfl

/-- In the actual crossed-floor pair, the same physical subsequence has a
fixed finite sort and convergent raw two-label rates. The limiting raw rates
are exactly the sorted limit pulled back by that sort; this does not identify
the source's native Y functional or assert output trace convergence. -/
theorem physical_crossed_raw_rates_subsequence
    {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hV : IsUnit (C149.DRE41.NoisyOutputOrder.frame (H := H) V)) :
    let raw k := C149.DRE44.PhysicalCrossedExtraction.crossedRawRates
      (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
    let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ (raw k)
    ∃ (φ : ℕ → ℕ)
      (eInf : (H ⊕ H) ≃ Fin (Fintype.card (H ⊕ H) - 1 + 1))
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ),
      StrictMono φ ∧
      (∀ k, e (φ k) = eInf) ∧
      Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) ∧
      (∀ i, -Real.log 2 ≤ rhoInf i ∧ rhoInf i ≤ β) := by
  dsimp only
  let raw k := C149.DRE44.PhysicalCrossedExtraction.crossedRawRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H := H)
  let e k := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ (raw k)
  let rho k := C149.DRE44.PhysicalCrossedExtraction.crossedSortedRates
    (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  obtain ⟨φ, eInf, rhoInf, EInf, hφ, hsort, ht, hrho, hE, hbound⟩ :=
    physical_crossed_constant_sort_subsequence A₀ A₁ τ
      hA₀ hA₁ hsum hτ1 time htime htime1 α β hα hαβ V hV
  have hdef (k : ℕ) : rho k = raw k ∘ (e k).symm := rfl
  have hraw : Tendsto (raw ∘ φ) atTop (𝓝 (rhoInf ∘ eInf)) :=
    unsorted_rates_tendsto_of_constant_sort e raw rho hdef φ eInf rhoInf hsort hrho
  exact ⟨φ, eInf, rhoInf, hφ, hsort, ht, hraw, hbound⟩

end C149.DRE44.FiniteSortYBridge
