/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PhysicalCrossedExtraction
public import Mathlib.Topology.MetricSpace.Sequences

/-! Finite sorting permutations can be compactified jointly with the physical
rate/frame subsequence. This is a bridge toward the moving inverse-dual layer,
not a proof of the native threshold or output profile. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.MovingSortedCongruence
open C149.DRE44.PhysicalCrossedExtraction
open C149.DRE41.SortedOutputLog C149.DRE41.NoisyOutputOrder

variable {K : Type*} [Fintype K] [DecidableEq K] {n : ℕ}

/-- A moving sort of a fixed invertible congruence has a further subsequence
with an invertible limit, including when rates tie and the sort jumps. -/
theorem finite_sorted_congruence_subsequence
    (e : ℕ → K ≃ Fin (n + 1)) (V : Matrix K K ℂ) (hV : IsUnit V) :
    ∃ (ψ : ℕ → ℕ) (WInf : Matrix (Fin (n+1)) (Fin (n+1)) ℂ),
      StrictMono ψ ∧
      Tendsto (fun k => Matrix.reindex (e (ψ k)) (e (ψ k)) V)
        atTop (𝓝 WInf) ∧ IsUnit WInf := by
  let W : (K ≃ Fin (n+1)) → Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    fun f => Matrix.reindex f f V
  have hfinite : (Set.range W).Finite := Set.finite_range W
  have hcompact : IsCompact (Set.range W) := hfinite.isCompact
  have hmem (k : ℕ) : W (e k) ∈ Set.range W := ⟨e k, rfl⟩
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := hcompact.tendsto_subseq hmem
  obtain ⟨f, rfl⟩ := hq
  refine ⟨ψ, W f, hψ, ?_, ?_⟩
  · simpa only [W, Function.comp_def] using hlim
  · exact hV.map (Matrix.reindexAlgEquiv ℂ ℂ f)


/-- The actual crossed-floor physical rate/frame extraction can be refined
once more so its time-dependent sorting of the fixed output congruence also
converges. The limit remains invertible because there are only finitely many
sorting permutations. The inverse-dual threshold and native output functional
are separate results. -/
theorem physical_crossed_sorted_congruence_subsequence
    {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    (A₀ A₁ : ℕ → Matrix H H ℂ) (τ : Matrix H H ℂ)
    (hA₀ : ∀ k, (A₀ k).PosSemidef)
    (hA₁ : ∀ k, (A₁ k).PosSemidef)
    (hsum : ∀ k, A₀ k + A₁ k = τ) (hτ1 : τ ≤ 1)
    (time : ℕ → ℝ) (htime : Tendsto time atTop atTop)
    (htime1 : ∀ k, 1 ≤ time k)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnit (frame (H := H) V)) :
    let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
    let e₀ := fullCoordinateEquiv (H := H)
    let e k := sortedIndexEquiv e₀
      (crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
    ∃ (φ : ℕ → ℕ)
      (rhoInf : Fin (Fintype.card (H ⊕ H) - 1 + 1) → ℝ)
      (EInf : Matrix.unitaryGroup (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)
      (WInf : Matrix (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ),
      StrictMono φ ∧ Tendsto (time ∘ φ) atTop atTop ∧
      Tendsto (rho ∘ φ) atTop (𝓝 rhoInf) ∧
      Tendsto (fun k => (E (φ k) : Matrix
        (Fin (Fintype.card (H ⊕ H) - 1 + 1))
        (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ))
        atTop (𝓝 (EInf : Matrix
          (Fin (Fintype.card (H ⊕ H) - 1 + 1))
          (Fin (Fintype.card (H ⊕ H) - 1 + 1)) ℂ)) ∧
      Tendsto (fun k => Matrix.reindex (e (φ k)) (e (φ k)) (frame (H := H) V))
        atTop (𝓝 WInf) ∧ IsUnit WInf ∧
      (∀ i, -Real.log 2 ≤ rhoInf i ∧ rhoInf i ≤ β) := by
  dsimp only
  let rho k := crossedSortedRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let E k := crossedSortedFrame (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k)
  let e₀ := fullCoordinateEquiv (H := H)
  let e k := sortedIndexEquiv e₀
    (crossedRawRates (A₀ k) (A₁ k) (hA₀ k) (hA₁ k) α β (time k))
  obtain ⟨φ, rhoInf, EInf, hφ, ht, hrho, hE, hbound⟩ :=
    physical_crossed_sorted_rate_frame_subsequence A₀ A₁ τ
      hA₀ hA₁ hsum hτ1 time htime htime1 α β hα hαβ
  obtain ⟨ψ, WInf, hψ, hW, hWunit⟩ :=
    finite_sorted_congruence_subsequence (fun k => e (φ k)) (frame (H := H) V) hV
  refine ⟨φ ∘ ψ, rhoInf, EInf, WInf, hφ.comp hψ,
    ht.comp hψ.tendsto_atTop, hrho.comp hψ.tendsto_atTop,
    hE.comp hψ.tendsto_atTop, ?_, hWunit, hbound⟩
  simpa only [Function.comp_def] using hW

end C149.DRE44.MovingSortedCongruence
