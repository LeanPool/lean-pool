/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanPool.FPPFluctuations.Lattice.ScLim

/-! Compact-window control and upper-tail transfer for a deterministic limit field. -/

public section

namespace FPPLattice

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)

theorem sc_central_dirac_of_profile (Λ : ProbabilityMeasure Field) (H : ℝ → ℝ)
    (hH : Continuous H) (hΛ : ∀ᵐ f : Field ∂(Λ : Measure Field), ∀ z, f z = H (z 1 - z 0)) :
    Λ = (⟨Measure.dirac
      (⟨fun z : Plane => H (z 1 - z 0), hH.comp ((PiLp.continuous_apply 2 _ 1).sub
        (PiLp.continuous_apply 2 _ 0))⟩ : Field), inferInstance⟩ : ProbabilityMeasure Field) := by
  let f₀ : Field := ⟨fun z => H (z 1 - z 0), hH.comp ((PiLp.continuous_apply 2 _ 1).sub
    (PiLp.continuous_apply 2 _ 0))⟩
  have hf : ∀ᵐ f : Field ∂(Λ : Measure Field), f = f₀ := hΛ.mono fun f hf => by
    ext z
    exact hf z
  apply Subtype.ext
  change (Λ : Measure Field) = Measure.dirac f₀
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases h : f₀ ∈ s
  · rw [indicator_of_mem h]
    exact (mem_ae_iff_prob_eq_one hs).mp (hf.mono fun f hf' => hf'.symm ▸ h)
  · rw [indicator_of_notMem h]
    have he : {f : Field | ¬ f ∉ s} = s := by ext f; simp
    rw [← he]
    exact ae_iff.mp (hf.mono fun f hf' => hf'.symm ▸ h)

theorem sc_central_profile_window {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (U : ℕ → Ω → Field) (hU : ∀ j, Measurable (U j))
    (Λ : ProbabilityMeasure Field) (hlim : Tendsto (fun j => P.map (U j)) atTop (𝓝 Λ))
    (H : ℝ → ℝ) (hH : Continuous H)
    (hΛ : ∀ᵐ f : Field ∂(Λ : Measure Field), ∀ z, f z = H (z 1 - z 0))
    (K : Set Plane) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => (P : Measure Ω) {ω | ∃ z ∈ K, η < |U j ω z - H (z 1 - z 0)|})
      atTop (𝓝 0) := by
  rw [sc_central_dirac_of_profile Λ H hH hΛ] at hlim
  exact sc_tendsto_compact_window_in_probability P U hU _ hlim K hK η hη

theorem sc_central_upper_tail_of_law {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (U : ℕ → Ω → Field) (hU : ∀ j, Measurable (U j))
    (Λ : ProbabilityMeasure Field) (hlim : Tendsto (fun j => P.map (U j)) atTop (𝓝 Λ))
    (H : ℝ → ℝ) (hH : Continuous H)
    (hΛ : ∀ᵐ f : Field ∂(Λ : Measure Field), ∀ z, f z = H (z 1 - z 0))
    {a : ℝ} (ha : H 0 < a) :
    Tendsto (fun j => (P : Measure Ω) {ω | a < U j ω 0}) atTop (𝓝 0) := by
  have h := sc_central_profile_window P U hU Λ hlim H hH hΛ {0} isCompact_singleton _
    (sub_pos.mpr ha)
  refine tendsto_const_nhds.squeeze h (fun _ => bot_le) fun j => measure_mono ?_
  intro ω hω
  refine ⟨0, rfl, ?_⟩
  simp only [PiLp.zero_apply, sub_self]
  exact (sub_lt_sub_right (show a < U j ω 0 from hω) _).trans_le (le_abs_self _)

theorem sc_central_measure_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (E : ι → Set Ω) (a : ℝ)
    (hE : ∀ i ∈ s, P (E i) ≤ ENNReal.ofReal a) :
    P (⋃ i ∈ s, E i) ≤ ENNReal.ofReal (s.card * a) := by
  refine (measure_biUnion_finset_le s E).trans ((Finset.sum_le_sum hE).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- An almost sure property holds somewhere outside any exceptional set of measure below one. -/
theorem sc_central_exists_good {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω)
    (E : Set Ω) (hE : P E < 1) : ∃ ω, q ω ∧ ω ∉ E := by
  by_contra! h
  have hfull : (univ : Set Ω) ≤ᵐ[P] E := hq.mono fun ω hω _ => h ω hω
  exact hE.not_ge ((measure_univ (μ := P)) ▸ measure_mono_ae hfull)

end FPPLattice
