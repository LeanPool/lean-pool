/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandDefiniteJoin
public import LeanPool.HalflineCapacityBounds.C112PositiveModes
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! The band spectral conclusion from compact signed parts. -/

@[expose] public section

open ComplexInnerProductSpace

namespace C112

/-- The CFC positive part used in the spectral argument for band compression. -/
noncomputable abbrev spectralPositivePart {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) : H →L[ℂ] H :=
  posPart A

private theorem isSelfAdjoint_signedPullback {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] K) (J : K →L[ℂ] K) (hJ : J.adjoint = J)
    (c : ℂ) (hc : (starRingEnd ℂ) c = c) :
    IsSelfAdjoint (c • T.adjoint.comp (J.comp T)) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.2
  rw [map_smulₛₗ, hc, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hJ, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

private theorem band_selfAdjoint (a b : ℝ) : IsSelfAdjoint (bandBackflow a b) :=
  isSelfAdjoint_signedPullback (bandTransform a b) bandExchange bandExchange_adjoint _
    (by simp [map_ofNat])

/-- The ordinary bounded-band backflow has arbitrarily many orthonormal modes
of each strict sign when both of its actual signed parts are compact. -/
theorem bandBackflow_modes_of_compactParts {a b : ℝ} (hab : a < b)
    (hp : IsCompactOperator ((spectralPositivePart (bandBackflow a b) :
      BandL2 a b →L[ℂ] BandL2 a b) : BandL2 a b → BandL2 a b))
    (hn : IsCompactOperator ((spectralPositivePart (-bandBackflow a b) :
      BandL2 a b →L[ℂ] BandL2 a b) : BandL2 a b → BandL2 a b))
    (n : ℕ) :
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, 0 < c i ∧ bandBackflow a b (v i) = (c i : ℂ) • v i) ∧
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, c i < 0 ∧ bandBackflow a b (v i) = (c i : ℂ) • v i) := by
  constructor
  · obtain ⟨v, c, hv, hc⟩ := PositiveModes.exists_orthonormal_modes _
      (band_selfAdjoint a b) hp (bandBackflow_positive_trials hab) n
    exact ⟨v, c, hv, fun i => ⟨(hc i).1, (hc i).2.2⟩⟩
  · obtain ⟨v, c, hv, hc⟩ := PositiveModes.exists_orthonormal_modes _
      (band_selfAdjoint a b).neg hn (bandBackflow_negative_trials hab) n
    refine ⟨v, -c, hv, fun i => ⟨neg_neg_of_pos (hc i).1, ?_⟩⟩
    simpa only [Pi.neg_apply, neg_apply, neg_neg, Complex.ofReal_neg, neg_smul]
      using congrArg Neg.neg (hc i).2.2


end C112
