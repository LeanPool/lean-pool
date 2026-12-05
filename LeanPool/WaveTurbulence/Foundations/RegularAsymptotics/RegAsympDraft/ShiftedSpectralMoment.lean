/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RegAsympDraft.SourceFrequencyRows
public import LeanPool.WaveTurbulence.Foundations.Incoh.SpectralPhaseFactorization
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RegAsympDraft.HalfLinkFirstMoment
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RegAsympDraft.LeafFrequencyMass
public import LeanPool.WaveTurbulence.Foundations.Incoh.LocalizedSpectralMassBound
public import LeanPool.WaveTurbulence.Foundations.RegAsymp.FrequencyArrayNorm

/-! # The actual NT frequency weight is paid by the common spectral moment -/

public section
noncomputable section
namespace WaveTurbulence.RegAsymp
open Links Incoh WithLp MeasureTheory
open scoped ENNReal

/-- Computed frequency loss of the actual C2 transpose map. -/
@[expose] def spectralFrequencyLoss (Q : RegCpl) : ℝ :=
  1+4*Real.pi*(Q.links.length:ℝ)*(1+(Q.size:ℝ))

theorem spectralFrequencyLoss_pos (Q : RegCpl) : 0 < spectralFrequencyLoss Q := by
  unfold spectralFrequencyLoss
  positivity

end WaveTurbulence.RegAsymp
