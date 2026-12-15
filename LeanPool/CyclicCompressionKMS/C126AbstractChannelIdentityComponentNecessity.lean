/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126AbstractCPTPKraus
public import LeanPool.CyclicCompressionKMS.C126FiniteChannelIdentityComponentNecessity

/-!
# C126: arbitrary original finite CPTP channel necessity on the identity component

The complex-linear channel Φ is supplied with ordinary complete positivity,
trace preservation, its original exact catalyst return, and original all-input
covariance. Its finite Kraus realization is derived and equal to Φ on every
complex operator. The universal necessity conclusion therefore concerns the
literal retained T marginal of Φ(τ ⊗ ρ), in the displayed catalyst-first order.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Topology
open Matrix

namespace C126AbstractChannelIdentityComponentNecessity
open C126FiniteChannelIdentityComponentNecessity

open C126TypedCyclicPhysicalRealization C126HaarOrbitDataDraft
open C126AbstractCPTPKraus

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {G C S T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Fintype C] [Fintype S] [Fintype T]
variable [DecidableEq C] [DecidableEq S] [DecidableEq T]

/-- ORIGINAL arbitrary finite complex-linear CPTP Φ : C×S → C×T.
Every element of G₀ that stabilizes the source stabilizes the actual retained
T marginal, with no supplied Kraus family, auxiliary dilation, curve, derivative,
charge, or offblock premise. -/
theorem original_cptp_retained_target_invariance_on_identityComponent
    (Φ : Op (C × S) →ₗ[ℂ] Op (C × T))
    (hCP : CompletelyPositive Φ) (hTP : TracePreserving Φ)
    (rho : Op S) (hrho_psd : rho.PosSemidef) (hrho_trace : Matrix.trace rho = 1)
    (tau : Op C) (htau_psd : tau.PosSemidef) (htau_trace : Matrix.trace tau = 1)
    (hreturn : C126ResidualSourceCovariance.traceRight (Φ (tau ⊗ₖ rho)) = tau)
    (UC : Rep G C) (US : Rep G S) (UT : Rep G T)
    (hcov : ∀ g (X : Op (C × S)),
      Φ ((UC.matrix g ⊗ₖ US.matrix g) * X * (UC.matrix g ⊗ₖ US.matrix g)ᴴ) =
        (UC.matrix g ⊗ₖ UT.matrix g) * Φ X * (UC.matrix g ⊗ₖ UT.matrix g)ᴴ)
    (g : G) (hg : g ∈ connectedComponent (1 : G))
    (hsource : US.matrix g * rho * (US.matrix g)ᴴ = rho) :
    UT.matrix g * C126ResidualSourceCovariance.traceLeft (Φ (tau ⊗ₖ rho)) *
        (UT.matrix g)ᴴ =
      C126ResidualSourceCovariance.traceLeft (Φ (tau ⊗ₖ rho)) := by
  have hreturnK : C126ResidualSourceCovariance.traceRight
      (applyKraus (canonicalKraus Φ) (tau ⊗ₖ rho)) = tau := by
    rw [canonicalKraus_action Φ hCP]
    exact hreturn
  have hcovK : ∀ k (X : Op (C × S)),
      applyKraus (canonicalKraus Φ)
          ((UC.matrix k ⊗ₖ US.matrix k) * X * (UC.matrix k ⊗ₖ US.matrix k)ᴴ) =
        (UC.matrix k ⊗ₖ UT.matrix k) * applyKraus (canonicalKraus Φ) X *
          (UC.matrix k ⊗ₖ UT.matrix k)ᴴ := by
    intro k X
    rw [canonicalKraus_action Φ hCP, canonicalKraus_action Φ hCP]
    exact hcov k X
  have h := original_channel_retained_target_invariance_on_identityComponent
    (canonicalKraus Φ) (canonicalKraus_complete Φ hCP hTP)
    rho hrho_psd hrho_trace tau htau_psd htau_trace hreturnK
    UC US UT hcovK g hg hsource
  simpa only [canonicalKraus_action Φ hCP] using h

end C126AbstractChannelIdentityComponentNecessity
