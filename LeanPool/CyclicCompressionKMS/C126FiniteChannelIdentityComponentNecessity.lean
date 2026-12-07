/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126ActualIdentityComponentNecessity
public import LeanPool.CyclicCompressionKMS.C126FiniteKrausReturnedSource

/-!
# C126: original finite Kraus channel necessity on the identity component

The exact return and all-input covariance are premises of the original complete
Kraus channel. Its canonical returned source and ordinary continuous environment
are constructed by the accepted factory. Identity-component necessity is then
transported to the literal original retained target marginal. No Lie, compactness,
curve, derivative, charge or assumed central offblock data are required.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Topology
open Matrix

namespace C126FiniteChannelIdentityComponentNecessity

open C126TypedCyclicPhysicalRealization C126HaarOrbitDataDraft
open C126FiniteCovariantStinespring C126FiniteKrausReturnedSource

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

variable {G C S T E I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Fintype C] [Fintype S] [Fintype T] [Fintype E] [Fintype I]
variable [DecidableEq C] [DecidableEq S] [DecidableEq T] [DecidableEq E]

omit [DecidableEq T] in
/-- The ordinary partial trace transports invariance of an actual extended
output to invariance of its retained target. -/
theorem retained_invariance_of_extended_invariance
    (UT : Op T) (UE : Op E) (hUE : UEᴴ * UE = 1) (Y : Op (T × E))
    (hY : (UT ⊗ₖ UE) * Y * (UT ⊗ₖ UE)ᴴ = Y) :
    UT * C126ResidualSourceCovariance.traceRight Y * UTᴴ =
      C126ResidualSourceCovariance.traceRight Y := by
  classical
  calc
    _ = C126ResidualSourceCovariance.traceRight ((UT ⊗ₖ UE) * Y * (UT ⊗ₖ UE)ᴴ) :=
      (C126ResidualSourceCovariance.traceRight_unitary_transport UT UE hUE Y).symm
    _ = _ := congrArg C126ResidualSourceCovariance.traceRight hY

/-- ORIGINAL finite complete Kraus channel: every source-stabilizing element
of the identity component stabilizes the channel's actual retained T marginal.
All auxiliary dilation and environment data are derived from the original K. -/
theorem original_channel_retained_target_invariance_on_identityComponent
    (K : I → Rect (C × T) (C × S)) (hK : Complete K)
    (rho : Op S) (hrho_psd : rho.PosSemidef) (hrho_trace : Matrix.trace rho = 1)
    (tau : Op C) (htau_psd : tau.PosSemidef) (htau_trace : Matrix.trace tau = 1)
    (hreturn : C126ResidualSourceCovariance.traceRight
      (applyKraus K (tau ⊗ₖ rho)) = tau)
    (UC : Rep G C) (US : Rep G S) (UT : Rep G T)
    (hcov : ∀ g (X : Op (C × S)),
      applyKraus K ((UC.matrix g ⊗ₖ US.matrix g) * X *
          (UC.matrix g ⊗ₖ US.matrix g)ᴴ) =
        (UC.matrix g ⊗ₖ UT.matrix g) * applyKraus K X *
          (UC.matrix g ⊗ₖ UT.matrix g)ᴴ)
    (g : G) (hg : g ∈ connectedComponent (1 : G))
    (hsource : US.matrix g * rho * (US.matrix g)ᴴ = rho) :
    UT.matrix g * C126ResidualSourceCovariance.traceLeft (applyKraus K (tau ⊗ₖ rho)) *
        (UT.matrix g)ᴴ =
      C126ResidualSourceCovariance.traceLeft (applyKraus K (tau ⊗ₖ rho)) := by
  let d := returnedSource K hK rho hrho_psd hrho_trace tau htau_psd htau_trace hreturn
  let UB := tensorRep UT (physicalEnvironment UC US UT)
  have hinter : ∀ k, (UC.matrix k ⊗ₖ UB.matrix k) * d.V =
      d.V * (UC.matrix k ⊗ₖ US.matrix k) :=
    physicalDilation_intertwines K UC US UT hcov
  have hext := C126ActualIdentityComponentNecessity.actual_target_invariance_on_identityComponent
    d UC US UB hinter g hg hsource
  have hext' : (UT.matrix g ⊗ₖ (physicalEnvironment UC US UT).matrix g) *
        C126ResidualSourceCovariance.targetOutput rho (physicalDilation K) tau *
        (UT.matrix g ⊗ₖ (physicalEnvironment UC US UT).matrix g)ᴴ =
      C126ResidualSourceCovariance.targetOutput rho (physicalDilation K) tau := hext
  have hret := retained_invariance_of_extended_invariance
    (UT.matrix g) ((physicalEnvironment UC US UT).matrix g)
    ((physicalEnvironment UC US UT).unitary g).1
    (C126ResidualSourceCovariance.targetOutput rho (physicalDilation K) tau) hext'
  simpa only [physicalDilation_retained_target] using hret

end C126FiniteChannelIdentityComponentNecessity
