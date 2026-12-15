/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RepeatedAllocationCandidates
public import LeanPool.C149.C149RepeatedAllocationScalar

/-! The exact finite scalar maximum is physically achievable from below in
the repeated-helper profile. This result uses constructed faithful qubit
paths and the actual channel direct sum, never an allocation equality premise. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedFiniteAllocationLower
open C149.RepeatedAllocationCandidates C149.RepeatedAllocationScalar
open C149.DRE44.FixedAnchorSupport C149DRE43AnchorRounding
open C149.DRE44.PhysicalProfileSupremum C149.DRE41.FixedOutputUmegaki
open C149.TwoEigenvalueGeometricWrapper C149.DRE44.AnchorPhysicalLimit
open C149.DRE44.QubitPhysicalProfileLower

/-- Physical lower bound for the exact finite feasible allocation maximum,
at fixed finite N, arbitrary common source noise and arbitrary exact input path. -/
theorem finiteAllocation_profile_lower {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 < xi) (hxi2 : xi ≤ 2)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠ T : ℝ in atTop,
      finiteAllocation N xi-eps ≤ noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
  have hp := product_profile_lower hN xi hxi hxi2 sigma0 sigma1
    hkappa hK hnoise x hx mode eps heps
  have hr (m : Fin (N+1)) : ∀ᶠ T : ℝ in atTop,
      (1 ≤ m.val ∧ m.val ≤ N ∧ 0≤activeInput N m.val 2 xi) →
        rankValue H N m.val (3/4) 2 xi-eps ≤
          noisyProfile (sigma0 T) (sigma1 T)
            (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
    by_cases hm : 1 ≤ m.val ∧ m.val ≤ N ∧ 0≤activeInput N m.val 2 xi
    · filter_upwards [rank_profile_lower hN hm.1 hm.2.1 xi hxi hm.2.2
        sigma0 sigma1 hkappa hK hnoise x hx mode eps heps] with T hT
      exact fun _ => hT
    · exact Eventually.of_forall (fun _ h => (hm h).elim)
  have hall := eventually_all.mpr hr
  filter_upwards [hp,hall] with T hpT hrT
  apply sub_le_iff_le_add.mpr
  apply finiteAllocation_le
  · linarith
  · intro m hm hmN hy
    have hh := hrT (⟨m,by omega⟩ : Fin (N+1)) ⟨hm,hmN,hy⟩
    exact sub_le_iff_le_add.mp hh

/-- EReal lower-limit form for joining the independently proved physical upper. -/
theorem finiteAllocation_profile_liminf {N : ℕ} (hN : 0 < N)
    (xi : ℝ) (hxi : 0 < xi) (hxi2 : xi ≤ 2)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi))
    (mode : InputMode) :
    (finiteAllocation N xi:EReal) ≤ Filter.liminf
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop := by
  apply ereal_le_liminf_of_eventual_eps_lower
  intro eps heps
  exact finiteAllocation_profile_lower hN xi hxi hxi2 sigma0 sigma1
    hkappa hK hnoise x hx mode eps heps

end C149.RepeatedFiniteAllocationLower
