/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenTaylor
public import LeanPool.BoseHubbardRootIdentification.C143DrivenCapLimit
public import LeanPool.BoseHubbardRootIdentification.C143FixedCutoffCore

/-! # Exact common Taylor coefficients for the driven and capped settings -/

@[expose] public section

noncomputable section

open scoped LinearPMap Topology Nat

namespace AbPhLean.C143DrivenDomain

open C143UncappedLadderCore C143OccupationHilbert C143FiniteCoreHamiltonianFidelity

variable {V : Type*} [Fintype V]

/-- The exact time derivative on the lifted cap's literal finite occupation core. -/
def cappedSchrodingerCoreGenerator (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) :
    Module.End ℂ (Core V) :=
  (-Complex.I) • cappedCoreAction G J U Q β

theorem schrodingerCoreGenerator_eq_drivenCoreAction (G : SimpleGraph (Option V))
    (J U : ℝ) (β : ℂ) :
    schrodingerCoreGenerator G J U β = (-Complex.I) • drivenCoreAction G J U β := rfl

private theorem cappedSettingPropagator_hasDerivAt (G : SimpleGraph (Option V))
    (J U : ℝ) (Q : ℕ) (β : ℂ) (ψ : Core V) (t : ℝ) :
    HasDerivAt (fun s => cappedSettingPropagator G J U Q β s (embedCore ψ))
      (cappedSettingPropagator G J U Q β t
        (embedCore (cappedSchrodingerCoreGenerator G J U Q β ψ))) t := by
  let A := cappedHamiltonian G J U Q β
  let x : A.domain := ⟨embedCore ψ, (cappedHamiltonian_domain G J U Q β).symm ▸
    embedCore_mem_occupationHamiltonian G J U ψ⟩
  have h := hasDerivAt_cappedSettingPropagator G J U Q β x t
  change HasDerivAt (fun s => cappedSettingPropagator G J U Q β s (embedCore ψ))
    ((-Complex.I) • cappedSettingPropagator G J U Q β t (A x)) t at h
  have hx : A x = embedCore (cappedCoreAction G J U Q β ψ) :=
    cappedHamiltonian_embedCore G J U Q β ψ
  rw [hx] at h
  change HasDerivAt (fun s => cappedSettingPropagator G J U Q β s (embedCore ψ))
    (cappedSettingPropagator G J U Q β t
      (embedCore ((-Complex.I) • cappedCoreAction G J U Q β ψ))) t
  rw [map_smul, map_smul]
  exact h

/-- Through order `n`, the fixed cap `Q ≥ k+n` and the actual full setting have
identical Taylor coefficients on input supported through `k`. -/
theorem cappedSettingPropagator_taylor_jet (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k n : ℕ) (hQ : k + n ≤ Q) (β : ℂ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    (fun t : ℝ => cappedSettingPropagator G J U Q β t (embedCore ψ) -
      ∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * t ^ j) •
        embedCore ((schrodingerCoreGenerator G J U β ^ j) ψ)) =o[𝓝 0]
      (fun t : ℝ => t ^ n) := by
  let f : ℝ → Hilbert V := fun t => cappedSettingPropagator G J U Q β t (embedCore ψ)
  let D := cappedSchrodingerCoreGenerator G J U Q β
  have hiter (m : ℕ) : iteratedDeriv m f =
      fun t => cappedSettingPropagator G J U Q β t (embedCore ((D ^ m) ψ)) := by
    induction m with
    | zero => simp [f]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [pow_succ', mul_apply_eq_comp]
      exact (cappedSettingPropagator_hasDerivAt G J U Q β _ t).deriv
  have hd (m : ℕ) : Differentiable ℝ (iteratedDeriv m f) := by
    rw [hiter]
    exact fun t => (cappedSettingPropagator_hasDerivAt G J U Q β _ t).differentiableAt
  have hc : ContDiff ℝ n f := contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun m _ => (hd m).continuous, fun m _ => hd m⟩
  have hp (j : ℕ) (hj : j ≤ n) : (D ^ j) ψ = (schrodingerCoreGenerator G J U β ^ j) ψ := by
    dsimp only [D, cappedSchrodingerCoreGenerator]
    rw [schrodingerCoreGenerator_eq_drivenCoreAction, smul_pow, smul_pow]
    change ((-Complex.I) ^ j) • ((cappedCoreAction G J U Q β ^ j) ψ) =
      ((-Complex.I) ^ j) • ((drivenCoreAction G J U β ^ j) ψ)
    rw [cappedCoreAction_pow_eq G J U hJ hU Q k n hQ β ψ hs j hj]
  have hpoly (t : ℝ) :
      (∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * t ^ j) • embedCore ((D ^ j) ψ)) =
      ∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹ * t ^ j) •
        embedCore ((schrodingerCoreGenerator G J U β ^ j) ψ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hc
  simp only [taylor_within_apply, iteratedDerivWithin_univ, hiter, sub_zero,
    cappedSettingPropagator_zero G J U Q β, hpoly] at ht
  exact ht

/-- The difference of the two actual common-space orbits is little-o of `t^n`
at the same fixed cutoff. -/
theorem settingPropagator_sub_cappedSettingPropagator_isLittleO (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k n : ℕ) (hQ : k + n ≤ Q) (β : ℂ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    (fun t : ℝ => settingPropagator G J U hJ hU β t (embedCore ψ) -
      cappedSettingPropagator G J U Q β t (embedCore ψ)) =o[𝓝 0]
      (fun t : ℝ => t ^ n) := by
  have hf := settingPropagator_taylor_jet G J U hJ hU β ψ n
  have hc := cappedSettingPropagator_taylor_jet G J U hJ hU Q k n hQ β ψ hs
  convert hf.sub hc using 1
  funext t
  abel

end AbPhLean.C143DrivenDomain
