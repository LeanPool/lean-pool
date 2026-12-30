/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143DrivenFiniteCore
public import LeanPool.BoseHubbardRootIdentification.C143DriveSectorBlocks

/-! Exact fixed-cutoff comparison for the normalized finite occupation core. -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate LinearPMap
namespace AbPhLean.C143DrivenDomain
open C143UncappedLadderCore C143OccupationHilbert C143OccupationHamiltonian
  C143OccupationSectorSum C143SectorHamiltonianClosure C143FiniteCoreHamiltonianFidelity
universe u
variable {V : Type u} [Fintype V]

/-- The literal drive on the existing normalized finite occupation vectors. -/
def rootDriveCore (β : ℂ) : Core V →ₗ[ℂ] Core V :=
  β • creationLinear none + (star β) • annihilationLinear none

/-- The full driven operator's action on its accepted finite occupation core. -/
def drivenCoreAction (G : SimpleGraph (Option V)) (J U : ℝ) (β : ℂ) :
    Core V →ₗ[ℂ] Core V :=
  coreHamiltonian G J U + rootDriveCore β

/-- The literal finite-core restriction of the total-number projection. -/
def coreTotalCap (Q : ℕ) : Core V →ₗ[ℂ] Core V :=
  diagLinear (fun n : Occupation V => if total n ≤ Q then (1 : ℂ) else 0)

theorem embedCore_coreTotalCap (Q : ℕ) (ψ : Core V) :
    embedCore (coreTotalCap Q ψ) = totalCap Q (embedCore ψ) := by
  ext n
  change diag (fun n : Occupation V => if total n ≤ Q then (1 : ℂ) else 0) ψ n =
    totalCap Q (embedCore ψ) n
  rw [diag_apply, totalCap_apply, embedCore_apply]
  split_ifs <;> simp

/-- The common-space B10 cap acting on exact finite occupation coordinates. -/
def cappedCoreAction (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ) :
    Core V →ₗ[ℂ] Core V :=
  coreHamiltonian G J U + (coreTotalCap Q).comp ((rootDriveCore β).comp (coreTotalCap Q))

private theorem driveOnHalf_embedCore_eq (β : ℂ) (ψ : Core V)
    (x : Hilbert V) (hx : HalfNumberDomain x) (he : x = embedCore ψ) :
    driveOnHalf β x hx = embedCore (rootDriveCore β ψ) := by
  subst x
  change driveOnHalf β (embedCore ψ) hx =
    embedCore (β • creation none ψ + (star β) • annihilation none ψ)
  simp only [driveOnHalf, creationOnHalf_embedCore, annihilationOnHalf_embedCore, map_add, map_smul]

theorem cappedHamiltonian_embedCore (G : SimpleGraph (Option V)) (J U : ℝ) (Q : ℕ) (β : ℂ)
    (ψ : Core V) :
    cappedHamiltonian G J U Q β
      ⟨embedCore ψ, (cappedHamiltonian_domain G J U Q β).symm ▸
        embedCore_mem_occupationHamiltonian G J U ψ⟩ =
      embedCore (cappedCoreAction G J U Q β ψ) := by
  have hc : cappedDrive Q β (embedCore ψ) =
      embedCore (coreTotalCap Q (rootDriveCore β (coreTotalCap Q ψ))) := by
    rw [cappedDrive_apply, driveOnHalf_embedCore_eq β (coreTotalCap Q ψ) _ _
      (embedCore_coreTotalCap Q ψ).symm, ← embedCore_coreTotalCap]
  let x := coreDomainMap G J U ψ
  have hH : occupationHamiltonian G J U x = embedCore (coreHamiltonian G J U ψ) :=
    LinearMap.congr_fun (occupationCoreAction_eq G J U) ψ
  change occupationHamiltonian G J U x + cappedDrive Q β (embedCore ψ) =
    embedCore (coreHamiltonian G J U ψ + coreTotalCap Q (rootDriveCore β (coreTotalCap Q ψ)))
  rw [hH, hc, map_add]

/-- The lifted cap equals the full driven setting at a fixed cap one above the input support. -/
theorem cappedHamiltonian_eq_driven_fixed_embedCore (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k : ℕ) (hQ : k + 1 ≤ Q) (β : ℂ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    cappedHamiltonian G J U Q β
      ⟨embedCore ψ, (cappedHamiltonian_domain G J U Q β).symm ▸
        embedCore_mem_occupationHamiltonian G J U ψ⟩ =
      drivenHamiltonian G J U hJ hU β
        ⟨embedCore ψ, embedCore_mem_occupationHamiltonian G J U ψ⟩ := by
  let x := coreDomainMap G J U ψ
  let hx : HalfNumberDomain (embedCore ψ) := halfNumberDomain_embedCore ψ
  change occupationHamiltonian G J U x + cappedDrive Q β (embedCore ψ) =
    occupationHamiltonian G J U x + driveOnHalf β (embedCore ψ) hx
  rw [cappedDrive_eq_driveOnHalf_of_supported Q k hQ β _ hx hs]

theorem occupationHamiltonian_supportedThrough (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : ℕ) (ψ : (occupationHamiltonian G J U).domain)
    (hψ : supportedThrough k (ψ : Hilbert V)) :
    supportedThrough k (occupationHamiltonian G J U ψ) := by
  apply (supportedThrough_iff_sectors k _).mpr
  intro m hm
  rw [occupationHamiltonian_sector_action, (supportedThrough_iff_sectors k _).mp hψ m hm, map_zero]

/-- One full finite occupation action increases the support ceiling by at most one. -/
theorem drivenCoreAction_supportedThrough (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : ℕ) (β : ℂ) (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    supportedThrough (k + 1) (embedCore (drivenCoreAction G J U β ψ)) := by
  let x := coreDomainMap G J U ψ
  let hx : HalfNumberDomain (embedCore ψ) := halfNumberDomain_embedCore ψ
  have hH : occupationHamiltonian G J U x = embedCore (coreHamiltonian G J U ψ) :=
    LinearMap.congr_fun (occupationCoreAction_eq G J U) ψ
  have hHs : supportedThrough k (embedCore (coreHamiltonian G J U ψ)) := by
    rw [← hH]
    exact occupationHamiltonian_supportedThrough G J U k x hs
  have hD : supportedThrough (k + 1) (embedCore (rootDriveCore β ψ)) := by
    rw [← driveOnHalf_embedCore_eq β ψ (embedCore ψ) hx rfl]
    exact driveOnHalf_supportedThrough k β _ hx hs
  intro a ha
  change embedCore (coreHamiltonian G J U ψ + rootDriveCore β ψ) a = 0
  simp only [map_add, FunLike.coe_add, Pi.add_apply, hHs a (by omega : k < total a),
    hD a ha, add_zero]

/-- The capped finite-core action also raises the support ceiling by at most one. -/
theorem cappedCoreAction_supportedThrough (G : SimpleGraph (Option V)) (J U : ℝ)
    (Q k : ℕ) (β : ℂ) (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    supportedThrough (k + 1) (embedCore (cappedCoreAction G J U Q β ψ)) := by
  let x := coreDomainMap G J U ψ
  have hH := occupationHamiltonian_supportedThrough G J U k x hs
  have hD := cappedDrive_supportedThrough Q k β (embedCore ψ) hs
  rw [← cappedHamiltonian_embedCore]
  change supportedThrough (k + 1) (occupationHamiltonian G J U x + cappedDrive Q β (embedCore ψ))
  intro a ha
  simp only [FunLike.coe_add, Pi.add_apply, hH a (by omega : k < total a), hD a ha, add_zero]

theorem cappedCoreAction_eq_drivenCoreAction (G : SimpleGraph (Option V))
    (J U : ℝ) (hJ : 0 ≤ J) (hU : 0 < U) (Q k : ℕ) (hQ : k + 1 ≤ Q) (β : ℂ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    cappedCoreAction G J U Q β ψ = drivenCoreAction G J U β ψ := by
  apply embedCore_injective
  rw [← cappedHamiltonian_embedCore,
    cappedHamiltonian_eq_driven_fixed_embedCore G J U hJ hU Q k hQ β ψ hs]
  exact drivenHamiltonian_embedCore G J U hJ hU β ψ

theorem drivenCoreAction_pow_supportedThrough (G : SimpleGraph (Option V)) (J U : ℝ)
    (k : ℕ) (β : ℂ) (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) (j : ℕ) :
    supportedThrough (k + j) (embedCore ((drivenCoreAction G J U β ^ j) ψ)) := by
  induction j with
  | zero => simpa only [Nat.add_zero, pow_zero, one_apply_eq_self] using hs
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.add_succ]
    exact drivenCoreAction_supportedThrough G J U (k + j) β _ ih

/-- All the first n iterates, including the identity at order zero, agree
at the one fixed cutoff Q when Q ≥ k+n. -/
theorem cappedCoreAction_pow_eq (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (Q k n : ℕ) (hQ : k + n ≤ Q) (β : ℂ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) :
    ∀ j ≤ n, (cappedCoreAction G J U Q β ^ j) ψ = (drivenCoreAction G J U β ^ j) ψ := by
  intro j hj
  induction j with
  | zero => simp only [pow_zero]
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih (by omega)]
    exact cappedCoreAction_eq_drivenCoreAction G J U hJ hU Q (k + j) (by omega) β _
      (drivenCoreAction_pow_supportedThrough G J U k β ψ hs j)

/-- The same fixed-cutoff agreement holds for a word of varying drive settings,
in the order in which the word acts on the input. -/
theorem cappedCoreAction_word_eq (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : 0 ≤ J) (hU : 0 < U) (Q : ℕ) (βs : List ℂ) (k : ℕ)
    (ψ : Core V) (hs : supportedThrough k (embedCore ψ)) (hQ : k + βs.length ≤ Q) :
    βs.foldl (fun x β => cappedCoreAction G J U Q β x) ψ =
      βs.foldl (fun x β => drivenCoreAction G J U β x) ψ := by
  induction βs generalizing k ψ with
  | nil => rfl
  | cons β βs ih =>
    simp only [List.foldl_cons]
    rw [cappedCoreAction_eq_drivenCoreAction G J U hJ hU Q k (by simp at hQ; omega) β ψ hs]
    exact ih (k + 1) _ (drivenCoreAction_supportedThrough G J U k β ψ hs)
      (by simp at hQ; omega)

end AbPhLean.C143DrivenDomain
