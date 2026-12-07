/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.FiveTermClock
public import LeanPool.C179Clock.C179Winding.ActualHeightField
public import LeanPool.C179Clock.C179Winding.ActualExponentialODE
public import LeanPool.C179Clock.C179Winding.FractionTransport

/-! # Same Host Fraction Data

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.SameHostFractionData
open C179Winding.ScalarTaylorGerm C179Winding.FractionTransport C179Winding.ActualExponentialODE
open C179Winding.ActualHeightField C179Analytic.PrincipalComplexHost C179Analytic.FiveTermClock
open scoped Topology UpperHalfPlane MatrixGroups
open Matrix Filter
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S
local notation "j" => algebraMap S F

private theorem independent_in_fraction {ι : Type*} (x : ι → S) (h : AlgebraicIndependent ℂ x) :
    AlgebraicIndependent ℂ (fun i => j (x i)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply h.eq_zero_of_aeval_eq_zero p
  apply IsFractionRing.injective S F
  let a := IsScalarTower.toAlgHom ℂ S F
  change a (MvPolynomial.aeval x p) = j 0
  rw [MvPolynomial.comp_aeval_apply,map_zero]
  exact hp

/-- A single literal fraction-field derivation and a single actual height
field work simultaneously for all thirteen uncentered physical host values. -/
theorem same_host_field_data {g : Fin 13 → PGL(2, ℝ)} {u v : ℍ} {y : Fin 13 → ℝ}
    {P Q : Polynomial ℝ} (hOrig : OriginalGerms g u v y P Q)
    (hInd : AlgebraicIndependent ℂ (fun i : Option (Fin 13) => jet (v.im:ℂ)
      (fun z => i.elim z (fun k => b1NativeHeightLog v.re ((g k)⁻¹ • u) z)))) :
    let c : ℂ := v.im
    let L := fun i : Fin 13 => b1NativeHeightLog v.re ((g i)⁻¹ • u)
    let E := fun i : Fin 13 => j (jet c (fun z => Complex.exp (L i z)))
    let T := fun i : Fin 13 => j (jet c (L i))
    let δ := extend (K:=F) D
    AlgebraicIndependent ℂ (fun i : Option (Fin 13) => j (jet c (fun z => i.elim z (fun k => L k
      z)))) ∧
      ∀ i, E i≠0 ∧ IsAlgebraic (heightField c) (E i) ∧ δ (E i)= E i*δ (T i) := by
  dsimp only
  refine ⟨independent_in_fraction _ hInd,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hprincipal,_⟩ := hOrig
  intro i
  let L := b1NativeHeightLog v.re ((g i)⁻¹ • u)
  have hL : AnalyticAt ℂ L (v.im:ℂ) := (hprincipal i).1
  obtain ⟨hne,he⟩ := exp_jet_ode hL
  refine ⟨(map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hne,
    actual_host_exp_algebraic _ _ (Complex.ofReal_ne_zero.mpr v.im_ne_zero) hL,?_⟩
  rw [extends_base,extends_base,← map_mul]
  exact congrArg j he
end C179Winding.SameHostFractionData
