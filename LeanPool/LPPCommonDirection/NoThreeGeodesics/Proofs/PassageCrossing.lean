/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageCrossingPaths
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageReflection
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Swap
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement

/-!
# Crossing inequalities for passage increments

Moving the endpoint southeast decreases the east passage increment and increases the north
passage increment. Tail exchange at an intersection proves both inequalities of Lemma 2.1 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.NoThreeGeodesics

private theorem orderedPassage_eq_lastPassage (ω : WeightEnvironment)
    (x v : Lattice) (h : x ≤ v) :
    orderedPassage ω ⟨(x, v), h⟩ =
      lastPassage ω x (natDisplacement x v) := rfl

/--
Lemma 2.1(a): the east passage increment decreases when the endpoint moves weakly east and
south, even across different levels.
-/
theorem Proof.lastPassage_crossing_east
    (ω : WeightEnvironment) (x v v' : Lattice)
    (horder : v.1 ≤ v'.1 ∧ v'.2 ≤ v.2)
    (hv : x + e₁ ≤ v) (hv' : x + e₁ ≤ v') :
    reachablePassageDifference ω x (x + e₁) v' ≤
      reachablePassageDifference ω x (x + e₁) v := by
  have hxE : x ≤ x + e₁ := by
    constructor <;> simp [latticeEast]
  have hxv : x ≤ v := hxE.trans hv
  have hxv' : x ≤ v' := hxE.trans hv'
  let d := natDisplacement x v'
  let e := natDisplacement (x + e₁) v
  let d' := natDisplacement x v
  let e' := natDisplacement (x + e₁) v'
  have hd : x + ((d.1 : ℤ), (d.2 : ℤ)) = v' :=
    add_cast_natDisplacement x v' hxv'
  have he : x + e₁ + ((e.1 : ℤ), (e.2 : ℤ)) = v :=
    add_cast_natDisplacement (x + e₁) v hv
  have hd' : x + ((d'.1 : ℤ), (d'.2 : ℤ)) = v :=
    add_cast_natDisplacement x v hxv
  have he' : x + e₁ + ((e'.1 : ℤ), (e'.2 : ℤ)) = v' :=
    add_cast_natDisplacement (x + e₁) v' hv'
  -- Choose the two maximizing paths with crossed endpoints.
  obtain ⟨p, hp⟩ := exists_pathWeight_eq_lastPassage ω x d
  obtain ⟨q, hq⟩ := exists_pathWeight_eq_lastPassage ω (x + e₁) e
  have hLength : 0 < d.1 + d.2 := by
    have hEast := congrArg Prod.fst hd
    have hReach := hv'.1
    simp only [latticeEast, Prod.fst_add] at hEast hReach
    omega
  -- Their order reverses between the first and last common levels.
  obtain ⟨i, j, hMeet⟩ := paths_meet_of_east_start_and_endpoint_order p q hLength (by
    rw [p.finish, q.finish, hd, he]
    exact horder)
  -- Exchange their tails at the meeting and compare with the new passage maxima.
  have hCross := pathWeight_add_le_crossed_lastPassage ω p q i j hMeet
    (hd'.trans he.symm) (he'.trans hd.symm)
  rw [hp, hq] at hCross
  simp only [reachablePassageDifference,
    dite_eq_left (show x ≤ v' ∧ x + e₁ ≤ v' from ⟨hxv', hv'⟩),
    dite_eq_left (show x ≤ v ∧ x + e₁ ≤ v from ⟨hxv, hv⟩),
    orderedPassage_eq_lastPassage]
  change lastPassage ω x d - lastPassage ω (x + e₁) e' ≤
    lastPassage ω x d' - lastPassage ω (x + e₁) e
  linarith only [hCross]

/--
Lemma 2.1(b): the north passage increment increases when the endpoint moves weakly east and
south, even across different levels.
-/
theorem Proof.lastPassage_crossing_north
    (ω : WeightEnvironment) (x v v' : Lattice)
    (horder : v.1 ≤ v'.1 ∧ v'.2 ≤ v.2)
    (hv : x + e₂ ≤ v) (hv' : x + e₂ ≤ v') :
    reachablePassageDifference ω x (x + e₂) v ≤
      reachablePassageDifference ω x (x + e₂) v' := by
  -- Swap coordinates and reverse the endpoint comparison for the east clause.
  have horderSwap :
      v'.swap.1 ≤ v.swap.1 ∧ v.swap.2 ≤ v'.swap.2 :=
    ⟨horder.2, horder.1⟩
  have hvSwap : x.swap + e₁ ≤ v.swap := by
    constructor
    · change x.2 + 1 ≤ v.2
      have hh := hv.2
      change x.2 + 1 ≤ v.2 at hh
      exact hh
    · simpa [latticeNorth] using hv.1
  have hv'Swap : x.swap + e₁ ≤ v'.swap := by
    constructor
    · change x.2 + 1 ≤ v'.2
      have hh := hv'.2
      change x.2 + 1 ≤ v'.2 at hh
      exact hh
    · simpa [latticeNorth] using hv'.1
  have hEnvironment : environmentSwap ω = (fun z => ω z.swap) := by
    funext z
    rfl
  have hStepSwap : (x + e₂).swap = x.swap + e₁ := by
    ext <;> simp [latticeEast, latticeNorth]
  have hleft :
      reachablePassageDifference (fun z => ω z.swap) x.swap
          (x.swap + e₁) v.swap =
        reachablePassageDifference ω x (x + e₂) v := by
    rw [← hEnvironment]
    simpa only [hStepSwap] using reachablePassageDifference_reflection ω x (x + e₂) v
  have hright :
      reachablePassageDifference (fun z => ω z.swap) x.swap
          (x.swap + e₁) v'.swap =
        reachablePassageDifference ω x (x + e₂) v' := by
    rw [← hEnvironment]
    simpa only [hStepSwap] using reachablePassageDifference_reflection ω x (x + e₂) v'
  have hcross := Proof.lastPassage_crossing_east
    (fun z => ω z.swap) x.swap v'.swap v.swap horderSwap hv'Swap hvSwap
  calc
    reachablePassageDifference ω x (x + e₂) v =
        reachablePassageDifference (fun z => ω z.swap) x.swap
          (x.swap + e₁) v.swap := hleft.symm
    _ ≤ reachablePassageDifference (fun z => ω z.swap) x.swap
          (x.swap + e₁) v'.swap := hcross
    _ = reachablePassageDifference ω x (x + e₂) v' := hright

end LPP.NoThreeGeodesics
