/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.FamilyRectangle
public import LeanPool.BurnsideX.ART.Semicanonical.CertificationChoice
public import Mathlib.Data.Nat.Basic

/-! # Independent boundary changes for either certified side orientation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include h

/-- Left and right neighbour effects add independently on the same positioned
signed occurrence, whether its own original label is turned or unturned. -/
theorem rank_certification_signed_length_rectangle (T : Finset (Fin N)) (i j k : Fin N)
    (hij : i < j) (hjk : j < k) (hi : i ∉ T) (hk : k ∉ T) :
    (signedOcc T j).2.1.length + (signedOcc (insert k (insert i T)) j).2.1.length =
      (signedOcc (insert i T) j).2.1.length + (signedOcc (insert k T) j).2.1.length := by
  classical
  have hji : j ≠ i := ne_of_gt hij
  have hkj : j ≠ k := ne_of_lt hjk
  have hki : k ≠ i := ne_of_gt (hij.trans hjk)
  have hnotK : k ∉ insert i T := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · exact hki heq
    · exact hk hmem
  have hnotI : i ∉ insert k T := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · exact hki heq.symm
    · exact hi hmem
  let corner := fun l s : Bool => if s then insert k (if l then insert i T else T)
    else if l then insert i T else T
  let core := sideCores j (if j ∈ T then true else false)
  have hrect := rank_turn_family_length_rectangle m n r E i j k hij hjk (lengths j) core
    (fun l s => words (corner l s)) (fun l s => signedOcc (corner l s) j)
    (fun l s => signedRoots (corner l s) j)
    (fun l s => signedLeft (corner l s) j) (fun l s => signedRight (corner l s) j)
    (h.core_decomposition T j)
    (h.face T i hi j hji) (h.face T k hk j hkj)
    (by simpa only [corner, core, ite_true, Bool.false_eq_true, ite_false,
        Finset.mem_insert, hji, false_or] using
      h.face (insert i T) k hnotK j hkj)
    (by simpa only [corner, core, ite_true, Bool.false_eq_true, ite_false,
        Finset.mem_insert, hkj, false_or, Finset.insert_comm] using
      h.face (insert k T) i hnotI j hji)
  exact hrect.1

end

end BurnsideX.Proof
