/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedRectangle
public import Mathlib.Tactic.Linarith

/-! # Additive rectangles for actual local rational measure tables -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- Every constructed local measure row has an additive left/right rectangle.
For two actual neighbours this is the marked word rectangle divided by the
fixed period length; a missing neighbour makes that axis constant. -/
theorem rank_certification_measure_table_rectangle (j : Fin N)
    (cost : Bool → Bool → Bool → ℚ)
    (hcost : ∀ own T l r, T ⊆ Finset.univ.erase j →
      (∀ i, i ⋖ j → (i ∈ T ↔ l = true)) →
      (∀ i, j ⋖ i → (i ∈ T ↔ r = true)) →
      ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) /
        (lengths j : ℚ) = cost l own r)
    (hleftBoundary : (∀ i, ¬i ⋖ j) → ∀ own r, cost false own r = cost true own r)
    (hrightBoundary : (∀ i, ¬j ⋖ i) → ∀ l own, cost l own false = cost l own true)
    (own : Bool) :
    cost false own false + cost true own true = cost true own false + cost false own true := by
  classical
  by_cases hleft : ∃ i : Fin N, i ⋖ j
  · obtain ⟨i, hij⟩ := hleft
    by_cases hright : ∃ k : Fin N, j ⋖ k
    · obtain ⟨k, hjk⟩ := hright
      have hji : j ≠ i := ne_of_gt hij.lt
      have hjkNe : j ≠ k := ne_of_lt hjk.lt
      have hik : i ≠ k := ne_of_lt (hij.lt.trans hjk.lt)
      let mask : Bool → Bool → Finset (Fin N) := fun l r =>
        (if l then {i} else ∅) ∪ (if r then {k} else ∅)
      let corner := fun l r : Bool => if own then insert j (mask l r) else mask l r
      have hsub (l r : Bool) : mask l r ⊆ Finset.univ.erase j := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
        intro heq
        subst x
        cases l <;> cases r <;> simp [mask, hji, hjkNe] at hx
      have hleftBit (l r : Bool) : ∀ p, p ⋖ j → (p ∈ mask l r ↔ l = true) := by
        intro p hp
        have heq : p = i := hp.unique_left hij
        subst p
        cases l <;> cases r <;> simp [mask, hik]
      have hrightBit (l r : Bool) : ∀ p, j ⋖ p → (p ∈ mask l r ↔ r = true) := by
        intro p hp
        have heq : p = k := hp.unique_right hjk
        subst p
        cases l <;> cases r <;> simp [mask, hik.symm]
      have hvalue (l r : Bool) :
          ((signedOcc (corner l r) j).2.1.length : ℚ) / (lengths j : ℚ) = cost l own r :=
        hcost own (mask l r) l r (hsub l r) (hleftBit l r) (hrightBit l r)
      let base : Finset (Fin N) := if own then {j} else ∅
      have hi : i ∉ base := by cases own <;> simp [base, hji.symm]
      have hk : k ∉ base := by cases own <;> simp [base, hjkNe.symm]
      have hrect := rank_certification_signed_length_rectangle hSigned base i j k hij.lt hjk.lt hi
          hk
      have hcorner (l r : Bool) : corner l r =
          (if r then insert k (if l then insert i base else base)
            else if l then insert i base else base) := by
        ext p
        cases own <;> cases l <;> cases r <;>
          simp [corner, mask, base, or_comm, or_left_comm]
      have hnat : (signedOcc (corner false false) j).2.1.length +
          (signedOcc (corner true true) j).2.1.length =
          (signedOcc (corner true false) j).2.1.length +
          (signedOcc (corner false true) j).2.1.length := by
        rw [hcorner false false, hcorner true true, hcorner true false, hcorner false true]
        exact hrect
      have hq : ((signedOcc (corner false false) j).2.1.length : ℚ) +
          ((signedOcc (corner true true) j).2.1.length : ℚ) =
          ((signedOcc (corner true false) j).2.1.length : ℚ) +
          ((signedOcc (corner false true) j).2.1.length : ℚ) := by
        simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ℚ)) hnat
      rw [← hvalue false false, ← hvalue true true, ← hvalue true false, ← hvalue false true,
        ← add_div, ← add_div, hq]
    · have hnone : ∀ k, ¬j ⋖ k := fun k hk => hright ⟨k, hk⟩
      rw [hrightBoundary hnone false own, hrightBoundary hnone true own]
      exact add_comm _ _
  · have hnone : ∀ i, ¬i ⋖ j := fun i hi => hleft ⟨i, hi⟩
    rw [hleftBoundary hnone own false, hleftBoundary hnone own true]

end

/-- The initial nondecreasing side choice for an actual rational measure row
is independent of its other boundary bit, including the equality convention. -/
theorem exists_unique_orientation_of_rational_rectangle (length : Bool → Bool → ℚ)
    (hrectangle : length false false + length true true =
      length true false + length false true) :
    ∃! b : Bool, ∀ c : Bool, length b c ≤ length (!b) c ∧
      (length b c = length (!b) c → b = false) := by
  obtain ⟨b, hb, huniq⟩ := exists_unique_nondecreasing_toggle_choice (fun b => length b false)
  have transfer : ∀ b c : Bool,
      (length b false ≤ length (!b) false ∧
        (length b false = length (!b) false → b = false)) →
      length b c ≤ length (!b) c ∧ (length b c = length (!b) c → b = false) := by
    intro b c h
    cases c with
    | false => exact h
    | true =>
      cases b with
      | false =>
        simp only [Bool.not_false] at h ⊢
        exact ⟨by linarith only [h.1, hrectangle], fun _ => True.intro⟩
      | true =>
        simp only [Bool.not_true] at h ⊢
        exact ⟨by linarith only [h.1, hrectangle], fun heq => h.2 (by linarith only [heq,
            hrectangle])⟩
  exact ⟨b, fun c => transfer b c hb, fun other hother => huniq other (hother false)⟩

end BurnsideX.Proof
