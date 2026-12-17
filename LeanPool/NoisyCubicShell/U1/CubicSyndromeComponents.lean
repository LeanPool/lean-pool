/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicLaurentFillBox

/-! # Cubic Syndrome Components -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A site and check family; false marks A, true marks B. -/
abbrev TypedCheckSite :=
  Bool × Site

/-- The six typed contributors to the reflected cubic compatibility equation at p. -/
def incidentChecks (p : Site) : List TypedCheckSite :=
  [(false, p), (false, p - (1, 1, 0)), (false, p - (0, 0, 1)), (true, p),
    (true, p - (1, 0, 0)), (true, p - (0, 1, 0))]

/-- The typed corresponding bit of the given finite pair. -/
def typedSyndromeBit (A B : CubicLaurent) (v : TypedCheckSite) : F₂ :=
  if v.1 then B.coeff v.2 else A.coeff v.2

/-- Exact coefficient identity between the original compatibility equation and its
six type-labeled summands. -/
theorem cubic_compatibility_coeff (A B : CubicLaurent) (p : Site) :
    ((incidentChecks p).map (typedSyndromeBit A B)).sum =
      (cubicLaurentG * A + cubicLaurentF * B).coeff p :=
  by
  rw [cubicLaurent_symbols.1, cubicLaurent_symbols.2, add_mul, add_mul, add_mul, add_mul]
  simp [incidentChecks, typedSyndromeBit, cubicShift, sub_eq_add_neg, add_comm, add_assoc,
    add_left_comm, AddMonoidAlgebra.coeff_single_mul_apply]

/-- Finite syndrome restricted to the chosen typed support. -/
def syndromeRestriction (active : TypedCheckSite → Prop) (color : Bool) (A : CubicLaurent) :
    CubicLaurent := by
  classical exact AddMonoidAlgebra.ofCoeff (A.coeff.filter (fun p => active (color, p)))

theorem typedSyndromeBit_restriction (A B : CubicLaurent) (active : TypedCheckSite → Prop)
    (v : TypedCheckSite) :
    typedSyndromeBit (syndromeRestriction active false A) (syndromeRestriction active true B)
        v =
      if active v then typedSyndromeBit A B v else 0 :=
  by
  classical
  rcases v with ⟨c, p⟩
  cases c <;> simp [typedSyndromeBit, syndromeRestriction, Finsupp.filter_apply]

/-- Two active sites touch precisely when they enter any common coefficient equation. -/
def syndromeTouch (A B : CubicLaurent) (a b : TypedCheckSite) : Prop :=
  typedSyndromeBit A B a ≠ 0 ∧
    typedSyndromeBit A B b ≠ 0 ∧ ∃ p : Site, a ∈ incidentChecks p ∧ b ∈ incidentChecks p

/-- Select the connected active component containing the designated typed site. -/
def cubicSyndromeComponent (A B : CubicLaurent) (root : TypedCheckSite) (v : TypedCheckSite) :
    Prop :=
  Relation.ReflTransGen (syndromeTouch A B) root v

/-- Each active connected component is itself compatible, not only the full union.
This is the coefficient-wise graph separation needed before invoking the unique fill. -/
theorem cubicSyndromeComponent_compatible (A B : CubicLaurent)
    (h : cubicLaurentG * A = cubicLaurentF * B) (root : TypedCheckSite) :
    cubicLaurentG * syndromeRestriction (cubicSyndromeComponent A B root) false A =
      cubicLaurentF * syndromeRestriction (cubicSyndromeComponent A B root) true B :=
  by
  classical
  let K := cubicSyndromeComponent A B root
  let A' := syndromeRestriction K false A
  let B' := syndromeRestriction K true B
  have h₂ : ∀ b : F₂, b + b = 0 := by decide
  have hSum p : (cubicLaurentG * A + cubicLaurentF * B).coeff p = 0 := by
    rw [h, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₂]
  have hSum' (p : Site) : (cubicLaurentG * A' + cubicLaurentF * B').coeff p = 0 :=
    by
    rw [← cubic_compatibility_coeff]
    by_cases hs : ∃ a ∈ incidentChecks p, K a ∧ typedSyndromeBit A B a ≠ 0
    · obtain ⟨a, ha, hKa, hA⟩ := hs
      have hcon :
        (incidentChecks p).map (typedSyndromeBit A' B') =
          (incidentChecks p).map (typedSyndromeBit A B) :=
        by
        apply List.map_congr_left
        intro b hb
        rw [typedSyndromeBit_restriction]
        by_cases he : typedSyndromeBit A B b = 0
        · simp [he]
        · have hx : K b := hKa.tail ⟨hA, he, ⟨p, ha, hb⟩⟩
          simp [hx]
      rw [hcon, cubic_compatibility_coeff]
      exact hSum p
    · have hcon :
        (incidentChecks p).map (typedSyndromeBit A' B') =
          (incidentChecks p).map (fun _ => (0 : F₂)) :=
        by
        apply List.map_congr_left
        intro b hb
        rw [typedSyndromeBit_restriction]
        by_cases he : K b
        · rw [ite_eq_left he]
          by_contra hn
          exact hs ⟨b, hb, he, hn⟩
        · rw [ite_eq_right he]
      rw [hcon]
      simp
  change cubicLaurentG * A' = cubicLaurentF * B'
  apply AddMonoidAlgebra.coeff_injective
  ext p
  have hh := hSum' p
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hh
  simpa only [zero_add] using
    (ground_add_of_sum_zero
        (show 0 + (cubicLaurentG * A').coeff p + (cubicLaurentF * B').coeff p = 0 by
          simpa using hh)).symm

/-- Every isolated compatible component has its own exact finite spin filling. -/
theorem cubicSyndromeComponent_unique_filling (A B : CubicLaurent)
    (h : cubicLaurentG * A = cubicLaurentF * B) (root : TypedCheckSite) :
    ∃! q : CubicLaurent,
      syndromeRestriction (cubicSyndromeComponent A B root) false A = cubicLaurentF * q ∧
        syndromeRestriction (cubicSyndromeComponent A B root) true B = cubicLaurentG * q :=
  cubicLaurent_unique_filling _ _ (cubicSyndromeComponent_compatible A B h root)

end
end U1.Chi
