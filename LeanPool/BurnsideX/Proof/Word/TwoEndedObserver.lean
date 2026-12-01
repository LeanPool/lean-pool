/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.PrimitiveObserverPhase
public import LeanPool.BurnsideX.Proof.Word.TwoEndedPeriodicOverlap

/-! # Combining the two literal ends of one primitive fractional observer -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The excesses of two literal end overlaps are bounded using their common
observer phase. The neighboring words can use different periods. -/
theorem observer_two_ended_period_excess_lt
    {m : ℕ} (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hCyclic : FreeGroup.IsCyclicallyReduced a.toWord)
    (body left right : List (Fin m × Bool)) (K : ℕ)
    (hBody : body <:+: (List.replicate K a.toWord).flatten)
    {d copies sL sR tL tR qL qR : ℕ} (hLength : a.toWord.length = d)
    (hLeft : left <+: body) (hRight : right <:+ body)
    (hPeriodL : left.HasPeriod qL) (hPeriodR : right.HasPeriod qR)
    (hLengthL : left.length = copies * d + tL) (hLengthR : right.length = copies * d + tR)
    (hGapL : qL + sL = copies * d) (hGapR : qR + sR = copies * d)
    (hsL : 0 < sL) (hsR : 0 < sR)
    (hSpanL : tL + sL < d) (hSpanR : tR + sR < d) :
    tL + tR < d + body.length % d := by
  obtain ⟨f, hRay, hMinimal, hAgree⟩ := exists_primitive_periodic_ray_of_fractional_word
    a ha hCyclic body K hBody
  rw [hLength] at hRay hMinimal
  have hd : 0 < d := (Nat.zero_le (tL + sL)).trans_lt hSpanL
  let ρ := body.length % d
  have hρ : ρ < d := Nat.mod_lt _ hd
  have hShiftL : d - sL + sL = d :=
    Nat.sub_add_cancel ((Nat.le_add_left sL tL).trans hSpanL.le)
  have hAnchor : tR + sR ≤ d + ρ := hSpanR.le.trans (Nat.le_add_right _ _)
  have hAnchorT : tR ≤ d + ρ := (Nat.le_add_right _ _).trans hAnchor
  have hShiftR : d + ρ - (tR + sR) + sR = d + ρ - tR := by
    apply Nat.add_right_cancel (m := tR)
    rw [Nat.add_assoc, Nat.add_comm sR tR, Nat.sub_add_cancel hAnchor, Nat.sub_add_cancel hAnchorT]
  have hWindowL : (periodicWindow f (d - sL) (tL + sL + sL)).HasPeriod sL := by
    apply (periodicWindow_hasPeriod_iff f _ _ _).mpr
    intro i hi
    have h := observer_left_port_phase_eq hRay body left hAgree hLeft hPeriodL
      hLengthL hGapL hSpanL i (Nat.lt_of_add_lt_add_right hi)
    rw [Nat.add_comm i sL, ← Nat.add_assoc, hShiftL]
    exact h
  have hWindowR : (periodicWindow f (d + ρ - (tR + sR)) (tR + sR + sR)).HasPeriod sR := by
    apply (periodicWindow_hasPeriod_iff f _ _ _).mpr
    intro i hi
    have h := observer_right_port_phase_eq hRay body right hAgree hRight hPeriodR
      hLengthR hGapR hSpanR i (Nat.lt_of_add_lt_add_right hi)
    rw [Nat.add_comm i sR, ← Nat.add_assoc, hShiftR]
    exact h
  exact twoEnded_period_excess_lt f d ρ sL sR tL tR hρ hRay hMinimal hsL hsR hSpanL hSpanR
      hWindowL hWindowR

end BurnsideX.Proof
