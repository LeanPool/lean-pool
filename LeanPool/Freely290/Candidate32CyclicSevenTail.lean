/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32SevenCosetTail
public import LeanPool.Freely290.Candidate32CyclicResidues
public import LeanPool.Freely290.CyclicNormShiftCover

/-! # Candidate 32 cyclic seven tail

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

/-- The candidate 32 cyclic seven tail data used to prove representability. -/
def candidate32CyclicSevenTail (c : OneTwoFiveNeighborThirtyTwoUpgradeCode)
    (e t : ℕ) (J : Fin 3 → ℤ) (data : Candidate32PrimitiveData c e t J)
    (bound : ℕ) (shifts : List ℕ)
    (cost : shifts.all (fun h ↦ decide ((-(3 * ((t * h ^ 2 : ℕ) : ℤ))) % 169 ∉
      ([0, 13, 39, 52, 117, 130, 156] : List ℤ) ∧ (t * h ^ 2 + 168) / 169 ≤ bound)) = true)
    (covered : cyclicNormShiftCover 84 candidate32CyclicSevenWord (fun h ↦ t * h ^ 2) shifts =
      2 ^ 84 - 1) :
    PeriodicShiftTailRepresentation (oneTwoFiveNeighborThirtyTwoUpgradeMatrix c) where
  period := 1
  period_pos := by decide
  cost := fun _ ↦ bound
  represents n _ hn := by
    obtain ⟨h, hh, hit⟩ := exists_norm_shift_of_cover (by decide : 0 < 84) _ shifts covered n
    obtain ⟨hp, hcost⟩ := of_decide_eq_true (List.all_eq_true.mp cost h hh)
    exact candidate32SevenPrimitiveRow (h:=h) data
      ⟨candidate32CyclicSevenResidue n (t * h ^ 2) hit, hp⟩ (hcost.trans hn)

end Freely290
