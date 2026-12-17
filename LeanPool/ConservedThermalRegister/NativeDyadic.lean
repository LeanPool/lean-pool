/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.FairOrigin
public import LeanPool.ConservedThermalRegister.U3.Fibers

/-! # Native Dyadic -/

@[expose] public section

namespace C200.Physical
open Finset U3
noncomputable section

/-- The genuine native projection is an additive map, including its unit correction. -/
def nativeDrop (d : ℕ) : G (d + 1) →+ G d where
  toFun := U3.drop d
  map_zero' := by simp [U3.drop]
  map_add' := by intro x y; unfold U3.drop; rw [map_add, mul_add]

/-- Binary thermal-register addresses, without replacing cyclic addition by XOR. -/
def addressEquiv (d : ℕ) : (Fin d → Bool) ≃ G d :=
  Equiv.ofBijective addr (addr_bijective d)

/-- A predecessor and one first-site bit parameterize precisely the two physical
charge lifts, without using an arbitrary identification of a dyadic subgroup. -/
def dyadicPair (d : ℕ) : G d × Bool ≃ G (d + 1) :=
  ((Equiv.prodComm _ _).trans
    ((Equiv.refl Bool).prodCongr (addressEquiv d).symm)).trans
    ((Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).trans (addressEquiv (d + 1)))

/-- Projecting either of the two constructed lifts recovers the exact predecessor. -/
theorem dyadicPair_drop (d : ℕ) (g : G d) (b : Bool) :
    nativeDrop d (dyadicPair d (g, b)) = g := by
  change U3.drop d (addr (Fin.cons b ((addressEquiv d).symm g))) = g
  rw [drop_addr]
  simp only [Fin.cons_succ]
  exact (addressEquiv d).apply_symm_apply g

/-- The two physical lifts have the manuscript's half-period difference in the
native cyclic group, irrespective of the predecessor. -/
theorem dyadicPair_shift (d : ℕ) (g : G d) :
    dyadicPair d (g, true) = dyadicPair d (g, false) + ((2 : ℤ) ^ d : ℤ) := by
  change addr (Fin.cons true ((addressEquiv d).symm g)) =
      addr (Fin.cons false ((addressEquiv d).symm g)) + _
  unfold addr Q
  simp [raw_weighted, Fin.sum_univ_succ, bit, W, F, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The full-charge single-level maximum-likelihood bound for the two genuine U3
lifts. The predecessor codes all level-d charge and the probability is computed from
the actual signed observations at level d+1, not from independent resampled origins. -/
theorem native_fairStep (K d : ℕ) (p : G (d + 1) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) {C : ℝ} (hC : 0 ≤ C)
    (hTV : C ≤ variation p (fun x => p (x + ((2 : ℤ) ^ d : ℤ)))) :
    fairStepRisk K (AddMonoidHom.id _) p (dyadicPair d) ≤ Real.sqrt (1 - C ^ 2) ^ K / 2 := by
  have hpush : pushLaw p (AddMonoidHom.id (G (d + 1))) = p := by
    classical
    funext y
    unfold pushLaw
    rw [sum_eq_single y]
    · simp
    · intro x _ h; simp [h]
    · simp
  exact fairStep_le K (AddMonoidHom.id _) p (dyadicPair d) (((2 : ℤ) ^ d : ℤ) : G (d + 1))
    (fun g => dyadicPair_shift d g) hp pn hC (by simpa only [hpush] using hTV)
end
end C200.Physical
