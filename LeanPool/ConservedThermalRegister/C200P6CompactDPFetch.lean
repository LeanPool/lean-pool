/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactDPArithmetic

/-! # storage and readout Compact dynamic programming Fetch -/

@[expose] public section

namespace C200.P6.Denotation
open C200.Coding C200.Coding.InnerBits C200.Coding.Resource C200.Protected.Gates
open U3 Finset

private theorem offsetWire_exactFee (L i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (x : DPSite b) :
    (offsetWire L i blank read j x).2 =
      (6 * L + 3 + i * (11 * L + 5) + (L - (i + 1))) +
                (if dpDigit x < 0 then 13 * L + 3 else 2 * L + 1) +
              ((productMeter (bits L (dpWeight L i).val) L).2 + 2 * L + 1) +
            2 * L +
          1 +
        (k + 1) * (9 * L + 1) :=
  by
  let a := (shiftWeight L i).1
  let c := (siteWire L x).1
  let v := (timesMod L a c).1
  let z := pad L []
  have cc := (siteWire_spec L x).2.1
  have vc : v.length = L := (pad_spec ..).1
  have zc : z.length = L := (pad_spec ..).1
  have one (r : Fin (k + 1)) :
    (minusMod L (if j = blank then v else z) (if j = read r then v else z)).2 = 9 * L + 1 :=
    minusMod_exactFee L _ _ (by split <;> assumption) (by split <;> assumption)
  have prod :
    (timesMod L a c).2 = (productMeter (bits L (dpWeight L i).val) L).2 + 2 * L + 1 :=
    by
    rw [shiftWeight_exactWord]
    change (timesMod L a c).2 = (productMeter a L).2 + 2 * L + 1
    rw [congrArg (productMeter a) cc.symm, productMeter_exact]
    rfl
  dsimp only [a, c] at prod
  dsimp only [v, z, a, c] at one
  simp [offsetWire, shiftWeight_exactFee, siteWire_exactFee, prod, one]

private theorem diffW_exactFee {L k : ℕ} (a b : Bundle L k) :
    (diffW a b).2 = (k + 1) * (9 * L + 1) :=
  by
  have each (r : Fin (k + 1)) :=
    minusMod_exactFee L (inWord (b r)) (inWord (a r)) (inWord_spec _).2 (inWord_spec _).2
  simp [diffW, each]

private theorem label_limb (L k : ℕ) (s : Fin (DPSize L k)) (r : Fin (k + 1)) :
    (nativeAlphabet L k).label s r = ((s.val / (2 ^ L) ^ r.val % 2 ^ L : ℕ) : G L) :=
  rfl

private theorem dpFetch_address (L i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (x : DPSite b) (s : Fin (DPSize L k)) :
    let move := dpWeight L i * (dpDigit x : G L)
    let address :=
      ∑ r : Fin (k + 1),
        (((s.val / (2 ^ L) ^ r.val % 2 ^ L : ℕ) : G L) - (if j = blank then move else 0) +
              (if j = read r then move else 0)).val *
          (2 ^ L) ^ r.val
    address =
      InnerBits.value
        (flatten L (k + 1)
          (diffW (offsetWire L i blank read j x).1 ((nativeAlphabet L k).label s)).1) :=
  by
  intro move address
  rw [(flatten_spec L (k + 1) _).2, (diffW_spec ..).1,
    (offsetWire_spec L i ix blank read j x).1]
  apply sum_congr rfl
  intro r _
  congr 1
  apply congrArg ZMod.val
  simp only [move, dpWeight_native, dpDigit_native, label_limb, Pi.sub_apply, scalarShift,
    Int.cast_ite, Int.cast_zero, Int.cast_mul]
  abel

/-- Full word prefix and the original total fee of each lookup. The finite
address is the same native mixed-radix address, not a newly ordered table. -/
theorem dpFetch_exact (L H i : ℕ) (ix : i ≤ L) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (x : DPSite b) (bank : Vector (List Bool) (DPSize L k))
    (s : Fin (DPSize L k)) :
    dpFetch L H i blank read j x bank s = paidFetch L H i blank read j x bank s :=
  by
  let step := offsetWire L i blank read j x
  let diff := diffW step.1 ((nativeAlphabet L k).label s)
  let addr := flatten L (k + 1) diff.1
  let w := (k + 1) * L
  have dim : 2 ^ w = DPSize L k := by simp [w, pow_mul, Nat.mul_comm]
  have address := dpFetch_address L i ix blank read j x s
  change _ = InnerBits.value addr at address
  unfold dpFetch paidFetch
  dsimp only
  rw [← taggedBank_exact]
  apply Prod.ext
  · simp only [taggedBank, romAddress, dpValue_native, address]
    apply congrArg (List.take H)
    congr 1
    change InnerBits.value addr % DPSize L k = InnerBits.value addr % 2 ^ w
    rw [dim]
  · simp only [taggedBank, offsetWire_exactFee, diffW_exactFee]
    ring

end C200.P6.Denotation
