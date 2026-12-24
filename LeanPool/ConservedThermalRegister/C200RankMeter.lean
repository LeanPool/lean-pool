/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CountedSort

/-! # Bit- and operation-bounded construction of the original kept-fiber bitmap -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k : ℕ}

/-- The native residue traversal has no duplicates even when L=0, so the
manuscript's definitional deduplication can be omitted by the implementation. -/
theorem residues_nodup (L : ℕ) : (residues L).Nodup :=
  by
  apply List.Nodup.map_on _ List.nodup_range
  intro a ha b hb eq
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (List.mem_range.mp ha),
    ZMod.val_natCast_of_lt (List.mem_range.mp hb)] at h
  exact h

/-- Compute one kept-row membership and return the number of integer mass
comparisons and scalar equality tests actually performed. -/
def membershipMeter (n : Bundle L k → ℕ) (cap : ℕ) (s : Side L k) (z : G L) : Bool × ℕ :=
  let cmp := fun a b => decide (n (packReports s b) ≤ n (packReports s a))
  let rank := sortMeter cmp (residues L)
  let hit := anyScan (fun x => decide (x = z)) (rank.1.take cap)
  (hit.1, rank.2 + hit.2)

/-- Even the simple implementation that re-sorts per cell takes at most
N²+N comparisons per cell; it returns exactly the original fiber bitmap. -/
theorem membershipMeter_spec (n : Bundle L k → ℕ) (cap : ℕ) (s : Side L k) (z : G L) :
    (membershipMeter n cap s z).1 = boolKeep n cap s z ∧
      (membershipMeter n cap s z).2 ≤ (2 ^ L) ^ 2 + 2 ^ L :=
  by
  let cmp := fun a b => decide (n (packReports s b) ≤ n (packReports s a))
  let xs := residues L
  have S := sortMeter_spec cmp xs
  let l := ((sortMeter cmp xs).1.take cap)
  have H := anyScan_spec (fun x : G L => decide (x = z)) l
  have len : xs.length = 2 ^ L := by simp [xs, residues]
  have ls : ((sortMeter cmp xs).1).length = 2 ^ L := by rw [S.1, List.length_mergeSort, len]
  constructor
  · apply Bool.eq_iff_iff.mpr
    change (anyScan _ l).1 = true ↔ _
    rw [H.1]
    simp [boolKeep, integerList, List.dedup_eq_self.mpr (residues_nodup L), l, S.1, cmp, xs]
  · change (sortMeter cmp xs).2 + (anyScan _ l).2 ≤ _
    refine Nat.add_le_add (S.2.trans_eq (congrArg (fun t : ℕ => t ^ 2) len)) ?_
    rw [H.2]
    simp [l, ls]

/-- Materialize every Boolean at its mixed-radix array index; the sum couples
the cost to the very run that returns the bitmap. -/
def runBitmap (n : Bundle L k → ℕ) (cap : ℕ) : Vector Bool (nativeAlphabet L k).size × ℕ :=
  let tab :=
    Vector.ofFn fun i : Fin (nativeAlphabet L k).size =>
      let v := (nativeAlphabet L k).label i
      membershipMeter n cap (differences v) (v 0)
  (tab.map Prod.fst, ∑ i : Fin (nativeAlphabet L k).size, tab[i].2)

/-- No more than N^(k+1)(N²+N) comparisons to build the whole usable
bitmap, rather than an uncharged oracle for kept-atom membership. -/
theorem runBitmap_spec (n : Bundle L k → ℕ) (cap : ℕ) :
    (runBitmap n cap).1 = bitmap (boolKeep n cap) ∧
      (runBitmap n cap).2 ≤ (nativeAlphabet L k).size * ((2 ^ L) ^ 2 + 2 ^ L) :=
  by
  constructor
  · apply Vector.ext; intro i hi; simp [runBitmap, bitmap, (membershipMeter_spec ..).1]
  · unfold runBitmap; dsimp
    calc
      _ ≤ ∑ _ : Fin (nativeAlphabet L k).size, ((2 ^ L) ^ 2 + 2 ^ L) := by
        apply sum_le_sum
        intro i _;
        simpa using
          (membershipMeter_spec n cap (differences ((nativeAlphabet L k).label i))
              ((nativeAlphabet L k).label i 0)).2
      _ = _ := by simp

end C200.Coding.InnerScan
