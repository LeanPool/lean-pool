/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireRanking
public import LeanPool.ConservedThermalRegister.C200CapNative

/-! # Wire-level full conditional acceptance bitmap at the native rank threshold -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Compute every acceptance bit using only comparisons on packed numerators. -/
def rankBitmap {L k : ℕ} (H cap : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool) :
    Vector Bool (nativeAlphabet L k).size × ℕ :=
  let tab :=
    Vector.ofFn fun i : Fin (nativeAlphabet L k).size =>
      rankQuery H cap t ((nativeAlphabet L k).label i)
  (tab.map Prod.fst, ∑ i : Fin (nativeAlphabet L k).size, tab[i].2)

/-- The materialized table is the original stable score-order table, with
equal scores kept in the same order. Charge the actual comparison-search runs. -/
theorem rankBitmap_spec {L k : ℕ} (H cap : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (width : ∀ i, (t i).length = H) :
    let n := fun v => value (t ((nativeAlphabet L k).index v))
    (rankBitmap H cap t).1 = bitmap (boolKeep n cap) ∧
      (rankBitmap H cap t).2 ≤
        (nativeAlphabet L k).size *
          (k * (9 * L + 1) + (2 ^ L) ^ 2 * (rankPrice L k H + 2 * L + 2) +
            (2 ^ L) * (12 * L + 2)) :=
  by
  intro n
  constructor
  · rw [← (runBitmap_spec n cap).1]
    apply Vector.ext; intro i hi;
    simp [rankBitmap, runBitmap, (rankQuery_spec H cap t width _).1, n]
  · let B :=
      k * (9 * L + 1) + (2 ^ L) ^ 2 * (rankPrice L k H + 2 * L + 2) + (2 ^ L) * (12 * L + 2)
    have h :
      (∑ i : Fin (nativeAlphabet L k).size,
          (rankQuery H cap t ((nativeAlphabet L k).label i)).2) ≤
        ∑ _ : Fin (nativeAlphabet L k).size, B :=
      sum_le_sum (fun i _ => (rankQuery_spec H cap t width ((nativeAlphabet L k).label i)).2)
    simpa [rankBitmap, B] using h
end C200.Coding.InnerBits
