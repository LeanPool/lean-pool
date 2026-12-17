/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RivalWires

/-! # Materialized original displacement-risk table on fully paid Boolean circuits -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Compute each ordered carry difference once, then run the conditional
joint mass sum on each displacement. The order is the original residue order. -/
def rivalBitmap {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (bits : Vector Bool (nativeAlphabet L k).size) (hs : List (Bundle L k)) :
    Vector (List Bool) (2 ^ L) × ℕ :=
  let d := pairW hs
  let q := Vector.ofFn (fun i : Fin (2 ^ L) => rivalColumn H t bits d.1 (i.val : G L))
  (q.map Prod.fst, d.2 + ∑ i : Fin (2 ^ L), q[i].2)

/-- Every rival bound used by subsequent codebook selection comes from
this exact run and fits in the same shared native mass width. -/
theorem rivalBitmap_spec {L k : ℕ} (H : ℕ) (pos : 0 < H)
    (t : Fin (nativeAlphabet L k).size → List Bool) (width : ∀ i, (t i).length ≤ H)
    (bits : Vector Bool (nativeAlphabet L k).size) (hs : List (Bundle L k)) (D : ℕ)
    (mass : ∑ v : Bundle L k, value (t ((nativeAlphabet L k).index v)) = D)
    (fit : D < 2 ^ H) :
    let n := fun v => value (t ((nativeAlphabet L k).index v))
    (∀ i : Fin (2 ^ L),
        value ((rivalBitmap H t bits hs).1[i]) =
            rivalNumerator n (lookup bits) hs (i.val : G L) ∧
          (rivalBitmap H t bits hs).1[i].length = H) ∧
      (rivalBitmap H t bits hs).2 ≤
        hs.length ^ 2 * ((k + 1) * (9 * L + 1)) +
          (2 ^ L) *
            ((nativeAlphabet L k).size *
                  (macPrice H +
                    hs.length ^ 2 *
                      (4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) + 1)) +
                2 * H +
              1) :=
  by
  intro n
  have c (i : Fin (2 ^ L)) := rivalColumn_spec H pos t width bits hs (i.val : G L) D mass fit
  have diff := pairW_spec hs
  constructor
  · intro i; simpa [rivalBitmap, diff.1] using And.intro (c i).1 (c i).2.1
  · have p := sum_le_sum (s := univ) (fun (i : Fin (2 ^ L)) _ => (c i).2.2)
    simpa [rivalBitmap, diff.1] using Nat.add_le_add diff.2 p
end C200.Coding.InnerBits
