/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6CompactPostRank

/-! # storage and readout Compact Post Rivals -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding C200.Coding.InnerScan
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

theorem diffW_exact {L k : ℕ} (a b : Reports L k) :
    diffW a b = (b - a, (k + 1) * (9 * L + 1)) :=
  by
  apply Prod.ext (diffW_spec a b).1
  simp [diffW, minusMod_fee (inWord_spec _).2 (inWord_spec _).2]

theorem pairW_exact {L k : ℕ} (xs : List (Reports L k)) :
    pairW xs =
      (xs.flatMap (fun a => xs.map fun b => b - a),
        xs.length ^ 2 * ((k + 1) * (9 * L + 1))) :=
  by
  have agg (vs : List (Reports L k)) (c : ℕ) :
    (vs.flatMap (fun _ => List.replicate xs.length c)).sum = vs.length * (xs.length * c) := by
    induction vs with
    | nil => simp
    | cons a as ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp [pairW, diffW_exact, List.map_flatMap, List.map_map, Function.comp_def, agg, pow_two,
    Nat.mul_assoc]

theorem flagW_exact {L k : ℕ} (t : Vector Bool (reportCount L k)) (v h : Reports L k)
    (x : Cyclic L) :
    flagW t v h x =
      (t[reportIndex (fun j => v j - h j - x)],
        romFee ((k + 1) * L) + (k + 1) * (23 * L + 3)) :=
  by
  apply Prod.ext
  · rw [(flagW_spec t v h x).1]
    simp only [C200.Coding.InnerScan.flagged, lookup, flagged_index]
    rfl
  · let sub := fun i : Fin (k + 1) => minusMod L (word L (v i).val) (word L (h i).val)
    let sub' := fun i : Fin (k + 1) => minusMod L (sub i).1 (word L x.val)
    have vl (y : Cyclic L) : (word L y.val).length = L := (inWord_spec y).2
    have w (i : Fin (k + 1)) : (sub i).1.length = L := (minusMod_spec L _ _ (vl _) (vl _)).2.1
    have ww (i : Fin (k + 1)) : (sub' i).1.length = L :=
      (minusMod_spec L _ _ (w _) (vl _)).2.1
    have len (n : ℕ) (f : Fin n → List Bool) (fw : ∀ i, (f i).length = L) :
      (limbs n f).length = n * L := by
      induction n with
      | zero => simp [limbs]
      | succ n ih => simp [limbs, fw, ih _ (fun i => fw i.succ), Nat.add_mul, Nat.add_comm]
    have fit :
      C200.Coding.InnerBits.value (limbs (k + 1) (fun i => (sub' i).1)) < 2 ^ ((k + 1) * L) :=
      by
      rw [← len _ _ ww]
      apply value_fits
    have fee (i : Fin (k + 1)) : (sub i).2 + (sub' i).2 + 5 * L + 1 = 23 * L + 3 :=
      by
      rw [show (sub i).2 = 9 * L + 1 from minusMod_fee (vl _) (vl _),
        show (sub' i).2 = 9 * L + 1 from minusMod_fee (w _) (vl _)]
      omega
    let q := fun i : Fin (k + 1) => ((sub' i).1, (sub i).2 + (sub' i).2 + 5 * L + 1)
    have qread (i : Fin (k + 1)) : (Vector.ofFn q)[i] = q i := by simp
    unfold flagW
    change
      (wireRead ((k + 1) * L) _ (limbs (k + 1) (fun i => (Vector.ofFn q)[i].1))).2 +
          (∑ i : Fin (k + 1), (Vector.ofFn q)[i].2) =
        _
    simp only [qread, q]
    change
      (wireRead ((k + 1) * L) _ (limbs (k + 1) (fun i => (sub' i).1))).2 +
          (∑ i : Fin (k + 1), ((sub i).2 + (sub' i).2 + 5 * L + 1)) =
        _
    simp [wireRead_fee _ fit, fee]

theorem candidate_exact {L k : ℕ} (t : Vector Bool (reportCount L k))
    (hs : List (Reports L k)) (v : Reports L k) (x : Cyclic L) :
    candidateWire t hs v x =
      (hs.any (fun h => t[reportIndex (fun j => v j - h j - x)]),
        hs.length * (romFee ((k + 1) * L) + (k + 1) * (23 * L + 3) + 1)) :=
  by simp [candidateWire, anyWire_exact, flagW_exact]

theorem rivals_exact {L k H : ℕ} (t : Fin (reportCount L k) → List Bool)
    (b : Vector Bool (reportCount L k)) (hs : List (Reports L k)) :
    rivals H t b hs = rivalBitmap H t b hs :=
  by
  let diffs := hs.flatMap fun a => hs.map fun q => q - a
  have lab (i : Fin (reportCount L k)) : reportLabel i = (nativeAlphabet L k).label i := rfl
  have eq (i : Fin (2 ^ L)) :
    rivalColumn H t b diffs (i.val : G L) =
      gatedSum H (reportCount L k) t
        (fun v =>
          (diffs.any
              (fun h =>
                b.get (reportIndex (fun j => reportLabel v j - h j - (i.val : Cyclic L)))),
            diffs.length * (romFee ((k + 1) * L) + (k + 1) * (23 * L + 3) + 1))) :=
    by
    simp only [rivalColumn, gatedSum_exact, candidate_exact, lab]
    rfl
  have df : hs.flatMap (fun a => hs.map (fun q => q - a)) = diffs := rfl
  simp [rivals, rivalBitmap, pairW_exact, df, eq, Function.comp_def]

end C200.P6.Public.Post
