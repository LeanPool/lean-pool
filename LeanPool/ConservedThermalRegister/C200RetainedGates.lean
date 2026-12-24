/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ExpurgateWords

/-! # Original inclusive expurgation bitmap with complete bit-gate accounting -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- Multiply by a design constant with a literal W-wire representation. Do
not discard high product wires: comparison remains correct near equality. -/
def scaleWord (W A : ℕ) (x : List Bool) :=
  times (word W A) x

theorem scaleWord_spec (W A : ℕ) (x : List Bool) (fits : A < 2 ^ W) (len : x.length = W) :
    value (scaleWord W A x).1 = A * value x ∧
      (scaleWord W A x).1.length ≤ 3 * W ∧ (scaleWord W A x).2 ≤ W * (6 * (3 * W) + 1) :=
  by
  have a := word_spec W A fits; have t := times_value_width (word W A) x
  have b := times_gates (word W A) x
  have sz := t.2; rw [a.2, len] at sz b
  refine ⟨by simpa [scaleWord, a.1] using t.1, by unfold scaleWord; omega, ?_⟩
  unfold scaleWord; apply b.trans; gcongr; omega

/-- One comparison after the global numerator has been formed; charge both
the matrix row and the full precision unsigned comparator. -/
def retainOne {L j : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (c : Fin j → G L) (i : Fin j)
    (rhs : List Bool) :=
  let row := ownRiskWord H W t c i
  let left := scaleWord W (2 ^ L) row.1
  let cmp := leWire left.1 rhs
  (cmp.1, row.2 + left.2 + cmp.2 + W + 1)

theorem retainOne_spec {L j : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H) (c : Fin j → G L)
    (i : Fin j) (rhs : List Bool) (right : rhs.length ≤ 3 * W)
    (fit : wordNum (riskNum t) c i < 2 ^ W) (coef : 2 ^ L < 2 ^ W) :
    (retainOne H W t c i rhs).1 = decide (2 ^ L * wordNum (riskNum t) c i ≤ value rhs) ∧
      (retainOne H W t c i rhs).2 ≤
        j * (macPrice W + 9 * L + 1 + H * (4 * 2 ^ L)) + 2 * W + 1 + W * (6 * (3 * W) + 1) +
              18 * W +
            W +
          1 :=
  by
  have s := ownRiskWord_spec H W pos hw t width c i fit
  have a := scaleWord_spec W (2 ^ L) (ownRiskWord H W t c i).1 coef s.2.1
  have z := leWire_spec (scaleWord W (2 ^ L) (ownRiskWord H W t c i).1).1 rhs
  constructor
  · simp only [retainOne, z.1, a.1, s.1]
  · have cb : (leWire (scaleWord W (2 ^ L) (ownRiskWord H W t c i).1).1 rhs).2 ≤ 18 * W := by
      rw [z.2];
      calc
        _ ≤ 6 * (3 * W) := Nat.mul_le_mul_left _ (max_le a.2.1 right)
        _ = _ := by ring
    have sa := s.2.2; have aa := a.2.2; unfold retainOne; dsimp only; omega

/-- Original finite bitmap for the outer-symbol map. The native total and
right-hand threshold are shared across all rows, not recomputed per center. -/
def retainedWire {L m : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (c : Fin (2 * m) → G L) :=
  let total := alphabetTotal W t
  let rhs := scaleWord W (2 * (2 * m - 1)) total.1
  let rows := Vector.ofFn fun i : Fin (2 * m) => retainOne H W t c i rhs.1
  (rows.map Prod.fst, total.2 + rhs.2 + W + 1 + ∑ i : Fin (2 * m), rows[i].2)

theorem retainedWire_spec {L m : ℕ} (H W : ℕ) (pos : 0 < W) (hw : H ≤ W)
    (t : Fin (2 ^ L) → List Bool) (width : ∀ i, (t i).length = H) (c : Fin (2 * m) → G L)
    (fit : ∀ i, wordNum (riskNum t) c i < 2 ^ W) (all : (∑ x : G L, riskNum t x) < 2 ^ W)
    (lcoef : 2 ^ L < 2 ^ W) (rcoef : 2 * (2 * m - 1) < 2 ^ W) :
    (∀ i : Fin (2 * m),
        (retainedWire H W t c).1[i] = decide (i ∈ intRetained (riskNum t) c)) ∧
      (retainedWire H W t c).2 ≤
        (2 ^ L * (macPrice W + H) + 2 * W + 1) + W * (6 * (3 * W) + 1) + W + 1 +
          (2 * m) *
            ((2 * m) * (macPrice W + 9 * L + 1 + H * (4 * 2 ^ L)) + 2 * W + 1 +
                    W * (6 * (3 * W) + 1) +
                  18 * W +
                W +
              1) :=
  by
  have tot := alphabetTotal_spec H W pos hw t width all
  let r := scaleWord W (2 * (2 * m - 1)) (alphabetTotal W t).1
  have rs := scaleWord_spec W (2 * (2 * m - 1)) (alphabetTotal W t).1 rcoef tot.2.1
  have row (i : Fin (2 * m)) := retainOne_spec H W pos hw t width c i r.1 rs.2.1 (fit i) lcoef
  constructor
  · intro i; simpa [retainedWire, r, intRetained, rs.1, tot.1] using (row i).1
  · have cb := sum_le_sum (s := univ) (fun (i : Fin (2 * m)) _ => (row i).2)
    have tt := tot.2.2; have rr := rs.2.2
    simpa [retainedWire, r] using
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add tt rr) W) 1)
        cb
end C200.Coding.InnerBits
