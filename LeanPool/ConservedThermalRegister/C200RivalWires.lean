/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200SumWires

/-! # Actual native rival lookup table using gated bit mass accumulation -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Finset

/-- One tuple difference in the manuscript's pair of boundary carries. -/
def diffW {L k : ℕ} (a b : Bundle L k) : Bundle L k × ℕ :=
  let z := Vector.ofFn fun j : Fin (k + 1) => minusMod L (inWord (b j)) (inWord (a j))
  (fun j => residue L z[j].1, ∑ j : Fin (k + 1), z[j].2)
theorem diffW_spec {L k : ℕ} (a b : Bundle L k) :
    (diffW a b).1 = b - a ∧ (diffW a b).2 ≤ (k + 1) * (9 * L + 1) :=
  by
  have s (j : Fin (k + 1)) :=
    minusMod_spec L (inWord (b j)) (inWord (a j)) (inWord_spec _).2 (inWord_spec _).2
  constructor
  · funext j; simp [diffW, (s j).1, (inWord_spec _).1]
  · simpa [diffW] using sum_le_sum (s := univ) (fun (j : Fin (k + 1)) _ => (s j).2.2)

/-- Compute and store every native difference, retaining multiplicity and
orientation. The list and gate count arise in the same traversal. -/
def pairW {L k : ℕ} (xs : List (Bundle L k)) : List (Bundle L k) × ℕ :=
  let all := xs.flatMap fun a => xs.map fun b => diffW a b
  (all.map Prod.fst, (all.map Prod.snd).sum)

/-- A uniformly bounded list of measured tasks has linearly bounded total cost. -/
theorem listPrice {X : Type*} (xs : List X) (f : X → ℕ) (B : ℕ) (bd : ∀ x, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul];
    have h := bd a; omega

theorem pairW_spec {L k : ℕ} (xs : List (Bundle L k)) :
    (pairW xs).1 = pairs xs ∧ (pairW xs).2 ≤ xs.length ^ 2 * ((k + 1) * (9 * L + 1)) :=
  by
  let all := xs.flatMap fun a => xs.map fun b => (a, b)
  have eq :
    (xs.flatMap fun a => xs.map fun b => diffW a b) = all.map fun p => diffW p.1 p.2 := by
    simp [all, List.map_flatMap, List.map_map, Function.comp_def]
  have l : all.length = xs.length ^ 2 := by simp [all, List.length_flatMap, pow_two]
  constructor
  · simp [pairW, pairs, List.map_flatMap, List.map_map, Function.comp_def, (diffW_spec ..).1]
  · simpa [pairW, eq, List.map_map, Function.comp_def, l] using
      listPrice all (fun p => (diffW p.1 p.2).2) ((k + 1) * (9 * L + 1))
        (fun p => (diffW_spec p.1 p.2).2)

/-- One actual full-width wire sum, with every rival-fiber query paid. Native
input rows are scanned in their original order, without random-access arithmetic. -/
def rivalColumn {L k : ℕ} (H : ℕ) (t : Fin (nativeAlphabet L k).size → List Bool)
    (bits : Vector Bool (nativeAlphabet L k).size) (diff : List (Bundle L k)) (x : G L) :=
  sumIfW H (nativeAlphabet L k).size t
    (fun i => candidateWire bits diff ((nativeAlphabet L k).label i) x)

/-- Native mixed-radix address and label are two-sided inverses. -/
theorem label_index_right (L k : ℕ) (i : Fin (nativeAlphabet L k).size) :
    (nativeAlphabet L k).index ((nativeAlphabet L k).label i) = i :=
  by
  let z : Fin ((2 ^ L) ^ (k + 1)) := i
  calc
    _ = finFunctionFinEquiv (finFunctionFinEquiv.symm z) :=
      by
      change finFunctionFinEquiv (fun j => _) = _
      congr 1; funext j; apply Fin.ext;
      exact ZMod.val_natCast_of_lt (finFunctionFinEquiv.symm z j).isLt
    _ = _ := finFunctionFinEquiv.apply_symm_apply z

theorem rivalColumn_spec {L k : ℕ} (H : ℕ) (pos : 0 < H)
    (t : Fin (nativeAlphabet L k).size → List Bool) (width : ∀ i, (t i).length ≤ H)
    (bits : Vector Bool (nativeAlphabet L k).size) (hs : List (Bundle L k)) (x : G L) (D : ℕ)
    (mass : ∑ v : Bundle L k, value (t ((nativeAlphabet L k).index v)) = D)
    (fit : D < 2 ^ H) :
    let n := fun v => value (t ((nativeAlphabet L k).index v))
    value (rivalColumn H t bits (pairs hs) x).1 = rivalNumerator n (lookup bits) hs x ∧
      (rivalColumn H t bits (pairs hs) x).1.length = H ∧
        (rivalColumn H t bits (pairs hs) x).2 ≤
          (nativeAlphabet L k).size *
                (macPrice H +
                  hs.length ^ 2 *
                    (4 * (nativeAlphabet L k).size + (k + 1) * (23 * L + 3) + 1)) +
              2 * H +
            1 :=
  by
  intro n
  let g := fun i => candidateWire bits (pairs hs) ((nativeAlphabet L k).label i) x
  let N := rivalNumerator n (lookup bits) hs x
  have eq : (∑ i, if (g i).1 then value (t i) else 0) = N :=
    by
    unfold N rivalNumerator; rw [← sum_native_index]
    apply sum_congr rfl; intro i _
    simp [g, (candidateWire_spec ..).1, n, label_index_right]
  have small : (∑ i, if (g i).1 then value (t i) else 0) < 2 ^ H :=
    eq.trans_lt ((rivalNumerator_le n D mass (lookup bits) hs x).trans_lt fit)
  have s :=
    sumIfW_spec H _ pos t g width _
      (fun i => (candidateWire_spec bits (pairs hs) ((nativeAlphabet L k).label i) x).2) small
  simpa only [rivalColumn, g, eq, (pairs_spec hs).2] using s
end C200.Coding.InnerBits
