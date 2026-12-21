/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPTransport
public import LeanPool.ConservedThermalRegister.C200DPRoutedLoop

/-! # Transport of the entire native carry DP to separately specified paid gates -/

@[expose] public section

namespace C200.Protected.Gates

open U3 C200.Coding C200.Coding.InnerBits Resource InnerScan Finset

/-- Materialize one complete destination array from native predecessor
    addresses, paid tagged selectors, and separately executed wire MACs. -/
def paidStep {R k p : Nat} (L H i : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (j : Fin R) (a : Sites p → List Bool)
    (v : Vector (List Bool) (nativeAlphabet L k).size) :=
  let cells := Vector.ofFn (paidCell L H i blank read j a v)
  (cells.map Prod.fst, ∑ s : Fin (nativeAlphabet L k).size, cells[s].2)

theorem paidStep_exact {R k p : Nat} (L H i : Nat) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (a : Sites p → List Bool)
    (v : Vector (List Bool) (nativeAlphabet L k).size) :
    paidStep L H i blank read j a v = routeStep L H i blank read j a v :=
  by
  have cell : paidCell L H i blank read j a v = routeCell L H i blank read j a v :=
    funext fun s => paidCell_exact L H i blank read j a v s
  simp only [paidStep, routeStep, cell]

/-- Execute every raw row in the physically specified order, billing row
    address and word work in the single meter. -/
def paidBatch {R k p : Nat} (L H i : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (a : Fin R → Sites p → List Bool) :
    (m : Nat) →
      (Fin m → Fin R) →
        (Vector (List Bool) (nativeAlphabet L k).size × Nat) →
          (Vector (List Bool) (nativeAlphabet L k).size × Nat)
  | 0, _, v => v
  | m + 1, j, v =>
    let prev := paidBatch L H i blank read a m (j ∘ Fin.castSucc) v
    let now := paidStep L H i blank read (j (Fin.last m)) (a (j (Fin.last m))) prev.1
    (now.1, prev.2 + now.2)

theorem paidBatch_exact {R k p : Nat} (L H i : Nat) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (a : Fin R → Sites p → List Bool) (m : Nat)
    (j : Fin m → Fin R) (v : Vector (List Bool) (nativeAlphabet L k).size × Nat) :
    paidBatch L H i blank read a m j v = routeBatch L H i blank read a m j v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [paidBatch, routeBatch, paidStep_exact, ih]

/-- Full native charge-difference distribution DP, working on each row and
    site without any abstract multiword multiply or random-access RAM call. -/
def paidDP {R k p : Nat} (L H : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (a : Fin R → Sites p → List Bool) :
    Nat → Vector (List Bool) (nativeAlphabet L k).size × Nat
  | 0 =>
    (Vector.ofFn (fun i => if (nativeAlphabet L k).label i = 0 then [true] else []),
      (nativeAlphabet L k).size * (2 * ((k + 1) * L) + H + 1))
  | i + 1 => paidBatch L H i blank read a R id (paidDP L H blank read a i)

/-- Every returned bit and every charged operation of the whole array
    computation are unchanged. No width premise is needed for this equality. -/
theorem paidDP_exact {R k p : Nat} (L H : Nat) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (a : Fin R → Sites p → List Bool) (t : Nat) :
    paidDP L H blank read a t = routeDP L H blank read a t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [paidDP, routeDP, paidBatch_exact, ih]

/-- Preservation of the checked cost and register width at every stage, on
    the very same native alphabet and original signed shift. -/
theorem paidDP_resources {R k p : Nat} (L H : Nat) (positive : 0 < H) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (a : Fin R → Sites p → List Bool)
    (width : ∀ j x, (a j x).length ≤ H) (t : Nat) (ix : t ≤ L) :
    let out := paidDP L H blank read a t
    let old := bitDP (nativeAlphabet L k) H (digitList p) R a (scalarShift blank read site) t
    out.1 = old.1 ∧
      (∀ s : Fin (nativeAlphabet L k).size, out.1[s].length ≤ H) ∧
        out.2 ≤
          (nativeAlphabet L k).size * (2 * ((k + 1) * L) + H + 1) +
            t * (R * ((nativeAlphabet L k).size * cellRouteFee L k p H)) :=
  by
  rw [paidDP_exact]
  exact routeDP_spec L H positive blank read a width t ix

end C200.Protected.Gates
