/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPFetch

/-! # One data- and address-gate-complete convolution on the physical grid -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource InnerScan Finset

/-- Each signed digit is fetched from the actual predecessor bank before the
multiply-add. Bit traffic for copying the two operands is charged as well. -/
def routeCell {R k p : ℕ} (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (j : Fin R)
    (a : Sites p → List Bool) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (s : Fin (nativeAlphabet L k).size) : List Bool × ℕ :=
  let bank := SiteArray.build (fun x : Sites p => routedFetch L H i blank read j x v s)
  let q := dotBits H a (fun x => (bank.get x).1) (digitList p)
  (q.1, q.2 + ((digitList p).map (fun x => (bank.get x).2 + 2 * H + 1)).sum + H + 1)

/-- Per-cell upper bound after charging ROM data, address, tags, and MAC. -/
def cellRouteFee (L k p H : ℕ) :=
  (2 * p + 1) * macPrice H + (2 * p + 1) * (fetchFee L k H + 2 * H + 1) + H + 1

theorem routeCell_spec {R k p : ℕ} (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (a : Sites p → List Bool)
    (ha : ∀ x, (a x).length ≤ H) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (hv : ∀ s : Fin (nativeAlphabet L k).size, v[s].length ≤ H)
    (s : Fin (nativeAlphabet L k).size) :
    (routeCell L H i blank read j a v s).1 =
        (bitStep (nativeAlphabet L k) H (digitList p) a (scalarShift blank read site i j)
              v).1[s] ∧
      (routeCell L H i blank read j a v s).1.length ≤ H ∧
        (routeCell L H i blank read j a v s).2 ≤ cellRouteFee L k p H :=
  by
  let bank := SiteArray.build (fun x : Sites p => routedFetch L H i blank read j x v s)
  let b := fun x : Sites p =>
    v[(nativeAlphabet L k).index
        ((nativeAlphabet L k).label s - scalarShift blank read site i j x)]
  have e : (fun x => (bank.get x).1) = b := by
    funext x
    simpa [bank, b] using (routedFetch_spec L H i ix blank read j x v hv s).1
  have q := dotBits_spec H a b ha (fun x => hv _) (digitList p)
  have bound :
    ((digitList p).map (fun x => (bank.get x).2 + 2 * H + 1)).sum ≤
      (2 * p + 1) * (fetchFee L k H + 2 * H + 1) :=
    by
    rw [← (digitList_spec p).1]
    apply listPrice
    intro x
    simpa [bank] using
      Nat.add_le_add_right
        (Nat.add_le_add_right (routedFetch_spec L H i ix blank read j x v hv s).2 (2 * H)) 1
  let q0 := dotBits H a (fun x => (bank.get x).1) (digitList p)
  change q0.1 = _ ∧ q0.1.length ≤ _ ∧ q0.2 + _ + H + 1 ≤ _
  have eq0 : q0 = dotBits H a b (digitList p) := by unfold q0; rw [e]
  rw [eq0]
  refine ⟨by simp [bitStep, b], q.2.1, ?_⟩
  have cost := q.2.2; rw [(digitList_spec p).1] at cost
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add cost bound) _) _

/-- Materialize the full new bank; no unit-cost predecessor index remains. -/
def routeStep {R k p : ℕ} (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (j : Fin R)
    (a : Sites p → List Bool) (v : Vector (List Bool) (nativeAlphabet L k).size) :=
  let cells := Vector.ofFn (routeCell L H i blank read j a v)
  (cells.map Prod.fst, ∑ s : Fin (nativeAlphabet L k).size, cells[s].2)

theorem routeStep_spec {R k p : ℕ} (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (j : Fin R) (a : Sites p → List Bool)
    (ha : ∀ x, (a x).length ≤ H) (v : Vector (List Bool) (nativeAlphabet L k).size)
    (hv : ∀ s : Fin (nativeAlphabet L k).size, v[s].length ≤ H) :
    let y := routeStep L H i blank read j a v
    y.1 =
        (bitStep (nativeAlphabet L k) H (digitList p) a (scalarShift blank read site i j)
            v).1 ∧
      (∀ s : Fin (nativeAlphabet L k).size, y.1[s].length ≤ H) ∧
        y.2 ≤ (nativeAlphabet L k).size * cellRouteFee L k p H :=
  by
  intro y
  let each := routeCell_spec L H i ix blank read j a ha v hv
  refine ⟨?_, ?_, ?_⟩
  · apply Vector.ext; intro s hs
    simpa [y, routeStep] using (each ⟨s, hs⟩).1
  · intro s; simpa [y, routeStep] using (each s).2.1
  · simpa [y, routeStep] using (sum_le_sum (s := univ) (fun s _ => (each s).2.2))
end C200.Coding.InnerBits
