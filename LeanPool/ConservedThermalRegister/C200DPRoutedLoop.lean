/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPRoutedStep

/-! # Gate-metered traversal of every site and signed coordinate of the physical block -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding Resource InnerScan Finset

/-- Run the full ordered scalar-coordinate loop, billing fresh predecessor,
MAC and word-copy work in each row. The embedding identifies true physical
coordinates in subloops and introduces no new rate or distribution. -/
def routeBatch {R k p : ℕ} (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (a : Fin R → Sites p → List Bool) :
    (m : ℕ) →
      (Fin m → Fin R) →
        (Vector (List Bool) (nativeAlphabet L k).size × ℕ) →
          (Vector (List Bool) (nativeAlphabet L k).size × ℕ)
  | 0, _, v => v
  | m + 1, j, v =>
    let prev := routeBatch L H i blank read a m (j ∘ Fin.castSucc) v
    let q := routeStep L H i blank read (j (Fin.last m)) (a (j (Fin.last m))) prev.1
    (q.1, prev.2 + q.2)

theorem routeBatch_spec {R k p : ℕ} (L H i : ℕ) (ix : i ≤ L) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (a : Fin R → Sites p → List Bool)
    (ha : ∀ j x, (a j x).length ≤ H) (m : ℕ) (j : Fin m → Fin R)
    (v v' : Vector (List Bool) (nativeAlphabet L k).size × ℕ) (e : v.1 = v'.1)
    (hv : ∀ s : Fin (nativeAlphabet L k).size, v.1[s].length ≤ H) :
    let y := routeBatch L H i blank read a m j v
    let b :=
      bitBatch (nativeAlphabet L k) H (digitList p) m (a ∘ j)
        ((scalarShift blank read site i) ∘ j) v'
    y.1 = b.1 ∧
      (∀ s : Fin (nativeAlphabet L k).size, y.1[s].length ≤ H) ∧
        y.2 ≤ v.2 + m * ((nativeAlphabet L k).size * cellRouteFee L k p H) :=
  by
  induction m with
  | zero => simpa [routeBatch, bitBatch] using And.intro e hv
  | succ m ih =>
    obtain ⟨same, width, cost⟩ := ih (j ∘ Fin.castSucc)
    let prev := routeBatch L H i blank read a m (j ∘ Fin.castSucc) v
    have st :=
      routeStep_spec L H i ix blank read (j (Fin.last m)) (a (j (Fin.last m)))
        (ha (j (Fin.last m))) prev.1 width
    refine ⟨st.1.trans ?_, st.2.1, ?_⟩
    · change (bitStep _ _ _ _ _ prev.1).1 = (bitStep _ _ _ _ _ _).1
      have eq : prev.1 = _ := same
      rw [eq]; rfl
    · change prev.2 + (routeStep L H i blank read (j (Fin.last m)) _ prev.1).2 ≤ _
      rw [Nat.succ_mul m, ← Nat.add_assoc]
      exact Nat.add_le_add cost st.2.2

/-- Compute the physical DP from its public delta input. Initial equality
tests compare fixed state labels with zero, charging their full bit widths. -/
def routeDP {R k p : ℕ} (L H : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (a : Fin R → Sites p → List Bool) : ℕ → Vector (List Bool) (nativeAlphabet L k).size × ℕ
  | 0 =>
    (Vector.ofFn (fun i => if (nativeAlphabet L k).label i = 0 then [true] else []),
      (nativeAlphabet L k).size * (2 * ((k + 1) * L) + H + 1))
  | i + 1 => routeBatch L H i blank read a R id (routeDP L H blank read a i)

/-- Exact register-level equality, including leading zero bits. Alongside
it we retain the complete address+data effort and simultaneous bit lengths. -/
theorem routeDP_spec {R k p : ℕ} (L H : ℕ) (pos : 0 < H) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (a : Fin R → Sites p → List Bool)
    (ha : ∀ j x, (a j x).length ≤ H) (t : ℕ) (ix : t ≤ L) :
    let y := routeDP L H blank read a t
    let b := bitDP (nativeAlphabet L k) H (digitList p) R a (scalarShift blank read site) t
    y.1 = b.1 ∧
      (∀ s : Fin (nativeAlphabet L k).size, y.1[s].length ≤ H) ∧
        y.2 ≤
          (nativeAlphabet L k).size * (2 * ((k + 1) * L) + H + 1) +
            t * (R * ((nativeAlphabet L k).size * cellRouteFee L k p H)) :=
  by
  induction t with
  | zero =>
    refine ⟨rfl, ?_, by simp [routeDP]⟩
    intro s; by_cases e : (nativeAlphabet L k).label s = 0
    · simpa [routeDP, e] using (show 1 ≤ H by omega)
    · simp [routeDP, e]
  | succ t ih =>
    obtain ⟨same, width, cost⟩ := ih (by omega)
    have rr := routeBatch_spec L H t (by omega) blank read a ha R id _ _ same width
    refine ⟨rr.1, rr.2.1, ?_⟩
    change (routeBatch L H t blank read a R id _).2 ≤ _
    rw [Nat.succ_mul t, ← Nat.add_assoc]
    exact rr.2.2.trans (Nat.add_le_add_right cost _)

end C200.Coding.InnerBits
