/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerCarry

/-! # Exact dyadic DP, inner fiber, physical carry and rival computation -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k R : ℕ} {X : Type*} [Fintype X]

/-- Radix index into the actual integer convolution output, not an unknown
conditional distribution or a per-state oracle. -/
def nativeNumerators (a : Fin R → X → ℕ) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) : Bundle L k → ℕ :=
  let tab := (countedDP (nativeAlphabet L k) R a (scalarShift blank read e) L).1
  fun v => tab[(nativeAlphabet L k).index v]

/-- One integer dyadic denominator for the entire raw exact block. -/
def commonDen (L : ℕ) (p : Fin R → ℕ) : ℕ :=
  2 ^ (L * ∑ j, p j)

/-- The array counted by the native operation meter represents exactly the
finite rational joint law and has precisely one common denominator in mass. -/
theorem nativeNumerators_spec (a : Fin R → X → ℕ) (p : Fin R → ℕ)
    (norm : ∀ j, ∑ x, a j x = 2 ^ (p j)) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) :
    let n := nativeNumerators (L := L) a e blank read
    let q := fun j x => (a j x : ℚ) / 2 ^ (p j)
    (∀ v, (n v : ℚ) / (commonDen L p) = finiteReport R k L q e blank read v) ∧
      (∑ v, n v) = commonDen L p :=
  by
  intro n q
  have den : 0 < (commonDen L p : ℚ) := by simp [commonDen]
  have each (v : Bundle L k) :
    (n v : ℚ) / (commonDen L p) = finiteReport R k L q e blank read v :=
    by
    apply (div_eq_iff (ne_of_gt den)).mpr
    simpa only [n, nativeNumerators, q, commonDen, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm] using (native_measured a p norm e blank read v).1
  refine ⟨each, ?_⟩
  have qp (j : Fin R) (x : X) : 0 ≤ q j x := by dsimp [q]; positivity
  have qn (j : Fin R) : (∑ x, q j x) = 1 := by
    dsimp [q]
    rw [← sum_div, ← Nat.cast_sum, norm]; push_cast; field_simp
  have mass := finite_report_norm R k L q qp qn e blank read
  simp_rw [← each] at mass
  rw [← sum_div, div_eq_iff (ne_of_gt den), one_mul, ← Nat.cast_sum] at mass
  exact_mod_cast mass

/-- All retained-cell queries, every rival numerator, and the least accepted
symbol on every observed block coincide with the proof's original inner code,
for the exact physical carry set and same native dyadic DP. -/
theorem native_inner_exact (a : Fin R → X → ℕ) (p : Fin R → ℕ)
    (norm : ∀ j, ∑ x, a j x = 2 ^ (p j)) (e : X → ℤ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (cap J : ℕ) (g₁ g₂ : G L) :
    let n := nativeNumerators (L := L) a e blank read
    let Q := finiteReport R k L (fun j x => (a j x : ℚ) / 2 ^ (p j)) e blank read
    let A := fun s => topList cap (fun z => Q (packReports s z))
    let H := vectorWindow k J g₁ g₂
    let run := carryList k J g₁ g₂
    let keep := boolKeep n cap
    (∀ s z, keep s z = true ↔ z ∈ A s) ∧
      (∀ t,
          (rivalNumerator n keep run t : ℚ) / commonDen L p = rivalTable Q A H t ∧
            rivalNumerator n keep run t ≤ commonDen L p) ∧
        (∀ {m} (c : Fin m → G L) v, hardScan c keep run v = hardIndex c A H v) :=
  by
  intro n Q A H run keep
  obtain ⟨eq, mass⟩ := nativeNumerators_spec (L := L) a p norm e blank read
  have pos : 0 < commonDen L p := by unfold commonDen; positivity
  have ok (s : Side L k) (z : G L) : keep s z = true ↔ z ∈ A s := by
    dsimp only [keep, A, Q, n]; rw [boolKeep_spec _ _ pos]; simp_rw [eq]
  have rwH : run.toFinset = H := (carryList_spec ..).1
  refine ⟨ok, fun t => ⟨?_, rivalNumerator_le _ _ mass _ _ _⟩, ?_⟩
  · have h := rivalNumerator_exact n (commonDen L p) A keep ok run t
    simp_rw [show ∀ v, (n v : ℚ) / commonDen L p = Q v from eq] at h
    rwa [rwH] at h
  · intro m c v; rw [← rwH]; exact hardScan_exact _ _ _ ok _ _

end C200.Coding.InnerScan
