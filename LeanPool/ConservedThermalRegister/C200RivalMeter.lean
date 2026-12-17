/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CarryMeter
public import LeanPool.ConservedThermalRegister.C200RankMeter

/-! # Indexed accumulation of all physical rival numerators -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k : ℕ}

/-- The native label map covers every vector with no repetitions; using a finite
radix counter to traverse the joint state is an exact finite sum. -/
theorem sum_native_index {A : Type*} [AddCommMonoid A] (f : Bundle L k → A) :
    (∑ i : Fin (nativeAlphabet L k).size, f ((nativeAlphabet L k).label i)) = ∑ v, f v :=
  by
  let B := nativeAlphabet L k
  have bij : Function.Bijective B.label :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun v => ⟨B.index v, B.inverse v⟩, by simp [B, nativeAlphabet, Bundle, G, ZMod.card]⟩
  exact (Equiv.ofBijective B.label bij).sum_comp f

/-- One displacement's numerator and exact number of bitmap probes during its
radix traversal. The list of differences is computed once outside all rows. -/
def calcRival (n : Bundle L k → ℕ) (keep : Side L k → G L → Bool) (diff : List (Bundle L k))
    (x : G L) : ℕ × ℕ :=
  ∑ i : Fin (nativeAlphabet L k).size,
    let v := (nativeAlphabet L k).label i
    let h := one keep diff v x
    (if h.1 then n v else 0, h.2)

/-- This dense run produces the previously verified numerator, not just
an upper estimate of its risk; exact count does not depend on favorable data. -/
theorem calcRival_spec (n : Bundle L k → ℕ) (keep : Side L k → G L → Bool)
    (hs : List (Bundle L k)) (x : G L) :
    calcRival n keep (pairs hs) x =
      (rivalNumerator n keep hs x, (nativeAlphabet L k).size * hs.length ^ 2) :=
  by
  apply Prod.ext
  · simp only [calcRival, Prod.fst_sum, rivalNumerator]
    exact
      sum_native_index (L := L) (k := k)
        (fun v => if (one keep (pairs hs) v x).1 then n v else 0)
  · simp only [calcRival, Prod.snd_sum, one, (anyScan_spec ..).2, (pairs_spec hs).2]; simp

/-- All scalar rival displacements, materialized once. -/
def runRivals (n : Bundle L k → ℕ) (bits : Vector Bool (nativeAlphabet L k).size)
    (hs : List (Bundle L k)) : Vector ℕ (2 ^ L) × ℕ :=
  let diff := pairs hs
  let q := Vector.ofFn fun i : Fin (2 ^ L) => calcRival n (lookup bits) diff (i.val : G L)
  (q.map Prod.fst, ∑ i : Fin (2 ^ L), q[i].2)

/-- The code-builder's displacement table and a polynomial number of paid
bitmap probes on the exact native carry list. -/
theorem runRivals_spec (n : Bundle L k → ℕ) (bits : Vector Bool (nativeAlphabet L k).size)
    (J : ℕ) (g₁ g₂ : G L) :
    let hs := carryList k J g₁ g₂
    let out := runRivals n bits hs
    (∀ g : G L, out.1[addr g] = rivalNumerator n (lookup bits) hs g) ∧
      out.2 ≤ (2 ^ L) * (nativeAlphabet L k).size ^ 3 :=
  by
  intro hs out
  constructor
  · intro g; simp [out, runRivals, addr, calcRival_spec]
  · suffices h :
      (2 ^ L) * ((nativeAlphabet L k).size * hs.length ^ 2) ≤
        (2 ^ L) * (nativeAlphabet L k).size ^ 3
      by simpa [out, runRivals, calcRival_spec] using h
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (nativeAlphabet L k).size * (nativeAlphabet L k).size ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (carryList_spec (k := k) J g₁ g₂).2 2)
      _ = _ := by ring

end C200.Coding.InnerScan
