/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Scan.Geometry

/-!
# Boundary in scan
-/

@[expose] public section

noncomputable section
open C185Square Finset
namespace C185Scan

/-- A genuine square boundary/periodic gap count. The O(N) term covers
partially filled strips and the ends of antidiagonals, not fictitious starts. -/
theorem bad_real_bound (N m L : ℕ) (H : L ≤ m) (hm : m ≤ N + 1) :
    ((bad N m L H).card : ℝ) ≤ ((N+1 : ℕ) : ℝ)^2 * (L : ℝ) / ((m : ℝ)+1)
      + 2 * ((m : ℝ)+1) * ((N+1 : ℕ) : ℝ) := by
  let A : ℝ := ((N+1 : ℕ) : ℝ)
  let q : ℝ := (m : ℝ)+1
  let k : ℝ := (strips N m : ℝ)
  let b : ℝ := ((bad N m L H).card : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : b + k*(A-m)*(q-L) = (A-L)^2 := by
    have hh := bad_add_good N m L H
    rw [good_card] at hh
    have g := congrArg (fun n : ℕ => (n : ℝ)) hh
    simpa [b,k,A,q,starts,Nat.cast_sub hm,Nat.cast_sub (H.trans hm),
      Nat.cast_sub (H.trans (Nat.le_succ _)),mul_assoc] using g
  have hkl : 0 ≤ k := by dsimp [k]; positivity
  have hAL : 0 ≤ A - L := sub_nonneg.mpr (by dsimp [A]; exact_mod_cast H.trans hm)
  have hAA : 0 ≤ A := by dsimp [A]; positivity
  have hm' : (m : ℝ) ≤ A := by dsimp [A]; exact_mod_cast hm
  have hqA : k*q ≤ A := by
    have kn := Nat.div_mul_le_self (N+1) (m+1)
    dsimp [k,q,A,strips]
    exact_mod_cast kn
  have hRem : A-k*q < q := by
    have kn := Nat.mod_lt (N+1) (Nat.succ_pos m)
    have eq := Nat.div_add_mod (N+1) (m+1)
    have h : k*q+(((N+1)%(m+1) : ℕ) : ℝ)=A := by
      simpa [k,q,A,strips,mul_comm] using congrArg (fun n : ℕ => (n : ℝ)) eq
    have hh : (((N+1)%(m+1) : ℕ) : ℝ) < q := by dsimp [q]; exact_mod_cast kn
    linarith
  have hkm : k ≤ A/q := (le_div_iff₀ hq).mpr hqA
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have b' : b ≤ A^2 - k*(A-m)*(q-L) := by
    have hh := pow_le_pow_left₀ hAL (show A-L ≤ A by linarith) 2
    linarith
  calc
    b ≤ A^2-k*(A-m)*(q-L) := b'
    _ = A*(A-k*q) + (k*q)*m + k*(A-m)*L := by ring
    _ ≤ A*q + A*m + (A/q)*A*L := by
      have e₁ := mul_le_mul_of_nonneg_left hRem.le hAA
      have e₂ := mul_le_mul_of_nonneg_right hqA (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      have e₃ : k*(A-m) ≤ (A/q)*A := mul_le_mul hkm (by linarith [Nat.cast_nonneg (α:=ℝ) m])
        (sub_nonneg.mpr hm') (div_nonneg hAA hq.le)
      have e₄ := mul_le_mul_of_nonneg_right e₃ hL
      linarith
    _ ≤ A^2 * L / q + 2*q*A := by
      have hmq : (m : ℝ) ≤ q := by dsimp [q]; linarith
      have hmA := mul_le_mul_of_nonneg_left hmq hAA
      rw [show A/q*A*L=A^2*L/q by ring]
      linarith

end C185Scan
