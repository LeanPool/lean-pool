/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200InnerRival

/-! # Finite enumeration of the exact physical carry window -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L k : ℕ}

/-- All signed carry coefficients from -J through +J, generated without a search oracle. -/
def offsets (J : ℕ) : List ℤ :=
  (List.range (2 * J + 1)).map fun (i : ℕ) => (i : ℤ) - (J : ℤ)

/-- The signed enumeration neither omits nor adds a legal coefficient. -/
theorem offsets_spec (J : ℕ) (z : ℤ) : z ∈ offsets J ↔ -(J : ℤ) ≤ z ∧ z ≤ J :=
  by
  simp only [offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨lo, hi⟩; exact ⟨(z + J).toNat, by omega, by omega⟩

/-- Tries both signed coefficients of the scalar carry on this cut. -/
def scalarAllowed (J : ℕ) (g₁ g₂ x : G L) : Bool :=
  (offsets J).any fun a =>
    (offsets J).any fun b => decide ((a : G L) * g₁ + (b : G L) * g₂ = x)

/-- Exact agreement with the manuscript's two-boundary-weight scalar image. -/
theorem scalarAllowed_spec (J : ℕ) (g₁ g₂ x : G L) :
    scalarAllowed J g₁ g₂ x = true ↔ x ∈ window J g₁ g₂ :=
  by
  simp only [scalarAllowed, List.any_eq_true, offsets_spec, decide_eq_true_eq, window,
    mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, eq⟩; exact ⟨⟨a, b⟩, ⟨ha, hb⟩, eq⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, eq⟩; exact ⟨a, ha, b, hb, eq⟩

/-- Enumerates each possible native state by a mixed-radix index and keeps
only vectors whose every scalar coordinate is an allowed physical carry. -/
def carryList (k J : ℕ) (g₁ g₂ : G L) : List (Bundle L k) :=
  ((List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label).filter fun h =>
    (List.finRange (k + 1)).all fun i => scalarAllowed J g₁ g₂ (h i)

/-- The list represents the exact physical vector carry set, and its length
cannot exceed the already polynomial full table size when k is fixed. -/
theorem carryList_spec (J : ℕ) (g₁ g₂ : G L) :
    (carryList k J g₁ g₂).toFinset = vectorWindow k J g₁ g₂ ∧
      (carryList k J g₁ g₂).length ≤ (nativeAlphabet L k).size :=
  by
  constructor
  · ext v
    have inc : v ∈ (List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label :=
      List.mem_map.mpr ⟨(nativeAlphabet L k).index v, by simp, (nativeAlphabet L k).inverse v⟩
    simp [carryList, inc, scalarAllowed_spec, vectorWindow, Fintype.mem_piFinset]
  · simpa only [carryList, List.length_map, List.length_finRange] using
      (List.length_filter_le (p := fun h : Bundle L k =>
        (List.finRange (k + 1)).all fun i => scalarAllowed J g₁ g₂ (h i)) (l :=
        (List.finRange (nativeAlphabet L k).size).map (nativeAlphabet L k).label))

/-- For all rival displacements combined, cached table queries grow at most
as N times the cube of N^(k+1), with no dependence on an oracle for carries. -/
theorem carry_query_bound (J : ℕ) (g₁ g₂ : G L) (keep : Side L k → G L → Bool) :
    (∑ t : G L, ∑ v : Bundle L k, (one keep (pairs (carryList k J g₁ g₂)) v t).2) ≤
      (2 ^ L) * ((nativeAlphabet L k).size) ^ 3 :=
  by
  rw [all_rival_queries]
  have h := (carryList_spec (k := k) J g₁ g₂).2
  change _ ≤ (2 ^ L) * ((2 ^ L) ^ (k + 1)) ^ 3
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = _ := by change (2 ^ L) * ((2 ^ L) ^ (k + 1)) * ((2 ^ L) ^ (k + 1)) ^ 2 = _; ring

end C200.Coding.InnerScan
