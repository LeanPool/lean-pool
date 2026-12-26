/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.AdjoinOnes
import all LeanPool.BinaryThreeWeight.AdjoinOnes
import Mathlib.Data.Fintype.Pi

/-! Removing or adjoining the all-one word preserves the entire dimension
spectrum, shifted by one, for a complementary divisible weight interval. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.AdjoinOnes
open Finset Submodule

variable {n d q : ℕ}

/-- Every nonzero weight is divisible by q and lies between d and n minus d. -/
def Interval (d q : ℕ) (C : Code n) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ wt x ∧ wt x + d ≤ n ∧ q ∣ wt x

/-- The code contains the all-one word and each nonzero weight is at least d and divisible by q. -/
def Complementary (d q : ℕ) (D : Code n) : Prop :=
  (1 : Word n) ∈ D ∧ ∀ x ∈ D, x ≠ 0 → d ≤ wt x ∧ q ∣ wt x

/-- The subspace spanned by the all-one word. -/
private abbrev line (n : ℕ) := span (ZMod 2) ({1} : Set (Word n))

open scoped Classical in
private theorem dim (hn : 0 < n) (C : Code n) (h : (1 : Word n) ∉ C) :
    Module.finrank (ZMod 2) ↥(C ⊔ line n) = Module.finrank (ZMod 2) C + 1 := by
  have nz : (1 : Word n) ≠ 0 := by
    intro e
    exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun e ⟨0, hn⟩)
  have dis : Disjoint C (line n) := disjoint_span_singleton_of_notMem h
  have t := C.finrank_sup_add_finrank_inf_eq (line n)
  rw [dis.eq_bot, finrank_bot, add_zero] at t
  simpa [line, finrank_span_singleton nz] using t

open scoped Classical in
/-- Adjoin the all-one word to obtain a complementary code of dimension one higher. -/
theorem extend (hn : 0 < n) (hd : 0 < d) (le : d ≤ n) (div : q ∣ n)
    (C : Code n) (h : Interval d q C) :
    ∃ D : Code n, Complementary d q D ∧
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C + 1 := by
  have outside : (1 : Word n) ∉ C := by
    intro one
    have nz : (1 : Word n) ≠ 0 := by
      intro e
      exact one_ne_zero (show (1 : ZMod 2) = 0 from congrFun e ⟨0, hn⟩)
    have hi := (h _ one nz).2.1
    simp [wt, hammingNorm] at hi
    omega
  refine ⟨C ⊔ line n, ⟨?_, ?_⟩, dim hn C outside⟩
  · exact (show line n ≤ C ⊔ line n from le_sup_right) (subset_span (Set.mem_singleton _))
  rintro _ hx ne
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp only [zero_smul, add_zero] at ne ⊢
    exact ⟨(h _ hy ne).1, (h _ hy ne).2.2⟩
  rw [one_smul]
  by_cases z : y = 0
  · simpa [z, wt, hammingNorm] using And.intro le div
  obtain ⟨_, hi, dv⟩ := h y hy z
  have t := complement y
  refine ⟨by omega, ?_⟩
  rw [← t] at div
  exact (Nat.dvd_add_iff_right dv).mpr div

open scoped Classical in
/-- Use the kernel of the first coordinate to remove one dimension without shortening the code. -/
theorem remove (hn : 0 < n) (D : Code n) (h : Complementary d q D) :
    ∃ C : Code n, Interval d q C ∧
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C + 1 := by
  obtain ⟨one, hw⟩ := h
  let l : Word n →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨0, hn⟩
  have l1 : l 1 = 1 := rfl
  let C := D ⊓ LinearMap.ker l
  have outside : (1 : Word n) ∉ C := fun t => one_ne_zero (l1.symm.trans t.2)
  have cancel (x : Word n) : x + 1 + 1 = x := by
    rw [add_assoc, show (1 : Word n) + 1 = 0 from funext fun _ =>
      (by decide : (1 : ZMod 2) + 1 = 0), add_zero]
  have e : C ⊔ line n = D := by
    apply le_antisymm
    · exact sup_le inf_le_left (span_le.mpr (Set.singleton_subset_iff.mpr one))
    intro x hx
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (l x) with t | t
    · exact (show C ≤ C ⊔ line n from le_sup_left) (show x ∈ C from ⟨hx, t⟩)
    have y : x + 1 ∈ C := by
      refine ⟨D.add_mem hx one, LinearMap.mem_ker.mpr ?_⟩
      rw [map_add, t, l1]
      decide
    exact Submodule.mem_sup.mpr ⟨_, y, 1, subset_span (Set.mem_singleton _), cancel x⟩
  have r := dim hn C outside
  rw [e] at r
  refine ⟨C, ?_, r⟩
  intro x hx nz
  have nz' : x + 1 ≠ 0 := by
    intro t
    have k := cancel x
    rw [t, zero_add] at k
    exact outside (k.symm ▸ hx)
  obtain ⟨lo, dv⟩ := hw _ hx.1 nz
  have hi := (hw _ (D.add_mem hx.1 one) nz').1
  have := complement x
  exact ⟨lo, by omega, dv⟩

open scoped Classical in
/-- Relate existence at dimension k to existence at dimension k plus one. -/
theorem dimension_iff (hn : 0 < n) (hd : 0 < d) (le : d ≤ n) (div : q ∣ n) (k : ℕ) :
    (∃ C : Code n, Interval d q C ∧ Module.finrank (ZMod 2) C = k) ↔
    (∃ D : Code n, Complementary d q D ∧ Module.finrank (ZMod 2) D = k + 1) := by
  constructor
  · rintro ⟨C, h, rfl⟩
    exact extend hn hd le div C h
  rintro ⟨D, h, t⟩
  obtain ⟨C, s, r⟩ := remove hn D h
  exact ⟨C, s, by omega⟩

open scoped Classical in
/-- Transfer a given maximum dimension for the weight interval to the complementary family. -/
theorem maximum_transfer (hn : 0 < n) (hd : 0 < d) (le : d ≤ n) (div : q ∣ n)
    (m : ℕ) (h : IsGreatest {k : ℕ | ∃ C : Code n, Interval d q C ∧
      Module.finrank (ZMod 2) C = k} m) :
    IsGreatest {k : ℕ | ∃ D : Code n, Complementary d q D ∧
      Module.finrank (ZMod 2) D = k} (m + 1) := by
  refine ⟨(dimension_iff hn hd le div m).mp h.1, ?_⟩
  rintro _ ⟨D, w, rfl⟩
  obtain ⟨C, s, r⟩ := remove hn D w
  rw [r]
  exact Nat.add_le_add_right (h.2 ⟨C, s, rfl⟩) 1

end LeanPool.BinaryThreeWeight.AdjoinOnes
