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

public import LeanPool.BinaryThreeWeight.Reduction
public import LeanPool.BinaryThreeWeight.Witness

/-! A nontrivial common cycle length in dimension nine would have to be three. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight
open Finset Function

/-- The code admits a coordinate symmetry with all cycles of the same length greater than one. -/
def HasUniformCycles (C : Code) : Prop :=
  ∃ (p : Equiv.Perm Position) (m : ℕ), Preserves C p ∧ 1 < m ∧
    ∀ i, minimalPeriod p i = m

/-- A code with full support, allowed weights and a uniform cycle symmetry. -/
def SymmetricCode (C : Code) : Prop := FullSupport C ∧ AllowedWeights C ∧ HasUniformCycles C

open scoped Classical in
theorem common_period_dvd (p : Equiv.Perm Position) (m : ℕ) (pos : 0 < m)
    (hm : ∀ i, minimalPeriod p i = m) : m ∣ 48 := by
  let rep (i : Position) := ∀ n : ℕ, i ≤ p^[n] i
  let f (i : Position) : ℕ := if rep i then 1 else 0
  have one (i : Position) : ∑ j ∈ range m, f (p^[j] i) = 1 := by
    have r (n : ℕ) : p^[n % m] i = p^[n] i := by
      rw [← hm i]; exact iterate_mod_minimalPeriod_eq
    have back (j : ℕ) (hj : j < m) : p^[m-j] (p^[j] i) = i := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hj.le, ← hm i]
      exact iterate_minimalPeriod
    obtain ⟨k,hk,least⟩ := exists_min_image (range m) (fun j => p^[j] i)
      ⟨0, mem_range.mpr pos⟩
    have best (n : ℕ) : p^[k] i ≤ p^[n] i := by
      rw [← r n]
      exact least _ (mem_range.mpr (Nat.mod_lt n pos))
    have yes : rep (p^[k] i) := by
      intro n
      rw [← iterate_add_apply]
      exact best _
    rw [sum_eq_single_of_mem k hk, show f (p^[k] i) = 1 by simp [f, yes]]
    intro j hj ne
    have l := mem_range.mp hj
    have no : ¬rep (p^[j] i) := by
      intro h
      have low := h (k+(m-j))
      rw [iterate_add_apply, back j l] at low
      have eq := le_antisymm low (best j)
      exact ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        (show j < minimalPeriod p i by rw [hm]; exact l)
        (show k < minimalPeriod p i by rw [hm]; exact mem_range.mp hk)).mp eq)
    simp [f,no]
  have perm (j : ℕ) : ∑ i, f (p^[j] i) = ∑ i, f i := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [iterate_succ_apply]
      rw [Equiv.sum_comp p (fun i => f (p^[j] i)), ih]
  have t := sum_congr (s₁ := (univ : Finset Position)) rfl fun i _ => one i
  rw [sum_comm] at t
  simp [perm] at t
  exact ⟨_, t.symm⟩

open scoped Classical in
theorem three_cycles_of_nine {C : Code} (hw : AllowedWeights C) (h : HasUniformCycles C)
    (dim : Module.finrank (ZMod 2) C = 9) :
    ∃ p : Equiv.Perm Position, Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i) := by
  obtain ⟨p, m, hp, pos, hm⟩ := h
  have dv := common_period_dvd p m (by omega) hm
  have odd : ¬2 ∣ m := by
    rintro ⟨n,hn⟩
    exact even_cycles_excluded C dim hw p hp n (by omega) fun i => (hm i).trans hn
  have b := Nat.le_of_dvd (by decide : 0 < 48) dv
  have test : ∀ m : Fin 49, m.val ∣ 48 → 1 < m.val → ¬2 ∣ m.val → m.val = 3 := by decide
  have e : m = 3 := test ⟨m,by omega⟩ dv pos odd
  subst m
  refine ⟨p, hp, fun i => ?_, fun i h => ?_⟩
  · have he : p^[3] i = i := by rw [← hm i]; exact iterate_minimalPeriod
    exact he
  · have he : minimalPeriod p i = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr h
    rw [hm] at he
    contradiction

open scoped Classical in
theorem symmetric_of_cube {C : Code} (hs : FullSupport C) (hw : AllowedWeights C)
    (p : Equiv.Perm Position) (hp : Preserves C p)
    (cube : ∀ i, p (p (p i)) = i) (free : ∀ i, p i ≠ i) : SymmetricCode C := by
  refine ⟨hs, hw, p, 3, hp, by decide, fun i => ?_⟩
  have t : IsPeriodicPt p 3 i := cube i
  have dv := t.minimalPeriod_dvd
  have ne : minimalPeriod p i ≠ 1 := fun e => free i (minimalPeriod_eq_one_iff_isFixedPt.mp e)
  have b := Nat.le_of_dvd (by decide : 0 < 3) dv
  have test : ∀ m : Fin 4, m.val ∣ 3 → m.val ≠ 1 → m.val = 3 := by decide
  exact test ⟨minimalPeriod p i,Nat.lt_succ_of_le b⟩ dv ne

theorem attained : ∃ C : Code, SymmetricCode C ∧ Module.finrank (ZMod 2) C = 8 := by
  obtain ⟨C, p, h, hs, hw, hp, cube, free⟩ := Example8.example_exists
  exact ⟨C, symmetric_of_cube hs hw p hp cube free, h⟩

end LeanPool.BinaryThreeWeight
