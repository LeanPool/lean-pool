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

public import LeanPool.ShortBinaryCodes.Hit32Defs
public import LeanPool.ShortBinaryCodes.Odd32Test
public import LeanPool.ShortBinaryCodes.Four32

/-! Exact product parameterization of every word of a shifted complement. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hit32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Odd32 (I idx load digits xor_add join addTable digits_add pop pop_eq)
open Sharp32.Orbit32

/-- The packed binary word obtained by adding entries of the two tables. -/
def bits (l q : ℕ) (a b : I) : ℕ := load l a ^^^ load q b

/-- Index of a pair of table entries in a 1024-bit mask. -/
def cell (a b : I) : ℕ := 32 * a.val + b.val

open scoped Classical in
/-- The pair of table indices corresponding to a single generator. -/
def block (i : Fin 10) : I × I :=
  if i.val < 5 then (idx (1 <<< i.val),0) else (0,idx (1 <<< (i.val - 5)))

/-- Each generating row agrees coordinatewise with its entry in the two-table encoding. -/
abbrev rowsMatch (r : Rows) (u : Point) (l q : ℕ) :=
  ∀ (i : Fin 10) (j : I), row r u i j = digits (bits l q (block i).1 (block i).2) j

open scoped Classical in
theorem span_words {r : Rows} {u : Point} {l q : ℕ}
    (hl : addTable l) (hq : addTable q)
    (h0 : load l 0 = 0 ∧ load q 0 = 0) (h : rowsMatch r u l q)
    (el : ∀ i : I, digits (load l i) ∈ shifted r u)
    (eq : ∀ i : I, digits (load q i) ∈ shifted r u) (x : W) :
    x ∈ shifted r u ↔ ∃ a b : I, x = digits (bits l q a b) := by
  constructor
  · intro hx
    have zero : ∃ a b : I, (0 : W) = digits (bits l q a b) := by
      refine ⟨0,0,?_⟩
      rw [bits,h0.1,h0.2]
      exact funext (by decide +kernel)
    change x ∈ Submodule.span (ZMod 2) (Set.range (row r u)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨_,_,funext (h i)⟩
    | zero => exact zero
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      refine ⟨join a c,join b d,?_⟩
      simp only [bits,xor_add,digits_add hl,digits_add hq]
      ac_rfl
    | smul a x _ hx =>
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
      · rw [zero_smul]; exact zero
      · rw [one_smul]; exact hx
  · rintro ⟨a,b,rfl⟩
    rw [bits,xor_add]
    exact (shifted r u).add_mem (el _) (eq _)

end
end LeanPool.ShortBinaryCodes.General.Hit32
