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

public import LeanPool.BinaryThreeWeight.Cubic64
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The fourteen directions with correlation 32 have only two
nonprincipal character values. Their difference multiplicities
can therefore be read off by character inversion. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
open Finset Bias
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Additive homomorphisms to the two-element group. -/
abbrev Dual (G : Type) [AddCommGroup G] := G →+ ZMod 2
open scoped Classical in
/-- The character sum of `f` at the binary functional `l`. -/
def ft (f : G → ℤ) (l : Dual G) := ∑ x, f x * bitSign (l x)
open scoped Classical in
/-- The directions in which the autocorrelation equals 32. -/
noncomputable def dirs (f : G → ℤ) := univ.filter (fun u => ac f u = 32)
open scoped Classical in
/-- The indicator of autocorrelation 32 at `v`. -/
noncomputable def mark (f : G → ℤ) (v : G) : ℤ := if ac f v = 32 then 1 else 0

open scoped Classical in
theorem orth (l : Dual G) : ∑ x, bitSign (l x) =
    if l = 0 then (Fintype.card G : ℤ) else 0 := by
  have e : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h,fun h => h ▸ fun _ => rfl⟩
  have a := orthogonal l
  simpa only [e,sign,bitSign] using a

open scoped Classical in
theorem sq_ft (f : G → ℤ) (l : Dual G) : ft f l ^ 2 = ft (ac f) l := by
  let g := fun x => f x * bitSign (l x)
  have e (x y : G) : diff g x y = diff f x y * bitSign (l x) := by
    simp only [diff,g,map_add,show ∀ a b, bitSign (a+b) = bitSign a * bitSign b from sign_add]
    rcases (by decide : ∀ b, bitSign b = 1 ∨ bitSign b = -1) (l y) with h|h <;> rw [h] <;> ring
  change (∑ x, g x) ^ 2 = _
  rw [← ac_sum]
  simp only [ft,ac,e,sum_mul]

variable {f : G → ℤ} (h : SmallCubic f)
include h

theorem base : ac f 0 = 64 := by
  have one (x : G) : diff f 0 x = 1 := by
    rcases h.pm x with z|z <;> simp [diff,z]
  norm_num [ac,one,h.size]

open scoped Classical in
theorem profile_eq (u : G) :
    ac f u = 16 + (if u = 0 then 48 else 0) + 16 * mark f u := by
  by_cases e : u = 0
  · simp [e,h.base,mark]
  rcases h.profile e with a|a <;> simp [e,a,mark]

open scoped Classical in
theorem volume : ∑ x, mark f x = 14 := by
  simp [mark,sum_boole,h.count_high]

open scoped Classical in
theorem spectrum_relation {l : Dual G} (ne : l ≠ 0) :
    ft f l ^ 2 = 48 + 16 * ft (mark f) l := by
  rw [sq_ft,ft,ft]
  simp_rw [h.profile_eq]
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,
    ite_true,map_zero,show bitSign 0 = 1 by rfl,mul_one,mul_assoc,← mul_sum,orth,ne,ite_false]
  ring

open scoped Classical in
theorem direction_values {l : Dual G} (ne : l ≠ 0) :
    (ft f l = 4 ∨ ft f l = -4 ∨ ft f l = 12 ∨ ft f l = -12) ∧
    (ft (mark f) l = -2 ∨ ft (mark f) l = 6) := by
  have eq := h.spectrum_relation ne
  have e : ft (mark f) l = ∑ x ∈ dirs f, bitSign (l x) := by
    simp only [ft,dirs,mark,ite_mul,one_mul,zero_mul,sum_filter]
  have pm (x : G) : bitSign (l x) = 1 - 2 * (if l x = 0 then 0 else 1) := by
    simp only [bitSign]
    split <;> decide
  let n := ((dirs f).filter fun x => l x ≠ 0).card
  have v : ft (mark f) l = 14 - 2*(n : ℤ) := by
    rw [e]
    simp_rw [pm]
    rw [sum_sub_distrib,sum_const,← mul_sum,nsmul_eq_mul,mul_one]
    rw [show (dirs f).card = 14 from h.count_high]
    have t (x : G) : (if l x = 0 then (0:ℤ) else 1) = if l x ≠ 0 then 1 else 0 := by
      split <;> simp [*]
    simp_rw [t]
    rw [sum_boole]
    rfl
  have t : -16 ≤ ft f l ∧ ft f l ≤ 16 := by
    have le : ft (mark f) l ≤ 14 := by omega
    constructor
    · by_contra! k
      nlinarith [show ft f l ≤ -17 by omega]
    · by_contra! k
      nlinarith [show 17 ≤ ft f l by omega]
  have small : ∀ i : Fin 33, ((i.val:ℤ)-16)^2 % 32 = 16 →
      i.val = 4 ∨ i.val = 12 ∨ i.val = 20 ∨ i.val = 28 := by decide
  let i : Fin 33 := ⟨(ft f l + 16).toNat,by omega⟩
  have li : (i.val:ℤ) = ft f l + 16 := by dsimp [i]; omega
  have w := small i (by rw [li,add_sub_cancel_right,eq]; omega)
  have cases : ft f l = 4 ∨ ft f l = -4 ∨ ft f l = 12 ∨ ft f l = -12 := by omega
  refine ⟨cases,?_⟩
  rcases cases with z|z|z|z <;> rw [z] at eq <;> norm_num at eq <;> omega

end LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic
