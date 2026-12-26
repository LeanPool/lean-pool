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

public import LeanPool.BinaryThreeWeight.FibreSums
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The three slice centres have zero relative displacement.
The matching pair of mixed characters is then excluded by a 104 coefficient. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

open scoped Classical in
theorem shift_ft {r f : X → Y → ℤ} {a : X} {b : Y}
    (tr : ∀ x y, r (a + x) (b + y) = f x y) {i : X → ℤ} {j : Y → ℤ}
    (ci : Ch i) (cj : Ch j) : coeff r i j = (i a * j b) * coeff f i j := by
  have e : (∑ x, ∑ y, r x y * i x * j y) =
      ∑ x, ∑ y, r (a+x) (b+y) * i (a+x) * j (b+y) := by
    rw [← Equiv.sum_comp (Equiv.addLeft a) (fun x => ∑ y, r x y * i x * j y)]
    exact sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addLeft b)
      (fun y => r (a+x) y * i (a+x) * j y)).symm
  rw [coeff,e]
  simp only [coeff,tr,ci.2,cj.2,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- Each character pair gives a doubled coefficient sum `72 - 32*k` for some `k ≥ 0`. -/
def Valid (f r : X → Y → ℤ) :=
  ∀ i j, Ch i → Ch j → ∃ k : ℤ, 0 ≤ k ∧
    2 * (coeff first i j + coeff f i j + coeff r i j) = 72 - 32*k

open scoped Classical in
theorem aligned (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    {a c : X → ℤ} {b d : Y → ℤ} (ha : NontrivialSign a) (hb : NontrivialSign b)
    (hc : NontrivialSign c) (hd : NontrivialSign d) {r : X → Y → ℤ}
    (v : Valid (mixed a b) r) {z : X} {w : Y}
    (tr : ∀ x y, r (z + x) (w + y) = mixed c d x y)
    {i : X → ℤ} {j : Y → ℤ} (ci : Ch i) (cj : Ch j) : i z * j w = 1 := by
  obtain ⟨k,_,h⟩ := v i j ci cj
  rw [shift_ft tr ci cj] at h
  obtain ⟨r₀,r₁⟩ := residues n m ci cj ha hb
  have r₂ := (residues n m ci cj hc hd).2
  have t : i z * j w = 1 ∨ i z * j w = -1 := by
    rcases ci.1 z with e|e <;> rcases cj.1 w with f|f <;> rw [e,f] <;> decide
  rcases t with e|e
  · exact e
  rw [e] at h
  omega

omit [Fintype X] [Fintype Y] in
theorem one_ch : Ch (fun _ : X => 1) := ⟨fun _ => .inl rfl,fun _ _ => by simp⟩

open scoped Classical in
theorem one_full (n : Fintype.card X = 8) : full (fun _ : X => 1) = -6 := by
  rw [one_ch.full_eq]; norm_num [n]

theorem non_full {a : X → ℤ} (p : NontrivialSign a) : full a = 2 := by
  rw [p.ch.full_eq,p.cancel,sub_zero]

open scoped Classical in
theorem one_half (n : Fintype.card X = 8) {a : X → ℤ} (p : NontrivialSign a) :
    half (fun _ => 1) a = -2 := by
  have t := half_eq one_ch p
  simp only [one_mul,one_full n,non_full p] at t
  omega

open scoped Classical in
theorem own_half (n : Fintype.card X = 8) {a : X → ℤ} (p : NontrivialSign a) :
    half a a = -2 := by
  have e : (fun x => a x * a x) = fun _ => (1:ℤ) := by
    funext x
    rcases p.1 x with t|t <;> simp [t]
  have k := half_eq p.ch p
  rw [e,non_full p,one_full n] at k
  omega

open scoped Classical in
theorem different (n : Fintype.card X = 8) (m : Fintype.card Y = 8)
    {a c : X → ℤ} {b d : Y → ℤ} (ha : NontrivialSign a) (hb : NontrivialSign b)
    (hc : NontrivialSign c) (hd : NontrivialSign d)
    (v : Valid (mixed a b) (mixed c d)) : a ≠ c ∧ b ≠ d := by
  constructor
  · rintro rfl
    obtain ⟨k,hk,e⟩ := v a _ ha.ch (one_ch (X:=Y))
    rw [first_eq,mixed_eq _ _ hb,mixed_eq _ _ hd,non_full ha,one_full m,own_half n ha,
      one_half m hb,one_half m hd] at e
    omega
  rintro rfl
  obtain ⟨k,hk,e⟩ := v _ b (one_ch (X:=X)) hb.ch
  rw [first_eq,mixed_eq _ _ hb,mixed_eq _ _ hb,non_full hb,one_full n,own_half m hb,
    one_half n ha,one_half n hc] at e
  omega

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
