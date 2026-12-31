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

public import LeanPool.ShortBinaryCodes.Min32RankTest

/-! Two families of generator rows with the constant shift built in. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Test

/-- The two full-support representatives, in the order 3, 5. -/
abbrev model (e : Bool) := shifted (Mark32.rows e) highOne

/-- Packed table of sums of the first five generator rows. -/
def L : ℕ :=
  (((0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff00 <<< 768) +
    (0x69699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff0000 <<< 512)) +
    ((0x69966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00 <<< 256) +
    0x969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000))

open scoped Classical in
/-- Packed table for the last five rows with the constant shift included. -/
def Q (e : Bool) : ℕ := if e then
    (((0x0ccf56959f5c605c47217b1dd4b24dd4a9c0cf593a53f990e22ee2d171bdd418 <<< 768) +
      (0xf90635356a9503fcb2e818bd217b2e745c09acf9cf9a9a3017e781718474b7b8 <<< 512)) +
      ((0x88bbe12d1b28d7e4c355cca550c6fa6c2db478e1be274e28665a5569f5c963a0 <<< 256) +
      0x7d72828deee1b444369caf05a50f99ccd87d1b414bee2d88939336c900000000))
  else
    (((0xc09afc59c3a555cced1dd121ee2278b472d714b171e8bd245f5039c95c6f905c <<< 768) +
      (0x5603cf65553c66f07b84e21d78bb4b88e44e278de7718e18c9c90af5caf6a360 <<< 512)) +
      ((0x0a6c5f390953f6ac27eb724124d4dbd4b821b7d1bb1e1e4495a69aa99699333c <<< 256) +
      0x9cf56c059fcac590b172417db24de8e82eb884ed2d872d78033fa99500000000))

/-- Evaluate a coefficient mask in the shifted parent. -/
def word (e : Bool) (k : ℕ) := load L (idx k) ^^^ load (Q e) (idx (k >>> 5))

open scoped Classical in
private theorem bare (e : Bool) (z : ℕ) (i : Fin 10) (clear : highOne i = 0)
    (hv : (Mark32.rows e) i.succ = digits z) : digits z ∈ model e := by
  have h := row_mem (Mark32.rows e) highOne i
  rw [row, clear, zero_smul, add_zero, hv] at h
  exact h

open scoped Classical in
private theorem flip (e : Bool) (z : ℕ)
    (hv : (Mark32.rows e) 6 + ones = digits z) : digits z ∈ model e := by
  have h := row_mem (Mark32.rows e) highOne 5
  rw [row, show highOne 5 = 1 by rfl, one_smul] at h
  rw [← hv]
  exact h

open scoped Classical in
private theorem L_mem (e : Bool) (i : Fin 32) :
    digits (load L i) ∈ model e := by
  have gen : ∀ j : Fin 32, load L j = five j
      (load L 1) (load L 2) (load L 4) (load L 8) (load L 16) := by
    decide +kernel
  apply in_table gen
  · apply bare e _ 0 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 1 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 2 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 3 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 4 rfl
    cases e <;> exact funext (by decide +kernel)

open scoped Classical in
private theorem Q_mem (e : Bool) (i : Fin 32) :
    digits (load (Q e) i) ∈ model e := by
  have gen : ∀ j : Fin 32, load (Q e) j = five j
      (load (Q e) 1) (load (Q e) 2) (load (Q e) 4) (load (Q e) 8) (load (Q e) 16) := by
    cases e <;> decide +kernel
  apply in_table gen
  · apply flip e
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 6 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 7 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 8 rfl
    cases e <;> exact funext (by decide +kernel)
  · apply bare e _ 9 rfl
    cases e <;> exact funext (by decide +kernel)

open scoped Classical in
theorem word_mem (e : Bool) (k : ℕ) : digits (word e k) ∈ model e := by
  rw [word, xor_add]
  exact (model e).add_mem (L_mem e _) (Q_mem e _)

open scoped Classical in
/-- The first five coefficients select a table row. The final two
select cosets of this table. For dimension six the fifth coefficient
is zero and only the first sixteen table rows are used. -/
def code (r s t u v x y : ℕ) (z : Slot) :=
  ((if z.1 then y else 0) ^^^ (if z.2.1 then x else 0)) ^^^ five z.2.2 r s t u v

end Test

end
end LeanPool.ShortBinaryCodes.General.Min32
