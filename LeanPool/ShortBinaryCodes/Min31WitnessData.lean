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

public import LeanPool.ShortBinaryCodes.Min31Witness

/-! Explicit six-row inputs and kernel checks. The two halves of a
coefficient label select the five x rows and five x^e rows. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min31.Witness
open Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable)
open Odd32.Tables (in_table five)
noncomputable section

/-- Packed table of all sums of the first five generator rows. -/
private def L : ℕ :=
  (((0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff00 <<< 768) +
    (0x69699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff0000 <<< 512)) +
    ((0x69966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00 <<< 256) +
    0x969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000))

open scoped Classical in
/-- Packed table of all sums of the last five rows in the unshifted parent. -/
def Q (e : Bool) : ℕ := if e then
    (((0xf330a96a9f5c605cb8de84e2d4b24dd4563f30a63a53f9901dd11d2e71bdd418 <<< 768) +
      (0x06f9caca6a9503fc4d17e742217b2e74a3f65306cf9a9a30e8187e8e8474b7b8 <<< 512)) +
      ((0x77441ed21b28d7e43caa335a50c6fa6cd24b871ebe274e2899a5aa96f5c963a0 <<< 256) +
      0x828d7d72eee1b444c96350faa50f99cc2782e4be4bee2d886c6cc93600000000))
  else
    (((0x3f6503a6c3a555cc12e22edeee2278b48d28eb4e71e8bd24a0afc6365c6f905c <<< 768) +
      (0xa9fc309a553c66f0847b1de278bb4b881bb1d872e7718e183636f50acaf6a360 <<< 512)) +
      ((0xf593a0c60953f6acd8148dbe24d4dbd447de482ebb1e1e446a5965569699333c <<< 256) +
      0x630a93fa9fcac5904e8dbe82b24de8e8d1477b122d872d78fcc0566a00000000))

open scoped Classical in
/-- Packed table of the first five witness rows and all their binary sums. -/
def A (e : Bool) : ℕ := if e then
    (((0x00553c96e742b2e8c355335a2442bd242211b478c5063a06e111bbb4060635ca <<< 768) +
      (0xa063360a4774b874636339c68474b7b88227bee46530309a4127b128a6303f56 <<< 512)) +
      ((0xa66503c041728dbe65650c0c8272827284218b2e63360550472184e2a0360a9c <<< 256) +
      0x0653095ce1448722c5530690224488ee241781b2c3000fcce7178e7e00000000))
  else
    (((0x2d872d78c560c56044772d1eac90c506e144441e09a3ac0688b444786053ac60 <<< 768) +
      (0x699669968171818e006669f0e88181e8a55500f04db2e8e8cca500962442e88e <<< 512)) +
      ((0x09c5c5f6e1222dee6035c59088d22d88c506ac902de14488acf6acf6441144ee <<< 256) +
      0x4dd48118a53369002424817eccc369668117e87e69f00066e8e7e81800000000))

open scoped Classical in
/-- Coset representative completing the six-dimensional example. -/
def u (e : Bool) : ℕ := if e then
    0x7edbd48e
  else
    0x77dd7722

open scoped Classical in
/-- The first coefficient mask is used on the second coset.
The other five are selected by bits zero through four of the table index. -/
def coefficient (e : Bool) (s : Slot) : ℕ :=
  if e then
    (if s.1 then 682 else 0) ^^^ five s.2 564 317 380 388 892
  else
    (if s.1 then 69 else 0) ^^^ five s.2 410 985 261 79 841

open scoped Classical in
private theorem L_mem (e : Bool) (i : Fin 32) :
    digits (load L i) ∈ Mark32.base e := by
  have gen : ∀ j : Fin 32, load L j = five j
      (load L 1) (load L 2) (load L 4) (load L 8) (load L 16) := by
    decide +kernel
  apply in_table gen
  · cases e <;> exact Submodule.subset_span ⟨0,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨1,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨2,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨3,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨4,funext (by decide +kernel)⟩

open scoped Classical in
private theorem Q_mem (e : Bool) (i : Fin 32) :
    digits (load (Q e) i) ∈ Mark32.base e := by
  have gen : ∀ j : Fin 32, load (Q e) j = five j
      (load (Q e) 1) (load (Q e) 2) (load (Q e) 4) (load (Q e) 8) (load (Q e) 16) := by
    cases e <;> decide +kernel
  apply in_table gen
  · cases e <;> exact Submodule.subset_span ⟨5,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨6,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨7,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨8,funext (by decide +kernel)⟩
  · cases e <;> exact Submodule.subset_span ⟨9,funext (by decide +kernel)⟩

open scoped Classical in
private theorem word_mem (e : Bool) (a : Slot) :
    digits (mask (A e) (u e) a) ∈ Mark32.base e := by
  have line : ∀ s : Slot, mask (A e) (u e) s =
      load L (idx (coefficient e s)) ^^^ load (Q e) (idx (coefficient e s >>> 5)) := by
    cases e <;> decide +kernel
  rw [line, xor_add]
  exact (Mark32.base e).add_mem (L_mem e _) (Q_mem e _)

theorem checked (e : Bool) : Checks (Mark32.base e) (A e) (u e) where
  add := by cases e <;> decide +kernel
  inside := word_mem e
  zero := by cases e <;> decide +kernel
  hyper := by cases e <;> decide +kernel
  twelve := by cases e <;> decide +kernel
  sixteen := by cases e <;> decide +kernel
  twenty := by cases e <;> decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Min31.Witness
