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

public import LeanPool.ShortBinaryCodes.Sieve32Check5
public import LeanPool.ShortBinaryCodes.Sieve32Weight

/-! Every column of the sieve is the zero set of a word of weight 20. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

namespace E5
open Odd32 (digits load idx pop pop_eq xor_add)
open Odd32.Tables (in_table five)

/-- Packed sums of subsets of the first five generators. -/
private def L : ℕ :=
  (((0x966969963cc3c33c5aa5a55af00f0ff066999966cc3333ccaa5555aa00ffff00 <<< 768) +
    (0x69699696c3c33c3ca5a55a5a0f0ff0f0999966663333cccc5555aaaaffff0000 <<< 512)) +
    ((0x69966996c33cc33ca55aa55a0ff00ff09966996633cc33cc55aa55aaff00ff00 <<< 256) +
    0x969696963c3c3c3c5a5a5a5af0f0f0f066666666ccccccccaaaaaaaa00000000))

open scoped Classical in
private theorem L_mem (i : I) : digits (load L i) ∈ Mark32.base true := by
  apply in_table (by decide +kernel : ∀ j : I, load L j = five j
    (load L 1) (load L 2) (load L 4) (load L 8) (load L 16))
  · exact Submodule.subset_span ⟨0,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨1,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨2,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨3,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨4,funext (by decide +kernel)⟩

/-- Packed sums of subsets of the last five generators. -/
private def Q : ℕ :=
  (((0xf330a96a9f5c605cb8de84e2d4b24dd4563f30a63a53f9901dd11d2e71bdd418 <<< 768) +
    (0x06f9caca6a9503fc4d17e742217b2e74a3f65306cf9a9a30e8187e8e8474b7b8 <<< 512)) +
    ((0x77441ed21b28d7e43caa335a50c6fa6cd24b871ebe274e2899a5aa96f5c963a0 <<< 256) +
    0x828d7d72eee1b444c96350faa50f99cc2782e4be4bee2d886c6cc93600000000))

open scoped Classical in
private theorem Q_mem (i : I) : digits (load Q i) ∈ Mark32.base true := by
  apply in_table (by decide +kernel : ∀ j : I, load Q j = five j
    (load Q 1) (load Q 2) (load Q 4) (load Q 8) (load Q 16))
  · exact Submodule.subset_span ⟨5,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨6,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨7,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨8,funext (by decide +kernel)⟩
  · exact Submodule.subset_span ⟨9,funext (by decide +kernel)⟩

/-- Shift the packed coefficient vector to expose ten coefficient bits for the given lane. -/
private def coef (j : Lane) : ℕ :=
  ((((0x00000000000000000000000000000000000000000000000ffbf8fdff4f9fe2f7 <<< 1792) +
    (0x3dbf63d7f27c1effbaedbb5ebba8e6797e5391e2b81dfb75db76cda362d5753d <<< 1536)) +
    ((0x3b49d0f42cf334cbb24c8f21c7f1ac330bc0f01bf2f6bbeebba2e6b7ed8b36cb <<< 1280) +
    (0xb26c8afeb6aaaa6a92a1a7699a2688a1e829f67c9d27199a6297e5d9665292a4 <<< 1024))) +
    (((0x38fa3d8d2308b22b86e1384a1083e057f9fa7e1f37b9e1759d5745d073dcd6e5 <<< 768) +
    (0xb66c9b16b9a267d9965d906358c5d5745bd6c5996456d5753d4d529444ed394b <<< 512)) +
    ((0x529495234751242d07419053f8fa3dcf23c4f0370d133cce324c52ecb82a8a82 <<< 256) +
    0x9ca62749323085210831f07a1e0701ac651785b1545311c440e8360cc320a827)))
    >>> (j.val * 10)

/-- Reconstruct the word in a lane by adding its two selected row sums. -/
private def word (j : Lane) := load L (idx (coef j)) ^^^ load Q (idx (coef j >>> 5))

open scoped Classical in
private theorem columns : ∀ i : I, ∀ j : Lane,
    pack (rowAt table i.val) 1 (if (word j).testBit i.val then 0 else 1) j := by
  decide +kernel

open scoped Classical in
theorem table_valid : Accurate (Mark32.base true) table := by
  intro j
  refine ⟨digits (word j),?_,?_,?_⟩
  · rw [word,xor_add]
    exact Submodule.add_mem _ (L_mem _) (Q_mem _)
  · rw [← pop_eq]
    exact (by decide +kernel : ∀ r : Lane, pop (word r) = 20) j
  · intro i
    have z : tally (digits (word j)) i = (if (word j).testBit i.val then 0 else 1) := by
      unfold tally digits
      split_ifs <;> simp_all
    rw [z]
    exact columns i j

end E5

end
end LeanPool.ShortBinaryCodes.General.Sieve32
