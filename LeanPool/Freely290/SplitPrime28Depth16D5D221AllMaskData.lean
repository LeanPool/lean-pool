/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime28Depth16D5D221
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 28 depth 16 d5 d221 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 28 depth 16 d 5 d 221 all mask good. -/
def splitPrime28Depth16D5D221AllMaskGood (z : ℤ) : Bool :=
  splitPrime28Depth16D5D221.intGood z
/-- The packed integer data used for split prime 28 depth 16 d 5 d 221 all mask guard. -/
def splitPrime28Depth16D5D221AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)
/-- The packed integer data used for split prime 28 depth 16 d 5 d 221 all mask doubled. -/
def splitPrime28Depth16D5D221AllMaskDoubled : ℕ :=
  (packedWordAppend 17680
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfadad2b4b86adad6f8acea5edab4a8ea5ad6b0ac6,
              0xa5af2f6b86a5ad6b0ac6a7af2b4f86a5ad6b0acfa5afab4a8ea5ad6b8ae7a5ad,
              0x2f4a8ee7ad6b0ac7a7ad2f6aa6adad6b0ac6adad2f4ea6a5adeb0ac6a5ef2b4a,
              0xa6a5afef0bc6adad2b4a87e5adeb0ac6a5ad2bea8eedaf6b0ac6a5ad2bcea6e5,
              0xaf6b0acea7ad2b4a87a7ad6b0beea5ad2bca86adadef8ecea5adab4e86afad6f,
              0x0ae6a5ad2f4aa6adad6b2ac7a7adab4a86a5ad6b2bcfadafab4a86a5ad6f8ac7,
              0xa5ad2f4a8ea5ad6baac6a7ad2f6b86a5ad6b8bc6a7ad2b4e8ea5ad6b0ecea7af,
              0x2b4aa6e5ad6b0ae7adad2b4a87e7adeb0ec6adad2bea86edad6b0ac6a5ed2f6e,
              0xa7a5ad6b0ac6a5ef2b6a87a5ad6f0bc6adad2bcb86adadef0acea5ed2b4e8eef
            ]
          freelyPackedNat%[
              0xaf6f0ac6a5af2b4fa6a7ad6b2ac6a7ad2b4e86a5,
              0xad6b8bcea5ad2b4a86a5adef8ec7a5ad2b4a86a7ad6baac6a7ad2f4aa6adad6b,
              0x0bc6a7adab4a86a5adeb0bceadaf2f4a86a5af6f0bc7adad2b6a86a5ad6b8ec6,
              0xadad2beb86e5af6b0ec6a5ed2b6e86a5ad6b0aeea7af2bca86a5ad6b0ae7adad,
              0x2bca86a7adeb0ec6a5edab4e86efad6f0ae6a5af2f6fa7a7ad6b2ac7a5afab4b,
              0x86adad6b0bc6adaf2b4a8ea5adef2ac6a5ad2b4a8ee7af6baac6a5ad2b4ba6a5,
              0xad6b0bc6a7ad2b4eaea5adeb0bcea5ad2b4aa6e5adef0ec7a7ad2b4a87a7adeb,
              0x8ec6adad2b4a86adaf6b0ec6a5edab6a87a5af6b0aeea5af2b4a86a5ad6f0bcf,
              0xaded2b4a86a5ad6b8ecea5ed2b4b86e5af6b0ae6a5af2b6f86a7ad6b0ac7a7af
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xabcb86a5ad6b8ac7adadab4e8ea5adeb0ec7a5ad2,
              0xf4aa6e7ad6b0ac6a5ad2f6ba7a5ad6b0ac6a5adab4aaea5adeb0bc6adaf2f4a8,
              0x6e5adef2ac6a5ad2b6a86e7af6b8bc6a5ad2bcb86e5af6b0ecea5ad2b4ea7a5a,
              0xf6b0aeea5ad2bca87a5ad6f0acfa5ad2b4a86afadef8ee6a5ad2b4a86adaf6f0,
              0xae6a5adab6a87a5ad6b2ac7a5afab4b86adad6b8bcfadedab4a8ea5ad6baec6a,
              0x5af2f4a86e5af6b8ac6a7ad2b6b8ea5ad6b0ac6a7adabcaaea5ad6b0ac6adad2,
              0xf4a86e5adeb0ec7afad2b6a86e7ad6b0ac6adad2b6b87a5adeb0ac6a5edab6aa,
              0x7a5af6f0ac6a5af2bca87a5ad6f2acea5ed2bca86afad6f8ac6a5ad2b4f86e7a,
              0xf6b0ac6a5ad2b4ea7a7ad6b0ac6a5ad2bca86adad6b8acfa5adab4e86a5adefa
            ]
          freelyPackedNat%[
              0xee6a5ad2f4aa6a5af6b2ac7a7ad2b6a87a5ad6b0,
              0xbc6adadaf4a86a5ad6b0bceaded2f4a86a5ad6b2ec6afad2b6a86e5af6b8fc6a,
              0x5ad2b6b8ea5ad6b0ecea5adabcaa6e5ad6b0ae6a5ad2bca87a7ad6b0ac7aded2,
              0xbca86afad6f0ae6a5ed2b4f86a7ad6b0ac6a5afab6ba7adad6b0ac6a5af2bcb8,
              0x6adad6b2acea5ed2b4e8ea5ad6faac6a5af2b4aa6e7af6b2ac6a7ad2b4aafa5a,
              0xd6b8bc6a5ad2bcaa6a5adeb0ecea7ad2b4a86a5adef2ee6afad2b4a86a5af6b0,
              0xfc6a5ad2b6a87a5afeb0acea5adaf4a86a5af6f0acea5ed2b6a86a5ad6b2acea,
              0xded2bcb86a5ad6b8ee6a5ed2b4f8ea7ad6b0ae6a5afab4ba6a5ad6b0ac7a5ada,
              0xbce86a5ad6b0ac7adedab4e86a5ad6f0ae6a5af2f4aa6a7ad6b2ac7a5ad2b6ba
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfadad6b0bc6adad2fca8ea5adeb0acea5ed2b4a86,
              0xe5af6f2bc6a5ad2b4a86e7af6b0fc6a5ad2b4a8fa5afeb0acea5ad2bcaa7e5ad,
              0x6f0acea7ad2b4a87a7ad6f2ae6adad2b4a86adad6f0ee6a5edab4a86a5af6b0a,
              0xe6a5afaf4b86adad6b0ac7a5adab4a86a5ad6baaceadef2b4a86a5ad6b8ee6a5,
              0xaf2b4a8ea7ad6b0ac7a7ad2b4baea5ad6b8ac6adadafce8ea5adeb0ec6afed2f,
              0x4aa6e5ad6f0ae6adad2b6a87a7adeb0ac6a5ad2b6b8fadafeb0ac6a5ad2fca87,
              0xe5ad6f0acea5ed2bea86a7ad6f2bc6a5ad2bcb86a7ad6b0ecea5ad2b4e8ea7af,
              0x6b0ae6a5ad2b4aa7adad6b0ac7a7adab4e86adad6baac6adad2b4a86a5ad6f2e,
              0xe7a5ad2b4a86a5af6b2ac7a5ad2f4b86adad6b8bc6adadaf4a8ea5ad6b0eceaf
            ]
          freelyPackedNat%[
              0xef2f4a86e5af6b0fe6a7ad2b6a86a7ad6b0ec6a5,
              0xad2bcb8ee5ad6b0ac6a5adafce87e5ad6b0ac6a7ed2bea86a7ad6f0ae6aded2b,
              0x4b86a7adeb0ac6a5edab4b8eadaf6f0ac6a5af2f4b87adad6b2ac6a5ad2bce86,
              0xadad6babc6a5af2b4e86a5ad6b2ec6a5ad2b4aaea7af6b8ac6a5ad2b4aa7adad,
              0x6b8ac6a7adab4e86a5adeb0ec6afad2f4aa6a5af6f2fe7a7ad2b6a87a5afeb0b,
              0xc6adad2b4b86adaf6b0acea5edaf6a86a5ad6b0acea7ef2bea86a5ad6b0be6a5,
              0xed2b4b86a7ad6b0eeea5adab4b8ee5ad6b0ae6a5adaf4e87a7ad6b0ac7a7adab,
              0xce86adad6b0ac6adef2b4e86a5adeb2ac7a5af2b4aaea5af6b0ac6a5ad2f4b8f,
              0xadad6b0ac6a5ad2bce8ea5ad6b0bc6a5af2b4aa6e5af6b2fc6a7ad2b4a87a7af
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xeb8bc6a5ad2bca87edadeb0ecea5adab4e87a5ad6,
              0xf0ae6a7ad2b4a86a5ad6f2be7a5ed2b4a86a5adeb0aeea5adab4b86adaf6f0ac,
              0x6a5adaf6a86a5ad6b2ac6a7af2bcb86a5ad6b8bc6a5ef2b4e8ea5ad6b0ee7a5a,
              0xf2b4aaee5ad6b8ac7a5ad2f4a8fa5ad6b0ac6afadafcea6a5ad6b0ac6adef2f4,
              0xaa6a5adeb2ac7a5ad2b6a87a5afeb0bc6adad2bcb8fedadeb0acea5ed2bee86e,
              0x5af6f0ac6a5af2bca86a7ad6b2bcea5ad2b4a86a7adeb8aeea5ad2b4a86edad6,
              0xf0ac6a5adab4e87afad6b2ac6a7ad2b4a86adad6b2bc7a5edab4a86a5adeb2ae,
              0x7a5af2f4a86a5af6b8ac7a5ad2f6a8ea5ad6b8ac6afad2fca86a5ad6b0fc6a7e,
              0xf2b4a86a5ad6b0ee7a7ad2b4a86e5ad6b8ac6adad2bca8fe5adeb0ec6a5edafe
            ]
          freelyPackedNat%[
              0xea6e5ad6f0ae6a5ef2b6a87a7ad6b2ac7a5ed2b4,
              0xb86adadef0ac6a5ad2b4b8eedad6f0ac6a5ad2b6e86afad6b2ac6a5af2bcf86a,
              0x5ad6b2bcea5ad2b4e8ea5adeb8ae6a5ad2b4aa6e5ad6b8ac7a7ad2b4a87adad6,
              0xb8ac6afad2f4aa6a5ad6b0fc6a7ed2b4a86a5afeb2be7adad2b4a86a5af6b8bc,
              0x6adad2b6a8ea5ad6b0ecea5ed2fea86e5af6b0ae6a7ef2b6a86a7ad6b0aefa5a,
              0xd2bcb86a5ad6b8ae6a5adab4e8ee7ad6b0ac6a5adaf6ea6afad6b0ac6a5af2b4,
              0xf86a5ad6b2ac7a5efab4a8ea5adef0ac6a5af2f4a8ee5ad6b2ac6a5ad2b6a8ea,
              0xdad6b8bc6a5ad2bcea6a5ad6b0fcea7ad2b4aa6a5afeb0be6a5ad2b4a87e5ade,
              0xb8ec6a5ad2b4a87adadeb0ec6a5ad2f4aa6a5af6f0ae6a7ed2b6a87a5ad6b2be
            ])))
    (packedWordAppend 8840
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfadad2b4b86adad6f8acea5edab4a8ea5ad6b0ac6,
              0xa5af2f6b86a5ad6b0ac6a7af2b4f86a5ad6b0acfa5afab4a8ea5ad6b8ae7a5ad,
              0x2f4a8ee7ad6b0ac7a7ad2f6aa6adad6b0ac6adad2f4ea6a5adeb0ac6a5ef2b4a,
              0xa6a5afef0bc6adad2b4a87e5adeb0ac6a5ad2bea8eedaf6b0ac6a5ad2bcea6e5,
              0xaf6b0acea7ad2b4a87a7ad6b0beea5ad2bca86adadef8ecea5adab4e86afad6f,
              0x0ae6a5ad2f4aa6adad6b2ac7a7adab4a86a5ad6b2bcfadafab4a86a5ad6f8ac7,
              0xa5ad2f4a8ea5ad6baac6a7ad2f6b86a5ad6b8bc6a7ad2b4e8ea5ad6b0ecea7af,
              0x2b4aa6e5ad6b0ae7adad2b4a87e7adeb0ec6adad2bea86edad6b0ac6a5ed2f6e,
              0xa7a5ad6b0ac6a5ef2b6a87a5ad6f0bc6adad2bcb86adadef0acea5ed2b4e8eef
            ]
          freelyPackedNat%[
              0xaf6f0ac6a5af2b4fa6a7ad6b2ac6a7ad2b4e86a5,
              0xad6b8bcea5ad2b4a86a5adef8ec7a5ad2b4a86a7ad6baac6a7ad2f4aa6adad6b,
              0x0bc6a7adab4a86a5adeb0bceadaf2f4a86a5af6f0bc7adad2b6a86a5ad6b8ec6,
              0xadad2beb86e5af6b0ec6a5ed2b6e86a5ad6b0aeea7af2bca86a5ad6b0ae7adad,
              0x2bca86a7adeb0ec6a5edab4e86efad6f0ae6a5af2f6fa7a7ad6b2ac7a5afab4b,
              0x86adad6b0bc6adaf2b4a8ea5adef2ac6a5ad2b4a8ee7af6baac6a5ad2b4ba6a5,
              0xad6b0bc6a7ad2b4eaea5adeb0bcea5ad2b4aa6e5adef0ec7a7ad2b4a87a7adeb,
              0x8ec6adad2b4a86adaf6b0ec6a5edab6a87a5af6b0aeea5af2b4a86a5ad6f0bcf,
              0xaded2b4a86a5ad6b8ecea5ed2b4b86e5af6b0ae6a5af2b6f86a7ad6b0ac7a7af
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xabcb86a5ad6b8ac7adadab4e8ea5adeb0ec7a5ad2,
              0xf4aa6e7ad6b0ac6a5ad2f6ba7a5ad6b0ac6a5adab4aaea5adeb0bc6adaf2f4a8,
              0x6e5adef2ac6a5ad2b6a86e7af6b8bc6a5ad2bcb86e5af6b0ecea5ad2b4ea7a5a,
              0xf6b0aeea5ad2bca87a5ad6f0acfa5ad2b4a86afadef8ee6a5ad2b4a86adaf6f0,
              0xae6a5adab6a87a5ad6b2ac7a5afab4b86adad6b8bcfadedab4a8ea5ad6baec6a,
              0x5af2f4a86e5af6b8ac6a7ad2b6b8ea5ad6b0ac6a7adabcaaea5ad6b0ac6adad2,
              0xf4a86e5adeb0ec7afad2b6a86e7ad6b0ac6adad2b6b87a5adeb0ac6a5edab6aa,
              0x7a5af6f0ac6a5af2bca87a5ad6f2acea5ed2bca86afad6f8ac6a5ad2b4f86e7a,
              0xf6b0ac6a5ad2b4ea7a7ad6b0ac6a5ad2bca86adad6b8acfa5adab4e86a5adefa
            ]
          freelyPackedNat%[
              0xee6a5ad2f4aa6a5af6b2ac7a7ad2b6a87a5ad6b0,
              0xbc6adadaf4a86a5ad6b0bceaded2f4a86a5ad6b2ec6afad2b6a86e5af6b8fc6a,
              0x5ad2b6b8ea5ad6b0ecea5adabcaa6e5ad6b0ae6a5ad2bca87a7ad6b0ac7aded2,
              0xbca86afad6f0ae6a5ed2b4f86a7ad6b0ac6a5afab6ba7adad6b0ac6a5af2bcb8,
              0x6adad6b2acea5ed2b4e8ea5ad6faac6a5af2b4aa6e7af6b2ac6a7ad2b4aafa5a,
              0xd6b8bc6a5ad2bcaa6a5adeb0ecea7ad2b4a86a5adef2ee6afad2b4a86a5af6b0,
              0xfc6a5ad2b6a87a5afeb0acea5adaf4a86a5af6f0acea5ed2b6a86a5ad6b2acea,
              0xded2bcb86a5ad6b8ee6a5ed2b4f8ea7ad6b0ae6a5afab4ba6a5ad6b0ac7a5ada,
              0xbce86a5ad6b0ac7adedab4e86a5ad6f0ae6a5af2f4aa6a7ad6b2ac7a5ad2b6ba
            ]))
      (packedWordAppend 4420
        (packedWordAppend 2208
          freelyPackedNat%[
              0xfadad6b0bc6adad2fca8ea5adeb0acea5ed2b4a86,
              0xe5af6f2bc6a5ad2b4a86e7af6b0fc6a5ad2b4a8fa5afeb0acea5ad2bcaa7e5ad,
              0x6f0acea7ad2b4a87a7ad6f2ae6adad2b4a86adad6f0ee6a5edab4a86a5af6b0a,
              0xe6a5afaf4b86adad6b0ac7a5adab4a86a5ad6baaceadef2b4a86a5ad6b8ee6a5,
              0xaf2b4a8ea7ad6b0ac7a7ad2b4baea5ad6b8ac6adadafce8ea5adeb0ec6afed2f,
              0x4aa6e5ad6f0ae6adad2b6a87a7adeb0ac6a5ad2b6b8fadafeb0ac6a5ad2fca87,
              0xe5ad6f0acea5ed2bea86a7ad6f2bc6a5ad2bcb86a7ad6b0ecea5ad2b4e8ea7af,
              0x6b0ae6a5ad2b4aa7adad6b0ac7a7adab4e86adad6baac6adad2b4a86a5ad6f2e,
              0xe7a5ad2b4a86a5af6b2ac7a5ad2f4b86adad6b8bc6adadaf4a8ea5ad6b0eceaf
            ]
          freelyPackedNat%[
              0xef2f4a86e5af6b0fe6a7ad2b6a86a7ad6b0ec6a5,
              0xad2bcb8ee5ad6b0ac6a5adafce87e5ad6b0ac6a7ed2bea86a7ad6f0ae6aded2b,
              0x4b86a7adeb0ac6a5edab4b8eadaf6f0ac6a5af2f4b87adad6b2ac6a5ad2bce86,
              0xadad6babc6a5af2b4e86a5ad6b2ec6a5ad2b4aaea7af6b8ac6a5ad2b4aa7adad,
              0x6b8ac6a7adab4e86a5adeb0ec6afad2f4aa6a5af6f2fe7a7ad2b6a87a5afeb0b,
              0xc6adad2b4b86adaf6b0acea5edaf6a86a5ad6b0acea7ef2bea86a5ad6b0be6a5,
              0xed2b4b86a7ad6b0eeea5adab4b8ee5ad6b0ae6a5adaf4e87a7ad6b0ac7a7adab,
              0xce86adad6b0ac6adef2b4e86a5adeb2ac7a5af2b4aaea5af6b0ac6a5ad2f4b8f,
              0xadad6b0ac6a5ad2bce8ea5ad6b0bc6a5af2b4aa6e5af6b2fc6a7ad2b4a87a7af
            ])
        (packedWordAppend 2208
          freelyPackedNat%[
              0xeb8bc6a5ad2bca87edadeb0ecea5adab4e87a5ad6,
              0xf0ae6a7ad2b4a86a5ad6f2be7a5ed2b4a86a5adeb0aeea5adab4b86adaf6f0ac,
              0x6a5adaf6a86a5ad6b2ac6a7af2bcb86a5ad6b8bc6a5ef2b4e8ea5ad6b0ee7a5a,
              0xf2b4aaee5ad6b8ac7a5ad2f4a8fa5ad6b0ac6afadafcea6a5ad6b0ac6adef2f4,
              0xaa6a5adeb2ac7a5ad2b6a87a5afeb0bc6adad2bcb8fedadeb0acea5ed2bee86e,
              0x5af6f0ac6a5af2bca86a7ad6b2bcea5ad2b4a86a7adeb8aeea5ad2b4a86edad6,
              0xf0ac6a5adab4e87afad6b2ac6a7ad2b4a86adad6b2bc7a5edab4a86a5adeb2ae,
              0x7a5af2f4a86a5af6b8ac7a5ad2f6a8ea5ad6b8ac6afad2fca86a5ad6b0fc6a7e,
              0xf2b4a86a5ad6b0ee7a7ad2b4a86e5ad6b8ac6adad2bca8fe5adeb0ec6a5edafe
            ]
          freelyPackedNat%[
              0xea6e5ad6f0ae6a5ef2b6a87a7ad6b2ac7a5ed2b4,
              0xb86adadef0ac6a5ad2b4b8eedad6f0ac6a5ad2b6e86afad6b2ac6a5af2bcf86a,
              0x5ad6b2bcea5ad2b4e8ea5adeb8ae6a5ad2b4aa6e5ad6b8ac7a7ad2b4a87adad6,
              0xb8ac6afad2f4aa6a5ad6b0fc6a7ed2b4a86a5afeb2be7adad2b4a86a5af6b8bc,
              0x6adad2b6a8ea5ad6b0ecea5ed2fea86e5af6b0ae6a7ef2b6a86a7ad6b0aefa5a,
              0xd2bcb86a5ad6b8ae6a5adab4e8ee7ad6b0ac6a5adaf6ea6afad6b0ac6a5af2b4,
              0xf86a5ad6b2ac7a5efab4a8ea5adef0ac6a5af2f4a8ee5ad6b2ac6a5ad2b6a8ea,
              0xdad6b8bc6a5ad2bcea6a5ad6b0fcea7ad2b4aa6a5afeb0be6a5ad2b4a87e5ade,
              0xb8ec6a5ad2b4a87adadeb0ec6a5ad2f4aa6a5af6f0ae6a7ed2b6a87a5ad6b2be
            ]))))
/-- The packed integer data used for split prime 28 depth 16 d 5 d 221 all mask required. -/
def splitPrime28Depth16D5D221AllMaskRequired : ℕ :=
  (packedWordAppend 8840
    (packedWordAppend 4420
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]))
    (packedWordAppend 4420
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])
      (packedWordAppend 2208
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ]
        freelyPackedNat%[
            0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
            8 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
          ])))

/-- The packed integer data used for split prime 28 depth 16 d 5 d 221 all mask test. -/
def splitPrime28Depth16D5D221AllMaskTest (j : Fin 35360) : Bool :=
  (splitPrime28Depth16D5D221AllMaskDoubled.testBit j.val ==
      splitPrime28Depth16D5D221AllMaskGood (j.val : ℤ)) &&
    (splitPrime28Depth16D5D221AllMaskRequired.testBit (j.val % 17680) ==
      splitPrime28Depth16D5D221AllMaskGuard (j.val % 17680))

theorem splitPrime28Depth16D5D221AllMaskGuard_of_squarefree (r : Fin 17680)
    (hs : Squarefree (Nat.gcd r.val 17680)) :
    splitPrime28Depth16D5D221AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime28Depth16D5D221AllMaskPeriod (x y : ℤ) (h : x % 17680 = y % 17680) :
    splitPrime28Depth16D5D221AllMaskGood x = splitPrime28Depth16D5D221AllMaskGood y :=
  splitPrime28Depth16D5D221.intGood_congr x y h

end Freely290
