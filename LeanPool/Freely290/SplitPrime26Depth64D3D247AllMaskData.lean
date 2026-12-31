/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.SplitPrime26Depth64D3D247
public import LeanPool.Freely290.SplitPrimePackedRow
public import LeanPool.Freely290.TiledFiniteBool
public import LeanPool.Freely290.PeriodicShiftMaskRows

/-! # Split prime 26 depth 64 d3 d247 all mask data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for split prime 26 depth 64 d 3 d 247 all mask good. -/
def splitPrime26Depth64D3D247AllMaskGood (z : ℤ) : Bool :=
  splitPrime26Depth64D3D247.intGood z
/-- The packed integer data used for split prime 26 depth 64 d 3 d 247 all mask guard. -/
def splitPrime26Depth64D3D247AllMaskGuard (r : ℕ) : Bool :=
  decide (r % 4 ≠ 0)

/-- Chunk 0 of the table `splitPrime26Depth64D3D247AllMaskDoubled`. -/
def splitPrime26Depth64D3D247AllMaskDoubledChunk0 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db2db69bedb6fa2eb69fecb6df2df69a6db,
                0x6da3fb69b6cb6fb2db6bb7db6da2cb69ffcbedb2dfe9a6db7da3db6bb6eb6ffa,
                0xdb69b6fb7daacb69f6cb7db2dbeba6fb6da2df69f6cb6db2db69b6dbefa2cb79,
                0xb7cb6fb2db69aedb6de2fbe9b6cbedf2fb69b7db6fe2eb6bb6ebedb2db69afdb,
                0x6da2dbf9b6cb6dbafb69b6db6feacf69b6eb6db2dbe9aedb7da3dbfbf6cb6db3,
                0xdbe9f6db6fa2cbe9b6cbfdb3db69a6fb6fa2fb69b6cb6db2ff69b6dbedaacb79,
                0xb6cb6df2db6ba7db6da2df6bb7cbedbadb6bb7db7da3cf69b6cb6dfadb69a6db,
                0xeda2dbe9f7cb6db2db6bf6fb6da3eb69b6cb6df2dbe9aedbffa2db69becb6fb2,
                0xdb69b6db6da2efe9becb6db3db69a7db6da2db69b7ebedb2df69f6dbeda2cb6b,
                0xb6cb7dbafb69a6fb7daadf69f6cbedbadbe9befb6da2cb6bf6cb6db2ff69a6db,
                0x6faadb69b6cbefb3db69bfdb6da2eb6bb6cb6df2ffe9a6db6de2fb79b6cbedb2,
                0xfb69b7fb6de2cb69becbedbadb69a6db6dabdf69b6eb6fb2df69b6db7da2cbe9
              ]
            freelyPackedNat%[
                0xf7cb6db3dbe9e6fb6fa2dfe9f6cb6df3db69b,
                0x6db7fa2cb69b7eb6db2fb69e6db6da2dff9becb6dfadb69b7db7da2eb6bb7ebe,
                0xdb2db6ba7dbeda2df69b7cb6dbbfb6bb6db6de2cf69f6cb6db2db69eefb6da3d,
                0xb79b6eb6db2dbe9b6db6faacb69becb6fb3db69a6fb6fa2fb6bbecb6db2dbe9b,
                0x6db6dabcb69b7cbefb2db69a6fbede2db6bf6cb6dbadbe9b7db7dabef69b6cb7,
                0xdbadf69a6fb6daadb69ffcb6db2db6bb6fb6fa2cb69b6cb6ff3db69aedbeda3d,
                0xb69b6cb6db2fb69f6db6de2eb79becbedb3fb69a7db7de2db69b6cbedb2db69f,
                0xedb6daacf79b6cb6db3ff6ba6db7fa2db69f6cb6dbadbe9fffb6da2cbe9f6eb6,
                0xdb3db69e6db6feadbe9b6cb6db3db69b6db6da2cb7bbecb6df2df69aedb6da2f,
                0xb69b7cbefb2db6bb7dbede2cf69bfcbedbadbeba6db6da2ff69b6cb6ff2db69f,
                0x6fbeda2cb69bfeb7db2dbe9a6db6fa2fb69f6cb6ffbdb69b6db6fa3cb69becb6,
                0xfb2db6be6db6da2dbe9becbedb2db69b6dbfde2cb6bb6eb6df2db69a7db6daad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf79b6cb6dbadf6bb6fb6deacf69f6cb7db2db,
                0x69a7fb6da2db7bb6cb6fb3df69b6db6debcbe9b6cbedb2db69a7db6fa2fb7bfe,
                0xcb6db2fb69bedb6de2cb79b6cbffb2fb69a6db6de2df69b6cb6db2dfebb6db7d,
                0xa3cb6bb6cb6dbadb69e6fbeda2dbe9f6eb6db3db6bf6fb6fa2ebe9b6cb6dbbdb,
                0x69a6dbfda2db79beeb6db2db6bfedb6da2ef69b6cbedbadb69a7dbffe2db69b7,
                0xcbedf2db6bb6dbeda2cff9b7cb6db2fb6ba6fb6da2db69b6eb6db2dbe9bedb7d,
                0xa2cb69f6cb6fb3df69a6db6fa3dbe9becb6fb3db69b7db6da2cb69fecb6db2df,
                0xe9a6dbede3db69b6cb6ff2fb69b7fb6da2cf69f6cbedbadfeba6db6daadf6bb6,
                0xcb6db2df69b6fbedaacb69b7cb7db3db69a6db6da3fbe9b6cb6df2dbe9b6db6f,
                0xa2cb79beeb6db2fb69aedb6de2dbf9becbedbafb69b6db6fe2cb69b6eb6db2df,
                0x6baedb6da2dbfbb7cb6dbbdb69b6fb6fa2cf69f6ebfdb2db69e6fb7da2dbe9b6,
                0xeb6db3ff69f6db6daacbe9becb6db2db69afdb6da2fb6bb6cb6db2db69b6dbed
              ]
            freelyPackedNat%[
                0xe3cb69b7cbedf2fb6ba6dbede2df69f7cb6db,
                0x2db6bb6db6da3eb69b6eb7df2db69a6dbfdaadb69fecb6db3db69b6fb6fa3efe,
                0x9b6cb6fb3dbe9a6db6da3db69bfeb6fb2db69f6db6de2cb69b6cb6dfafb69a7d,
                0xb7da2fb69b6cbedb2df6bbedb6daacf6bb7cb7db2ff6ba6fb6faadb69b6cbedb,
                0x2db69bfdb6da3cbebb6cb6db2ffe9e6db6fe2db69becbedb3db69bffb6da2cb7,
                0x9becb6db2fb69aedb6debdb79b6cb6fb2fb6bb6db6da2cb6bf7cb6dbadbe9a7d,
                0xb6da2df69b6eb6df2db69f6fb7daacbe9b7eb7db3db69e6db6da2dfe9b6cb6df,
                0xadb69bedb7da2cb69b7eb6fb2db6ba6db6de2df69becbedfbfb69b6dbede2eb6,
                0x9b7cb6df2db6beedbeda2db79b7cb6db2db69b6db7faacb69f6cb6dbadb69a6f,
                0xb6da3dbebb6cb6fb3dbe9f6db6dabcbe9becbefb2db69a6fb6da2db6bf6cb6df,
                0x2fbe9b6db6dabeb79b6cbfdb2db6ba6fb6de2df6bffcb6db2df6bb7db6daacb6,
                0xbb6cb7ff2df69a6dbedaadbe9b6cb6db2dbe9f6db6fa2eb69f6cb6db3db69aed
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7da2db79becb6fb2fb69fedb6de2cf79b6cb,
                0x6db3fb69a6db7fa2db6bb7cb6db2db69ffdbeda2cfe9b6cb7db3db6ba6fb7fea,
                0xdb69b6eb6dbadb69f6db7da2cbfbb6eb6db2df69e6db6da2db69b6cbefb2db69,
                0xb7db6fa2cb69becb6df2fbe9a6dbede2fb79b7cb6ff2fb6bb6fbeda2cb69bfcb,
                0x6db2dbe9a6db7daafb69b6cb6ffadf69b6fb6da2cbe9becb7db3dbebe6db6da3,
                0xdbe9f6cb6fb2dbe9b6dbfda3cb69b6eb6fb2fb69a6db6da2ff79b6cbedbadb69,
                0xb6db6de2cb6bb7cb6db2df6ba7dbedaadb7bb7cb6db3df69b6db6deacb69b6cb,
                0xedb2dbe9e7db6da2db7bf6eb6db3fb69b6db6de2cbe9becbffb2db69aedb6fa2,
                0xdb79b6cb6db2ffe9bedb6da3cb79b7cb6db2db69a7fbeda2df69f6cbedb2db6b,
                0xb6db7daaeb69b6eb7dbadf69e6dbfdaadbe9beeb6db2db6bf6db6da2ef69b6cb,
                0x6fbadb69a6dbffa3db69bfcb6db2fb6bb6db6de2eff9b6cb6df2fb69a6dbeda2,
                0xfb69b7eb6df2db69bedbedaacb69b6cb6dbbdf69a6fb6fa2df69b6cb6db2dbe9
              ]
            freelyPackedNat%[
                0xf7db6da3cbe9f6eb6fb2dfe9e6db6de3db69b,
                0x6cb6fb2db69b7fb6da2eb79f6cb6db2dfe9aedb6deadb69b7cb6db2fb6bb7fbe,
                0xda2cb6bb7cbedb2df69a7db6dabfb6bb6cb6df2df69f6db6da2cb69feeb6db3d,
                0xb69a6fb6da2dbe9b6cb6fbadb69bedb6fa3cb79b6eb6fb2fb6baedb6da2dbf9b,
                0x6cb6dbbdb69b7dbefa2cb69b6ebedf2db6be6db6daadbe9b7cb6dbbff69b6db7,
                0xdaacf69b6eb6dbadb69efdb7da2db6bb6eb6fb2db69b6db6fe3cb69becbedb3d,
                0xb69a6db6da2fb79f6cb6df2fb69bedbeda3eb79b7cb7df2db69a6dbeda2db69f,
                0xecb6dbadf69b6db6da3ef6bb6cb7fb2db69e6db6daadbe9ffeb6db2dbe9f6fb6,
                0xda3cb69f6cb6ffadbe9a6db7da3db79b6cb6db2db6bbedb6de2cf69becb6db2f,
                0xb69a7dbefa2db6bb7cbedf2df69bfdbedaacbebb6cb6db2ff69a6db6fe2db69f,
                0x6ebedb2db69bffb7da2cbf9b6cb6fb2fb69e6db6febdb69b6cb6fb3db69bedb6,
                0xfa2cb7bf6cb6db2dbe9aedbeda2db69b6cbedf2db6bb6fb6de2cb69b7cb6dbad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf69a6db7daadf6bb6eb6dfadf69f6db7da2cb,
                0x69b7eb6db2db6ba6db6fa3df69b6cb6dfbdbe9b6dbeda2cb79b7cb6fb2fb6bee,
                0xdb6da2fb79becb6df2db69b6dbffa2eb69b6cb6df2df69a6db6da2dfebb6cb6d,
                0xb3db6bb6db6daacb69f6ebedb2dbe9e6fb7da3db6bf6eb6fb2fbe9b6db6dabcb,
                0x69b6cbfdb2db69aefb6da2db6bfecb6db2ff69b6dbedaacb79b7cbfff2db69a7,
                0xdbede2db6bb6cbedb2dfe9b7db6da2eb6bb6eb6db2db69a6fb7da2dbe9becb6d,
                0xb2db69f6db6fa3cf69b6cb6fb3dbe9aedb7fa3db79b7cb6db2db69fedb6da2cf,
                0xe9b6cbedf3db69a6db7fe2fb69b7eb6db2df69f6dbedaacffbb6cb6dbadf6ba6,
                0xdb7da2df69b6ebedbadb69b7db7da3cb69b6cb6db3fbe9a6db6de2dbe9b6cb6f,
                0xb2db69befb6da2eb79becb6df2dbe9aedbedaafb69b6cb6ff2db69b6fb6da2cf,
                0x6bbecb6db2dbeba7db6dabdb69b6eb6fb2df69f6fbfda2cb69f6eb7db2dbe9a6,
                0xfb6da3ff69f6cb6dbadbe9bedb6da2cb69bfcb6db2fb6ba6db6da2db79b6cbed
              ]
            freelyPackedNat%[
                0xf3db69b7dbede2eb6bb6cbedf2df69e7db6da,
                0x2db7bb6cb6db3fb69b6fb7de2cb69b6cbfdbadb69eedb6da3db79b6eb6fb3ffe,
                0x9b6db6fa3cbe9b6cb6db3db69affb6fa2db69f6cb6df2db69b6db6deaeb69b7c,
                0xb7db2fb69a6dbeda2df6bbecb6dbadf6bb7db7da2ef6bb6eb6fbadb69a6dbfda,
                0x2db69bfcb6db3dbebb6db6da2efe9f6cb6ff2db69aedbeda3db79bfeb6db2db6,
                0x9bedb6da2eb69becb6dfbdb69a6db6fa2fb6bb6cb6db2db6bf7db6daacbe9b7c,
                0xb6db2df69a6fb7de2db69f6eb6dbadbe9b7fb7da3cb79f6cb6db2dfe9a6db6de,
                0xadb69becb6db2db69b7fb6fa2cb7bb6cb6df2df69aedbedebfb69b6cbedf2fb6,
                0x9b7db6de2cb6bfecbedb2db69a7db7da2db69b6cb6fbadb69f6db6daacb69b6e,
                0xb6db3dbeba6db6fa3dbe9f6cb6dbbdbe9bedbefa2cb69b6eb6db2db6be6db6de,
                0x2fbe9b6cb6dbbfb69b6dbfda2cb6bb6eb6df2df6befdb6da2df6bb7cb6dbadb6,
                0xbb6db7fe2cf69b6cbedbadbe9a6db6da2dbf9f6cb6fb2fb69f6db6da3cb69bec
              ]))

/-- Chunk 1 of the table `splitPrime26Depth64D3D247AllMaskDoubled`. -/
def splitPrime26Depth64D3D247AllMaskDoubledChunk1 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7db2db69aedb6fa2fb69fecb6df2df69b6db,
                0x6da3eb69b6cb7fb2db6ba7db6da2db69ffcbedb2dfe9b6db7da3cb6bb6eb7ffa,
                0xdb69a6fb7daadb69f6cb6db2dbebb6fb6da2cf69f6cb6db2db69a6dbefa2db79,
                0xb7cb6fb2db69bedb6de2ebe9b6cbedf2fb69a7db6fe2fb6bb6ebedb2db69bfdb,
                0x6da2cbf9b6cb7dbafb69a6db6feadf69b6eb6db2dbe9bedb7da3cbfbf6cb6db3,
                0xdbe9e6db6fa2dbe9b6cbedb3db69b6fb6fa2eb69b6cb6db2ff69a6dbedaadb79,
                0xb6cb6df2db6bb7db6da2cf6bb7cbedbadb6ba7db7da3df69b6cb6dfadb69b6db,
                0xeda2cbe9f7cb6db2db6be6fb6da3fb69b6cb6df2dbe9bedbffa2cb69becb6fb2,
                0xdb69a6db6da2ffe9becb6db3db69b7db6da2cb69b7ebedb2df69e6dbeda2db6b,
                0xb6cb6dbafb69b6fb7daacf69f6cbfdbadbe9aefb6da2db6bf6cb6db2ff69b6db,
                0x6faacb69b6cbffb3db69afdb6da2fb6bb6cb6df2ffe9b6db6de2eb79b6cbedb2,
                0xfb69a7fb6de2db69becbedbadb69b6db6dabcf69b6eb6fb2df69a6db7da2dbe9
              ]
            freelyPackedNat%[
                0xf7cb6db3dbe9f6fb6fa2cfe9f6cb6df3db69a,
                0x6db7fa2db69b7eb6db2fb69f6db6da2cff9becb6dfadb69a7db7da2fb6bb7ebe,
                0xdb2db6bb7dbeda2cf69b7cb6dbbfb6ba6db6de2df69f6cb6db2db69fefb6da3c,
                0xb79b6eb6db2dbe9a6db6faadb69becb6fb3db69b6fb6fa2eb6bbecb6db2dbe9a,
                0x6db6dabdb69b7cbefb2db69b6fbede2cb6bf6cb6dbadbe9a7db7dabff69b6cb6,
                0xdbadf69b6fb6daacb69ffcb7db2db6ba6fb6fa2db69b6cb6ff3db69bedbeda3c,
                0xb69b6cb6db2fb69e6db6de2fb79becbedb3fb69b7db7de2cb69b6cbedb2db69e,
                0xedb6daadf79b6cb6db3ff6bb6db7fa2cb69f6cb6dbadbe9effb6da2dbe9f6eb6,
                0xdb3db69f6db6feacbe9b6cb7db3db69a6db6da2db7bbecb6df2df69bedb6da2e,
                0xb69b7cbefb2db6ba7dbede2df69bfcbedbadbebb6db6da2ef69b6cb6ff2db69e,
                0x6fbeda2db69bfeb6db2dbe9b6db6fa2eb69f6cb6ffbdb69a6db6fa3db69becb6,
                0xfb2db6bf6db6da2cbe9becbedb2db69a6dbfde2db6bb6eb6df2db69b7db6daac
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf79b6cb7dbadf6ba6fb6deadf69f6cb6db2db,
                0x69b7fb6da2cb7bb6cb6fb3df69a6db6debdbe9b6cbedb2db69b7db6fa2eb7bfe,
                0xcb6db2fb69aedb6de2db79b6cbefb2fb69b6db6de2cf69b6cb6db2dfeba6db7d,
                0xa3db6bb6cb6dbadb69f6fbeda2cbe9f6eb7db3db6be6fb6fa2fbe9b6cb6dbbdb,
                0x69b6dbfda2cb79beeb6db2db6beedb6da2ff69b6cbedbadb69b7dbffe2cb69b7,
                0xcbedf2db6ba6dbeda2dff9b7cb6db2fb6bb6fb6da2cb69b6eb7db2dbe9aedb7d,
                0xa2db69f6cb6fb3df69b6db6fa3cbe9becb7fb3db69a7db6da2db69fecb6db2df,
                0xe9b6dbede3cb69b6cb7ff2fb69a7fb6da2df69f6cbedbadfebb6db6daacf6bb6,
                0xcb7db2df69a6fbedaadb69b7cb6db3db69b6db6da3ebe9b6cb6df2dbe9a6db6f,
                0xa2db79beeb6db2fb69bedb6de2cbf9becbedbafb69a6db6fe2db69b6eb6db2df,
                0x6bbedb6da2cbfbb7cb6dbbdb69a6fb6fa2df69f6ebedb2db69f6fb7da2cbe9b6,
                0xeb6db3ff69e6db6daadbe9becb6db2db69bfdb6da2eb6bb6cb6db2db69a6dbed
              ]
            freelyPackedNat%[
                0xe3db69b7cbedf2fb6bb6dbede2cf69f7cb6db,
                0x2db6ba6db6da3fb69b6eb6df2db69b6dbfdaacb69fecb6db3db69a6fb6fa3ffe,
                0x9b6cb6fb3dbe9b6db6da3cb69bfeb6fb2db69e6db6de2db69b6cb6dfafb69b7d,
                0xb7da2eb69b6cbedb2df6baedb6daadf6bb7cb6db2ff6bb6fb6faacb69b6cbfdb,
                0x2db69afdb6da3dbebb6cb6db2ffe9f6db6fe2cb69becbedb3db69affb6da2db7,
                0x9becb6db2fb69bedb6debcb79b6cb6fb2fb6ba6db6da2db6bf7cb6dbadbe9b7d,
                0xb6da2cf69b6eb7df2db69e6fb7daadbe9b7eb6db3db69f6db6da2cfe9b6cb6df,
                0xadb69aedb7da2db69b7eb6fb2db6bb6db6de2cf69becbedfbfb69a6dbede2fb6,
                0x9b7cb6df2db6bfedbeda2cb79b7cb7db2db69a6db7faadb69f6cb6dbadb69b6f,
                0xb6da3cbebb6cb6fb3dbe9e6db6dabdbe9becbefb2db69b6fb6da2cb6bf6cb6df,
                0x2fbe9a6db6dabfb79b6cbedb2db6bb6fb6de2cf6bffcb6db2df6ba7db6daadb6,
                0xbb6cb6ff2df69b6dbedaacbe9b6cb6db2dbe9e6db6fa2fb69f6cb6db3db69bed
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7da2cb79becb6fb2fb69eedb6de2df79b6cb,
                0x6db3fb69b6db7fa2cb6bb7cb6db2db69efdbeda2dfe9b6cb6db3db6bb6fb7fea,
                0xcb69b6eb7dbadb69e6db7da2dbfbb6eb6db2df69f6db6da2cb69b6cbefb2db69,
                0xa7db6fa2db69becb6df2fbe9b6dbede2eb79b7cb6ff2fb6ba6fbeda2db69bfcb,
                0x6db2dbe9b6db7daaeb69b6cb6ffadf69a6fb6da2dbe9becb6db3dbebf6db6da3,
                0xcbe9f6cb6fb2dbe9a6dbfda3db69b6eb6fb2fb69b6db6da2ef79b6cbedbadb69,
                0xa6db6de2db6bb7cb6db2df6bb7dbedaacb7bb7cb7db3df69a6db6deadb69b6cb,
                0xedb2dbe9f7db6da2cb7bf6eb6db3fb69a6db6de2dbe9becbefb2db69bedb6fa2,
                0xcb79b6cb6db2ffe9aedb6da3db79b7cb6db2db69b7fbeda2cf69f6cbedb2db6b,
                0xa6db7daafb69b6eb6dbadf69f6dbfdaacbe9beeb6db2db6be6db6da2ff69b6cb,
                0x6fbadb69b6dbffa3cb69bfcb6db2fb6ba6db6de2fff9b6cb6df2fb69b6dbeda2,
                0xeb69b7eb6df2db69aedbedaadb69b6cb6dbbdf69b6fb6fa2cf69b6cb7db2dbe9
              ]
            freelyPackedNat%[
                0xe7db6da3dbe9f6eb6fb2dfe9f6db6de3cb69b,
                0x6cb7fb2db69a7fb6da2fb79f6cb6db2dfe9bedb6deacb69b7cb7db2fb6ba7fbe,
                0xda2db6bb7cbedb2df69b7db6dabeb6bb6cb6df2df69e6db6da2db69feeb6db3d,
                0xb69b6fb6da2cbe9b6cb6fbadb69aedb6fa3db79b6eb6fb2fb6bbedb6da2cbf9b,
                0x6cb6dbbdb69a7dbefa2db69b6ebedf2db6bf6db6daacbe9b7cb7dbbff69a6db7,
                0xdaadf69b6eb6dbadb69ffdb7da2cb6bb6eb6fb2db69a6db6fe3db69becbedb3d,
                0xb69b6db6da2eb79f6cb6df2fb69aedbeda3fb79b7cb6df2db69b6dbeda2cb69f,
                0xecb6dbadf69a6db6da3ff6bb6cb6fb2db69f6db6daacbe9ffeb6db2dbe9e6fb6,
                0xda3db69f6cb6ffadbe9b6db7da3cb79b6cb6db2db6baedb6de2df69becb6db2f,
                0xb69b7dbefa2cb6bb7cbedf2df69afdbedaadbebb6cb6db2ff69b6db6fe2cb69f,
                0x6ebedb2db69affb7da2dbf9b6cb6fb2fb69f6db6febcb69b6cb6fb3db69aedb6,
                0xfa2db7bf6cb6db2dbe9bedbeda2cb69b6cbfdf2db6ba6fb6de2db69b7cb6dbad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf69b6db7daacf6bb6eb6dfadf69e6db7da2db,
                0x69b7eb6db2db6bb6db6fa3cf69b6cb6dfbdbe9a6dbeda2db79b7cb6fb2fb6bfe,
                0xdb6da2eb79becb6df2db69a6dbffa2fb69b6cb6df2df69b6db6da2cfebb6cb7d,
                0xb3db6ba6db6daadb69f6ebedb2dbe9f6fb7da3cb6bf6eb6fb2fbe9a6db6dabdb,
                0x69b6cbedb2db69befb6da2cb6bfecb6db2ff69a6dbedaadb79b7cbeff2db69b7,
                0xdbede2cb6bb6cbedb2dfe9a7db6da2fb6bb6eb6db2db69b6fb7da2cbe9becb7d,
                0xb2db69e6db6fa3df69b6cb6fb3dbe9bedb7fa3cb79b7cb6db2db69eedb6da2df,
                0xe9b6cbedf3db69b6db7fe2eb69b7eb6db2df69e6dbedaadffbb6cb6dbadf6bb6,
                0xdb7da2cf69b6ebedbadb69a7db7da3db69b6cb6db3fbe9b6db6de2cbe9b6cb6f,
                0xb2db69aefb6da2fb79becb6df2dbe9bedbedaaeb69b6cb6ff2db69a6fb6da2df,
                0x6bbecb6db2dbebb7db6dabcb69b6eb6fb2df69e6fbfda2db69f6eb6db2dbe9b6,
                0xfb6da3ef69f6cb6dbadbe9aedb6da2db69bfcb6db2fb6bb6db6da2cb79b6cbed
              ]
            freelyPackedNat%[
                0xf3db69a7dbede2fb6bb6cbedf2df69f7db6da,
                0x2cb7bb6cb6db3fb69a6fb7de2db69b6cbedbadb69fedb6da3cb79b6eb6fb3ffe,
                0x9a6db6fa3dbe9b6cb6db3db69bffb6fa2cb69f6cb6df2db69a6db6deafb69b7c,
                0xb6db2fb69b6dbeda2cf6bbecb6dbadf6ba7db7da2ff6bb6eb6fbadb69b6dbfda,
                0x2cb69bfcb6db3dbeba6db6da2ffe9f6cb6ff2db69bedbeda3cb79bfeb6db2db6,
                0x9aedb6da2fb69becb6dfbdb69b6db6fa2eb6bb6cb6db2db6be7db6daadbe9b7c,
                0xb6db2df69b6fb7de2cb69f6eb7dbadbe9a7fb7da3db79f6cb6db2dfe9b6db6de,
                0xacb69becb7db2db69a7fb6fa2db7bb6cb6df2df69bedbedebeb69b6cbedf2fb6,
                0x9a7db6de2db6bfecbedb2db69b7db7da2cb69b6cb7fbadb69e6db6daadb69b6e,
                0xb6db3dbebb6db6fa3cbe9f6cb6dbbdbe9aedbefa2db69b6eb6db2db6bf6db6de,
                0x2ebe9b6cb6dbbfb69a6dbfda2db6bb6eb6df2df6bffdb6da2cf6bb7cb6dbadb6,
                0xba6db7fe2df69b6cbedbadbe9b6db6da2cbf9f6cb6fb2fb69e6db6da3db69bec
              ]))

/-- Chunk 2 of the table `splitPrime26Depth64D3D247AllMaskDoubled`. -/
def splitPrime26Depth64D3D247AllMaskDoubledChunk2 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb6db2db69bedb6fa2eb69fecb6df2df69a6db,
                0x6da3fb69b6cb6fb2db6bb7db6da2cb69ffcbedb2dfe9a6db7da3db6bb6eb6ffa,
                0xdb69b6fb7daacb69f6cb7db2dbeba6fb6da2df69f6cb6db2db69b6dbefa2cb79,
                0xb7cb6fb2db69aedb6de2fbe9b6cbedf2fb69b7db6fe2eb6bb6ebedb2db69afdb,
                0x6da2dbf9b6cb6dbafb69b6db6feacf69b6eb6db2dbe9aedb7da3dbfbf6cb6db3,
                0xdbe9f6db6fa2cbe9b6cbfdb3db69a6fb6fa2fb69b6cb6db2ff69b6dbedaacb79,
                0xb6cb6df2db6ba7db6da2df6bb7cbedbadb6bb7db7da3cf69b6cb6dfadb69a6db,
                0xeda2dbe9f7cb6db2db6bf6fb6da3eb69b6cb6df2dbe9aedbffa2db69becb6fb2,
                0xdb69b6db6da2efe9becb6db3db69a7db6da2db69b7ebedb2df69f6dbeda2cb6b,
                0xb6cb7dbafb69a6fb7daadf69f6cbedbadbe9befb6da2cb6bf6cb6db2ff69a6db,
                0x6faadb69b6cbefb3db69bfdb6da2eb6bb6cb6df2ffe9a6db6de2fb79b6cbedb2,
                0xfb69b7fb6de2cb69becbedbadb69a6db6dabdf69b6eb6fb2df69b6db7da2cbe9
              ]
            freelyPackedNat%[
                0xf7cb6db3dbe9e6fb6fa2dfe9f6cb6df3db69b,
                0x6db7fa2cb69b7eb6db2fb69e6db6da2dff9becb6dfadb69b7db7da2eb6bb7ebe,
                0xdb2db6ba7dbeda2df69b7cb6dbbfb6bb6db6de2cf69f6cb6db2db69eefb6da3d,
                0xb79b6eb6db2dbe9b6db6faacb69becb6fb3db69a6fb6fa2fb6bbecb6db2dbe9b,
                0x6db6dabcb69b7cbefb2db69a6fbede2db6bf6cb6dbadbe9b7db7dabef69b6cb7,
                0xdbadf69a6fb6daadb69ffcb6db2db6bb6fb6fa2cb69b6cb6ff3db69aedbeda3d,
                0xb69b6cb6db2fb69f6db6de2eb79becbedb3fb69a7db7de2db69b6cbedb2db69f,
                0xedb6daacf79b6cb6db3ff6ba6db7fa2db69f6cb6dbadbe9fffb6da2cbe9f6eb6,
                0xdb3db69e6db6feadbe9b6cb6db3db69b6db6da2cb7bbecb6df2df69aedb6da2f,
                0xb69b7cbefb2db6bb7dbede2cf69bfcbedbadbeba6db6da2ff69b6cb6ff2db69f,
                0x6fbeda2cb69bfeb7db2dbe9a6db6fa2fb69f6cb6ffbdb69b6db6fa3cb69becb6,
                0xfb2db6be6db6da2dbe9becbedb2db69b6dbfde2cb6bb6eb6df2db69a7db6daad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf79b6cb6dbadf6bb6fb6deacf69f6cb7db2db,
                0x69a7fb6da2db7bb6cb6fb3df69b6db6debcbe9b6cbedb2db69a7db6fa2fb7bfe,
                0xcb6db2fb69bedb6de2cb79b6cbffb2fb69a6db6de2df69b6cb6db2dfebb6db7d,
                0xa3cb6bb6cb6dbadb69e6fbeda2dbe9f6eb6db3db6bf6fb6fa2ebe9b6cb6dbbdb,
                0x69a6dbfda2db79beeb6db2db6bfedb6da2ef69b6cbedbadb69a7dbffe2db69b7,
                0xcbedf2db6bb6dbeda2cff9b7cb6db2fb6ba6fb6da2db69b6eb6db2dbe9bedb7d,
                0xa2cb69f6cb6fb3df69a6db6fa3dbe9becb6fb3db69b7db6da2cb69fecb6db2df,
                0xe9a6dbede3db69b6cb6ff2fb69b7fb6da2cf69f6cbedbadfeba6db6daadf6bb6,
                0xcb6db2df69b6fbedaacb69b7cb7db3db69a6db6da3fbe9b6cb6df2dbe9b6db6f,
                0xa2cb79beeb6db2fb69aedb6de2dbf9becbedbafb69b6db6fe2cb69b6eb6db2df,
                0x6baedb6da2dbfbb7cb6dbbdb69b6fb6fa2cf69f6ebfdb2db69e6fb7da2dbe9b6,
                0xeb6db3ff69f6db6daacbe9becb6db2db69afdb6da2fb6bb6cb6db2db69b6dbed
              ]
            freelyPackedNat%[
                0xe3cb69b7cbedf2fb6ba6dbede2df69f7cb6db,
                0x2db6bb6db6da3eb69b6eb7df2db69a6dbfdaadb69fecb6db3db69b6fb6fa3efe,
                0x9b6cb6fb3dbe9a6db6da3db69bfeb6fb2db69f6db6de2cb69b6cb6dfafb69a7d,
                0xb7da2fb69b6cbedb2df6bbedb6daacf6bb7cb7db2ff6ba6fb6faadb69b6cbedb,
                0x2db69bfdb6da3cbebb6cb6db2ffe9e6db6fe2db69becbedb3db69bffb6da2cb7,
                0x9becb6db2fb69aedb6debdb79b6cb6fb2fb6bb6db6da2cb6bf7cb6dbadbe9a7d,
                0xb6da2df69b6eb6df2db69f6fb7daacbe9b7eb7db3db69e6db6da2dfe9b6cb6df,
                0xadb69bedb7da2cb69b7eb6fb2db6ba6db6de2df69becbedfbfb69b6dbede2eb6,
                0x9b7cb6df2db6beedbeda2db79b7cb6db2db69b6db7faacb69f6cb6dbadb69a6f,
                0xb6da3dbebb6cb6fb3dbe9f6db6dabcbe9becbefb2db69a6fb6da2db6bf6cb6df,
                0x2fbe9b6db6dabeb79b6cbfdb2db6ba6fb6de2df6bffcb6db2df6bb7db6daacb6,
                0xbb6cb7ff2df69a6dbedaadbe9b6cb6db2dbe9f6db6fa2eb69f6cb6db3db69aed
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7da2db79becb6fb2fb69fedb6de2cf79b6cb,
                0x6db3fb69a6db7fa2db6bb7cb6db2db69ffdbeda2cfe9b6cb7db3db6ba6fb7fea,
                0xdb69b6eb6dbadb69f6db7da2cbfbb6eb6db2df69e6db6da2db69b6cbefb2db69,
                0xb7db6fa2cb69becb6df2fbe9a6dbede2fb79b7cb6ff2fb6bb6fbeda2cb69bfcb,
                0x6db2dbe9a6db7daafb69b6cb6ffadf69b6fb6da2cbe9becb7db3dbebe6db6da3,
                0xdbe9f6cb6fb2dbe9b6dbfda3cb69b6eb6fb2fb69a6db6da2ff79b6cbedbadb69,
                0xb6db6de2cb6bb7cb6db2df6ba7dbedaadb7bb7cb6db3df69b6db6deacb69b6cb,
                0xedb2dbe9e7db6da2db7bf6eb6db3fb69b6db6de2cbe9becbffb2db69aedb6fa2,
                0xdb79b6cb6db2ffe9bedb6da3cb79b7cb6db2db69a7fbeda2df69f6cbedb2db6b,
                0xb6db7daaeb69b6eb7dbadf69e6dbfdaadbe9beeb6db2db6bf6db6da2ef69b6cb,
                0x6fbadb69a6dbffa3db69bfcb6db2fb6bb6db6de2eff9b6cb6df2fb69a6dbeda2,
                0xfb69b7eb6df2db69bedbedaacb69b6cb6dbbdf69a6fb6fa2df69b6cb6db2dbe9
              ]
            freelyPackedNat%[
                0xf7db6da3cbe9f6eb6fb2dfe9e6db6de3db69b,
                0x6cb6fb2db69b7fb6da2eb79f6cb6db2dfe9aedb6deadb69b7cb6db2fb6bb7fbe,
                0xda2cb6bb7cbedb2df69a7db6dabfb6bb6cb6df2df69f6db6da2cb69feeb6db3d,
                0xb69a6fb6da2dbe9b6cb6fbadb69bedb6fa3cb79b6eb6fb2fb6baedb6da2dbf9b,
                0x6cb6dbbdb69b7dbefa2cb69b6ebedf2db6be6db6daadbe9b7cb6dbbff69b6db7,
                0xdaacf69b6eb6dbadb69efdb7da2db6bb6eb6fb2db69b6db6fe3cb69becbedb3d,
                0xb69a6db6da2fb79f6cb6df2fb69bedbeda3eb79b7cb7df2db69a6dbeda2db69f,
                0xecb6dbadf69b6db6da3ef6bb6cb7fb2db69e6db6daadbe9ffeb6db2dbe9f6fb6,
                0xda3cb69f6cb6ffadbe9a6db7da3db79b6cb6db2db6bbedb6de2cf69becb6db2f,
                0xb69a7dbefa2db6bb7cbedf2df69bfdbedaacbebb6cb6db2ff69a6db6fe2db69f,
                0x6ebedb2db69bffb7da2cbf9b6cb6fb2fb69e6db6febdb69b6cb6fb3db69bedb6,
                0xfa2cb7bf6cb6db2dbe9aedbeda2db69b6cbedf2db6bb6fb6de2cb69b7cb6dbad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf69a6db7daadf6bb6eb6dfadf69f6db7da2cb,
                0x69b7eb6db2db6ba6db6fa3df69b6cb6dfbdbe9b6dbeda2cb79b7cb6fb2fb6bee,
                0xdb6da2fb79becb6df2db69b6dbffa2eb69b6cb6df2df69a6db6da2dfebb6cb6d,
                0xb3db6bb6db6daacb69f6ebedb2dbe9e6fb7da3db6bf6eb6fb2fbe9b6db6dabcb,
                0x69b6cbfdb2db69aefb6da2db6bfecb6db2ff69b6dbedaacb79b7cbfff2db69a7,
                0xdbede2db6bb6cbedb2dfe9b7db6da2eb6bb6eb6db2db69a6fb7da2dbe9becb6d,
                0xb2db69f6db6fa3cf69b6cb6fb3dbe9aedb7fa3db79b7cb6db2db69fedb6da2cf,
                0xe9b6cbedf3db69a6db7fe2fb69b7eb6db2df69f6dbedaacffbb6cb6dbadf6ba6,
                0xdb7da2df69b6ebedbadb69b7db7da3cb69b6cb6db3fbe9a6db6de2dbe9b6cb6f,
                0xb2db69befb6da2eb79becb6df2dbe9aedbedaafb69b6cb6ff2db69b6fb6da2cf,
                0x6bbecb6db2dbeba7db6dabdb69b6eb6fb2df69f6fbfda2cb69f6eb7db2dbe9a6,
                0xfb6da3ff69f6cb6dbadbe9bedb6da2cb69bfcb6db2fb6ba6db6da2db79b6cbed
              ]
            freelyPackedNat%[
                0xf3db69b7dbede2eb6bb6cbedf2df69e7db6da,
                0x2db7bb6cb6db3fb69b6fb7de2cb69b6cbfdbadb69eedb6da3db79b6eb6fb3ffe,
                0x9b6db6fa3cbe9b6cb6db3db69affb6fa2db69f6cb6df2db69b6db6deaeb69b7c,
                0xb7db2fb69a6dbeda2df6bbecb6dbadf6bb7db7da2ef6bb6eb6fbadb69a6dbfda,
                0x2db69bfcb6db3dbebb6db6da2efe9f6cb6ff2db69aedbeda3db79bfeb6db2db6,
                0x9bedb6da2eb69becb6dfbdb69a6db6fa2fb6bb6cb6db2db6bf7db6daacbe9b7c,
                0xb6db2df69a6fb7de2db69f6eb6dbadbe9b7fb7da3cb79f6cb6db2dfe9a6db6de,
                0xadb69becb6db2db69b7fb6fa2cb7bb6cb6df2df69aedbedebfb69b6cbedf2fb6,
                0x9b7db6de2cb6bfecbedb2db69a7db7da2db69b6cb6fbadb69f6db6daacb69b6e,
                0xb6db3dbeba6db6fa3dbe9f6cb6dbbdbe9bedbefa2cb69b6eb6db2db6be6db6de,
                0x2fbe9b6cb6dbbfb69b6dbfda2cb6bb6eb6df2df6befdb6da2df6bb7cb6dbadb6,
                0xbb6db7fe2cf69b6cbedbadbe9a6db6da2dbf9f6cb6fb2fb69f6db6da3cb69bec
              ]))

/-- Chunk 3 of the table `splitPrime26Depth64D3D247AllMaskDoubled`. -/
def splitPrime26Depth64D3D247AllMaskDoubledChunk3 : ℕ :=
  packedWordAppend 11856
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7db2db69aedb6fa2fb69fecb6df2df69b6db,
                0x6da3eb69b6cb7fb2db6ba7db6da2db69ffcbedb2dfe9b6db7da3cb6bb6eb7ffa,
                0xdb69a6fb7daadb69f6cb6db2dbebb6fb6da2cf69f6cb6db2db69a6dbefa2db79,
                0xb7cb6fb2db69bedb6de2ebe9b6cbedf2fb69a7db6fe2fb6bb6ebedb2db69bfdb,
                0x6da2cbf9b6cb7dbafb69a6db6feadf69b6eb6db2dbe9bedb7da3cbfbf6cb6db3,
                0xdbe9e6db6fa2dbe9b6cbedb3db69b6fb6fa2eb69b6cb6db2ff69a6dbedaadb79,
                0xb6cb6df2db6bb7db6da2cf6bb7cbedbadb6ba7db7da3df69b6cb6dfadb69b6db,
                0xeda2cbe9f7cb6db2db6be6fb6da3fb69b6cb6df2dbe9bedbffa2cb69becb6fb2,
                0xdb69a6db6da2ffe9becb6db3db69b7db6da2cb69b7ebedb2df69e6dbeda2db6b,
                0xb6cb6dbafb69b6fb7daacf69f6cbfdbadbe9aefb6da2db6bf6cb6db2ff69b6db,
                0x6faacb69b6cbffb3db69afdb6da2fb6bb6cb6df2ffe9b6db6de2eb79b6cbedb2,
                0xfb69a7fb6de2db69becbedbadb69b6db6dabcf69b6eb6fb2df69a6db7da2dbe9
              ]
            freelyPackedNat%[
                0xf7cb6db3dbe9f6fb6fa2cfe9f6cb6df3db69a,
                0x6db7fa2db69b7eb6db2fb69f6db6da2cff9becb6dfadb69a7db7da2fb6bb7ebe,
                0xdb2db6bb7dbeda2cf69b7cb6dbbfb6ba6db6de2df69f6cb6db2db69fefb6da3c,
                0xb79b6eb6db2dbe9a6db6faadb69becb6fb3db69b6fb6fa2eb6bbecb6db2dbe9a,
                0x6db6dabdb69b7cbefb2db69b6fbede2cb6bf6cb6dbadbe9a7db7dabff69b6cb6,
                0xdbadf69b6fb6daacb69ffcb7db2db6ba6fb6fa2db69b6cb6ff3db69bedbeda3c,
                0xb69b6cb6db2fb69e6db6de2fb79becbedb3fb69b7db7de2cb69b6cbedb2db69e,
                0xedb6daadf79b6cb6db3ff6bb6db7fa2cb69f6cb6dbadbe9effb6da2dbe9f6eb6,
                0xdb3db69f6db6feacbe9b6cb7db3db69a6db6da2db7bbecb6df2df69bedb6da2e,
                0xb69b7cbefb2db6ba7dbede2df69bfcbedbadbebb6db6da2ef69b6cb6ff2db69e,
                0x6fbeda2db69bfeb6db2dbe9b6db6fa2eb69f6cb6ffbdb69a6db6fa3db69becb6,
                0xfb2db6bf6db6da2cbe9becbedb2db69a6dbfde2db6bb6eb6df2db69b7db6daac
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf79b6cb7dbadf6ba6fb6deadf69f6cb6db2db,
                0x69b7fb6da2cb7bb6cb6fb3df69a6db6debdbe9b6cbedb2db69b7db6fa2eb7bfe,
                0xcb6db2fb69aedb6de2db79b6cbefb2fb69b6db6de2cf69b6cb6db2dfeba6db7d,
                0xa3db6bb6cb6dbadb69f6fbeda2cbe9f6eb7db3db6be6fb6fa2fbe9b6cb6dbbdb,
                0x69b6dbfda2cb79beeb6db2db6beedb6da2ff69b6cbedbadb69b7dbffe2cb69b7,
                0xcbedf2db6ba6dbeda2dff9b7cb6db2fb6bb6fb6da2cb69b6eb7db2dbe9aedb7d,
                0xa2db69f6cb6fb3df69b6db6fa3cbe9becb7fb3db69a7db6da2db69fecb6db2df,
                0xe9b6dbede3cb69b6cb7ff2fb69a7fb6da2df69f6cbedbadfebb6db6daacf6bb6,
                0xcb7db2df69a6fbedaadb69b7cb6db3db69b6db6da3ebe9b6cb6df2dbe9a6db6f,
                0xa2db79beeb6db2fb69bedb6de2cbf9becbedbafb69a6db6fe2db69b6eb6db2df,
                0x6bbedb6da2cbfbb7cb6dbbdb69a6fb6fa2df69f6ebedb2db69f6fb7da2cbe9b6,
                0xeb6db3ff69e6db6daadbe9becb6db2db69bfdb6da2eb6bb6cb6db2db69a6dbed
              ]
            freelyPackedNat%[
                0xe3db69b7cbedf2fb6bb6dbede2cf69f7cb6db,
                0x2db6ba6db6da3fb69b6eb6df2db69b6dbfdaacb69fecb6db3db69a6fb6fa3ffe,
                0x9b6cb6fb3dbe9b6db6da3cb69bfeb6fb2db69e6db6de2db69b6cb6dfafb69b7d,
                0xb7da2eb69b6cbedb2df6baedb6daadf6bb7cb6db2ff6bb6fb6faacb69b6cbfdb,
                0x2db69afdb6da3dbebb6cb6db2ffe9f6db6fe2cb69becbedb3db69affb6da2db7,
                0x9becb6db2fb69bedb6debcb79b6cb6fb2fb6ba6db6da2db6bf7cb6dbadbe9b7d,
                0xb6da2cf69b6eb7df2db69e6fb7daadbe9b7eb6db3db69f6db6da2cfe9b6cb6df,
                0xadb69aedb7da2db69b7eb6fb2db6bb6db6de2cf69becbedfbfb69a6dbede2fb6,
                0x9b7cb6df2db6bfedbeda2cb79b7cb7db2db69a6db7faadb69f6cb6dbadb69b6f,
                0xb6da3cbebb6cb6fb3dbe9e6db6dabdbe9becbefb2db69b6fb6da2cb6bf6cb6df,
                0x2fbe9a6db6dabfb79b6cbedb2db6bb6fb6de2cf6bffcb6db2df6ba7db6daadb6,
                0xbb6cb6ff2df69b6dbedaacbe9b6cb6db2dbe9e6db6fa2fb69f6cb6db3db69bed
              ]))
        (packedWordAppend 5928
          (packedWordAppend 2964
            freelyPackedNat%[
                0xb7da2cb79becb6fb2fb69eedb6de2df79b6cb,
                0x6db3fb69b6db7fa2cb6bb7cb6db2db69efdbeda2dfe9b6cb6db3db6bb6fb7fea,
                0xcb69b6eb7dbadb69e6db7da2dbfbb6eb6db2df69f6db6da2cb69b6cbefb2db69,
                0xa7db6fa2db69becb6df2fbe9b6dbede2eb79b7cb6ff2fb6ba6fbeda2db69bfcb,
                0x6db2dbe9b6db7daaeb69b6cb6ffadf69a6fb6da2dbe9becb6db3dbebf6db6da3,
                0xcbe9f6cb6fb2dbe9a6dbfda3db69b6eb6fb2fb69b6db6da2ef79b6cbedbadb69,
                0xa6db6de2db6bb7cb6db2df6bb7dbedaacb7bb7cb7db3df69a6db6deadb69b6cb,
                0xedb2dbe9f7db6da2cb7bf6eb6db3fb69a6db6de2dbe9becbefb2db69bedb6fa2,
                0xcb79b6cb6db2ffe9aedb6da3db79b7cb6db2db69b7fbeda2cf69f6cbedb2db6b,
                0xa6db7daafb69b6eb6dbadf69f6dbfdaacbe9beeb6db2db6be6db6da2ff69b6cb,
                0x6fbadb69b6dbffa3cb69bfcb6db2fb6ba6db6de2fff9b6cb6df2fb69b6dbeda2,
                0xeb69b7eb6df2db69aedbedaadb69b6cb6dbbdf69b6fb6fa2cf69b6cb7db2dbe9
              ]
            freelyPackedNat%[
                0xe7db6da3dbe9f6eb6fb2dfe9f6db6de3cb69b,
                0x6cb7fb2db69a7fb6da2fb79f6cb6db2dfe9bedb6deacb69b7cb7db2fb6ba7fbe,
                0xda2db6bb7cbedb2df69b7db6dabeb6bb6cb6df2df69e6db6da2db69feeb6db3d,
                0xb69b6fb6da2cbe9b6cb6fbadb69aedb6fa3db79b6eb6fb2fb6bbedb6da2cbf9b,
                0x6cb6dbbdb69a7dbefa2db69b6ebedf2db6bf6db6daacbe9b7cb7dbbff69a6db7,
                0xdaadf69b6eb6dbadb69ffdb7da2cb6bb6eb6fb2db69a6db6fe3db69becbedb3d,
                0xb69b6db6da2eb79f6cb6df2fb69aedbeda3fb79b7cb6df2db69b6dbeda2cb69f,
                0xecb6dbadf69a6db6da3ff6bb6cb6fb2db69f6db6daacbe9ffeb6db2dbe9e6fb6,
                0xda3db69f6cb6ffadbe9b6db7da3cb79b6cb6db2db6baedb6de2df69becb6db2f,
                0xb69b7dbefa2cb6bb7cbedf2df69afdbedaadbebb6cb6db2ff69b6db6fe2cb69f,
                0x6ebedb2db69affb7da2dbf9b6cb6fb2fb69f6db6febcb69b6cb6fb3db69aedb6,
                0xfa2db7bf6cb6db2dbe9bedbeda2cb69b6cbfdf2db6ba6fb6de2db69b7cb6dbad
              ])
          (packedWordAppend 2964
            freelyPackedNat%[
                0xf69b6db7daacf6bb6eb6dfadf69e6db7da2db,
                0x69b7eb6db2db6bb6db6fa3cf69b6cb6dfbdbe9a6dbeda2db79b7cb6fb2fb6bfe,
                0xdb6da2eb79becb6df2db69a6dbffa2fb69b6cb6df2df69b6db6da2cfebb6cb7d,
                0xb3db6ba6db6daadb69f6ebedb2dbe9f6fb7da3cb6bf6eb6fb2fbe9a6db6dabdb,
                0x69b6cbedb2db69befb6da2cb6bfecb6db2ff69a6dbedaadb79b7cbeff2db69b7,
                0xdbede2cb6bb6cbedb2dfe9a7db6da2fb6bb6eb6db2db69b6fb7da2cbe9becb7d,
                0xb2db69e6db6fa3df69b6cb6fb3dbe9bedb7fa3cb79b7cb6db2db69eedb6da2df,
                0xe9b6cbedf3db69b6db7fe2eb69b7eb6db2df69e6dbedaadffbb6cb6dbadf6bb6,
                0xdb7da2cf69b6ebedbadb69a7db7da3db69b6cb6db3fbe9b6db6de2cbe9b6cb6f,
                0xb2db69aefb6da2fb79becb6df2dbe9bedbedaaeb69b6cb6ff2db69a6fb6da2df,
                0x6bbecb6db2dbebb7db6dabcb69b6eb6fb2df69e6fbfda2db69f6eb6db2dbe9b6,
                0xfb6da3ef69f6cb6dbadbe9aedb6da2db69bfcb6db2fb6bb6db6da2cb79b6cbed
              ]
            freelyPackedNat%[
                0xf3db69a7dbede2fb6bb6cbedf2df69f7db6da,
                0x2cb7bb6cb6db3fb69a6fb7de2db69b6cbedbadb69fedb6da3cb79b6eb6fb3ffe,
                0x9a6db6fa3dbe9b6cb6db3db69bffb6fa2cb69f6cb6df2db69a6db6deafb69b7c,
                0xb6db2fb69b6dbeda2cf6bbecb6dbadf6ba7db7da2ff6bb6eb6fbadb69b6dbfda,
                0x2cb69bfcb6db3dbeba6db6da2ffe9f6cb6ff2db69bedbeda3cb79bfeb6db2db6,
                0x9aedb6da2fb69becb6dfbdb69b6db6fa2eb6bb6cb6db2db6be7db6daadbe9b7c,
                0xb6db2df69b6fb7de2cb69f6eb7dbadbe9a7fb7da3db79f6cb6db2dfe9b6db6de,
                0xacb69becb7db2db69a7fb6fa2db7bb6cb6df2df69bedbedebeb69b6cbedf2fb6,
                0x9a7db6de2db6bfecbedb2db69b7db7da2cb69b6cb7fbadb69e6db6daadb69b6e,
                0xb6db3dbebb6db6fa3cbe9f6cb6dbbdbe9aedbefa2db69b6eb6db2db6bf6db6de,
                0x2ebe9b6cb6dbbfb69a6dbfda2db6bb6eb6df2df6bffdb6da2cf6bb7cb6dbadb6,
                0xba6db7fe2df69b6cbedbadbe9b6db6da2cbf9f6cb6fb2fb69e6db6da3db69bec
              ]))

/-- The packed integer data used for split prime 26 depth 64 d 3 d 247 all mask doubled. -/
def splitPrime26Depth64D3D247AllMaskDoubled : ℕ :=
  (packedWordAppend 47424
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskDoubledChunk0
      splitPrime26Depth64D3D247AllMaskDoubledChunk1)
    (packedWordAppend 23712 splitPrime26Depth64D3D247AllMaskDoubledChunk2
      splitPrime26Depth64D3D247AllMaskDoubledChunk3))
/-- The packed integer data used for split prime 26 depth 64 d 3 d 247 all mask required. -/
def splitPrime26Depth64D3D247AllMaskRequired : ℕ :=
  (packedWordAppend 23712
    (packedWordAppend 11856
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])))
    (packedWordAppend 11856
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))
      (packedWordAppend 5928
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ])
        (packedWordAppend 2964
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]
          freelyPackedNat%[
              0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
              11 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
            ]))))

/-- The packed integer data used for split prime 26 depth 64 d 3 d 247 all mask test. -/
def splitPrime26Depth64D3D247AllMaskTest (j : Fin 94848) : Bool :=
  (splitPrime26Depth64D3D247AllMaskDoubled.testBit j.val ==
      splitPrime26Depth64D3D247AllMaskGood (j.val : ℤ)) &&
    (splitPrime26Depth64D3D247AllMaskRequired.testBit (j.val % 47424) ==
      splitPrime26Depth64D3D247AllMaskGuard (j.val % 47424))

theorem splitPrime26Depth64D3D247AllMaskGuard_of_squarefree (r : Fin 47424)
    (hs : Squarefree (Nat.gcd r.val 47424)) :
    splitPrime26Depth64D3D247AllMaskGuard r.val = true :=
  decide_eq_true
    (fun h ↦
      Nat.squarefree_iff_prime_squarefree.mp hs 2 (by decide)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)))

theorem splitPrime26Depth64D3D247AllMaskPeriod (x y : ℤ) (h : x % 47424 = y % 47424) :
    splitPrime26Depth64D3D247AllMaskGood x = splitPrime26Depth64D3D247AllMaskGood y :=
  splitPrime26Depth64D3D247.intGood_congr x y h

end Freely290
