/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Sieve.Assemble00
public import LeanPool.Collatz.Certificate.Sieve.Assemble01
public import LeanPool.Collatz.Certificate.Sieve.Assemble02
public import LeanPool.Collatz.Certificate.Sieve.Assemble03
public import LeanPool.Collatz.Certificate.Sieve.Assemble04
public import LeanPool.Collatz.Certificate.Sieve.Assemble05
public import LeanPool.Collatz.Certificate.Sieve.Assemble06
public import LeanPool.Collatz.Certificate.Sieve.Assemble07
public import LeanPool.Collatz.Certificate.Sieve.Assemble08
public import LeanPool.Collatz.Certificate.Sieve.Assemble09
public import LeanPool.Collatz.Certificate.Sieve.Assemble10
public import LeanPool.Collatz.Certificate.Sieve.Assemble11
public import LeanPool.Collatz.Certificate.Sieve.Assemble12
public import LeanPool.Collatz.Certificate.Sieve.Assemble13
public import LeanPool.Collatz.Certificate.Sieve.Assemble14
public import LeanPool.Collatz.Certificate.Sieve.Assemble15
public import LeanPool.Collatz.Certificate.Sieve.Assemble16
public import LeanPool.Collatz.Certificate.Sieve.Assemble17
public import LeanPool.Collatz.Certificate.Sieve.Assemble18
public import LeanPool.Collatz.Certificate.Sieve.Assemble19
public import LeanPool.Collatz.Certificate.Sieve.Assemble20
public import LeanPool.Collatz.Certificate.Sieve.Assemble21
public import LeanPool.Collatz.Certificate.Sieve.Assemble22
public import LeanPool.Collatz.Certificate.Sieve.Assemble23
public import LeanPool.Collatz.Certificate.Sieve.Assemble24
public import LeanPool.Collatz.Certificate.Sieve.Assemble25
public import LeanPool.Collatz.Certificate.Sieve.Assemble26
public import LeanPool.Collatz.Certificate.Sieve.Assemble27
public import LeanPool.Collatz.Certificate.Sieve.Assemble28
public import LeanPool.Collatz.Certificate.Sieve.Assemble29
public import LeanPool.Collatz.Certificate.Sieve.Assemble30
public import LeanPool.Collatz.Certificate.Sieve.Assemble31
public import LeanPool.Collatz.Certificate.Sieve.Assemble32
public import LeanPool.Collatz.Certificate.Sieve.Assemble33
public import LeanPool.Collatz.Certificate.Sieve.Assemble34
public import LeanPool.Collatz.Certificate.Sieve.Assemble35
public import LeanPool.Collatz.Certificate.Sieve.Assemble36
public import LeanPool.Collatz.Certificate.Sieve.Assemble37
public import LeanPool.Collatz.Certificate.Sieve.Assemble38
public import LeanPool.Collatz.Certificate.Sieve.Assemble39
public import LeanPool.Collatz.Certificate.Sieve.Assemble40
public import LeanPool.Collatz.Certificate.Sieve.Assemble41
public import LeanPool.Collatz.Certificate.Sieve.Assemble42
public import LeanPool.Collatz.Certificate.Sieve.Assemble43
public import LeanPool.Collatz.Certificate.Sieve.Assemble44
public import LeanPool.Collatz.Certificate.Sieve.Assemble45
public import LeanPool.Collatz.Certificate.Sieve.Assemble46
public import LeanPool.Collatz.Certificate.Sieve.Assemble47
public import LeanPool.Collatz.Certificate.Sieve.Assemble48
public import LeanPool.Collatz.Certificate.Sieve.Assemble49
public import LeanPool.Collatz.Certificate.Sieve.Assemble50
public import LeanPool.Collatz.Certificate.Sieve.Assemble51
public import LeanPool.Collatz.Certificate.Sieve.Assemble52
public import LeanPool.Collatz.Certificate.Sieve.Assemble53
public import LeanPool.Collatz.Certificate.Sieve.Assemble54
public import LeanPool.Collatz.Certificate.Sieve.Assemble55
public import LeanPool.Collatz.Certificate.Sieve.Assemble56
public import LeanPool.Collatz.Certificate.Sieve.Assemble57
public import LeanPool.Collatz.Certificate.Sieve.Assemble58
public import LeanPool.Collatz.Certificate.Sieve.Assemble59
public import LeanPool.Collatz.Certificate.Sieve.Assemble60
public import LeanPool.Collatz.Certificate.Sieve.Assemble61
public import LeanPool.Collatz.Certificate.Sieve.Assemble62
public import LeanPool.Collatz.Certificate.Sieve.Assemble63

/-! # Kernel verification over all initial residues -/

public section

namespace Collatz.Certificate

private theorem range_0_2 : kallFrom (boundedSieve 434 1000 14 10) 0 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_0_16 block_16_32

private theorem range_2_4 : kallFrom (boundedSieve 434 1000 14 10) 32 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_32_48 block_48_64

private theorem range_0_4 : kallFrom (boundedSieve 434 1000 14 10) 0 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_0_2 range_2_4

private theorem range_4_6 : kallFrom (boundedSieve 434 1000 14 10) 64 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_64_80 block_80_96

private theorem range_6_8 : kallFrom (boundedSieve 434 1000 14 10) 96 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_96_112 block_112_128

private theorem range_4_8 : kallFrom (boundedSieve 434 1000 14 10) 64 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_4_6 range_6_8

private theorem range_0_8 : kallFrom (boundedSieve 434 1000 14 10) 0 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_0_4 range_4_8

private theorem range_8_10 : kallFrom (boundedSieve 434 1000 14 10) 128 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_128_144 block_144_160

private theorem range_10_12 : kallFrom (boundedSieve 434 1000 14 10) 160 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_160_176 block_176_192

private theorem range_8_12 : kallFrom (boundedSieve 434 1000 14 10) 128 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_8_10 range_10_12

private theorem range_12_14 : kallFrom (boundedSieve 434 1000 14 10) 192 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_192_208 block_208_224

private theorem range_14_16 : kallFrom (boundedSieve 434 1000 14 10) 224 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_224_240 block_240_256

private theorem range_12_16 : kallFrom (boundedSieve 434 1000 14 10) 192 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_12_14 range_14_16

private theorem range_8_16 : kallFrom (boundedSieve 434 1000 14 10) 128 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_8_12 range_12_16

private theorem range_0_16 : kallFrom (boundedSieve 434 1000 14 10) 0 256 = true :=
  kallFrom_append (l1 := 128) (l2 := 128) range_0_8 range_8_16

private theorem range_16_18 : kallFrom (boundedSieve 434 1000 14 10) 256 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_256_272 block_272_288

private theorem range_18_20 : kallFrom (boundedSieve 434 1000 14 10) 288 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_288_304 block_304_320

private theorem range_16_20 : kallFrom (boundedSieve 434 1000 14 10) 256 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_16_18 range_18_20

private theorem range_20_22 : kallFrom (boundedSieve 434 1000 14 10) 320 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_320_336 block_336_352

private theorem range_22_24 : kallFrom (boundedSieve 434 1000 14 10) 352 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_352_368 block_368_384

private theorem range_20_24 : kallFrom (boundedSieve 434 1000 14 10) 320 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_20_22 range_22_24

private theorem range_16_24 : kallFrom (boundedSieve 434 1000 14 10) 256 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_16_20 range_20_24

private theorem range_24_26 : kallFrom (boundedSieve 434 1000 14 10) 384 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_384_400 block_400_416

private theorem range_26_28 : kallFrom (boundedSieve 434 1000 14 10) 416 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_416_432 block_432_448

private theorem range_24_28 : kallFrom (boundedSieve 434 1000 14 10) 384 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_24_26 range_26_28

private theorem range_28_30 : kallFrom (boundedSieve 434 1000 14 10) 448 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_448_464 block_464_480

private theorem range_30_32 : kallFrom (boundedSieve 434 1000 14 10) 480 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_480_496 block_496_512

private theorem range_28_32 : kallFrom (boundedSieve 434 1000 14 10) 448 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_28_30 range_30_32

private theorem range_24_32 : kallFrom (boundedSieve 434 1000 14 10) 384 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_24_28 range_28_32

private theorem range_16_32 : kallFrom (boundedSieve 434 1000 14 10) 256 256 = true :=
  kallFrom_append (l1 := 128) (l2 := 128) range_16_24 range_24_32

private theorem range_0_32 : kallFrom (boundedSieve 434 1000 14 10) 0 512 = true :=
  kallFrom_append (l1 := 256) (l2 := 256) range_0_16 range_16_32

private theorem range_32_34 : kallFrom (boundedSieve 434 1000 14 10) 512 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_512_528 block_528_544

private theorem range_34_36 : kallFrom (boundedSieve 434 1000 14 10) 544 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_544_560 block_560_576

private theorem range_32_36 : kallFrom (boundedSieve 434 1000 14 10) 512 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_32_34 range_34_36

private theorem range_36_38 : kallFrom (boundedSieve 434 1000 14 10) 576 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_576_592 block_592_608

private theorem range_38_40 : kallFrom (boundedSieve 434 1000 14 10) 608 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_608_624 block_624_640

private theorem range_36_40 : kallFrom (boundedSieve 434 1000 14 10) 576 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_36_38 range_38_40

private theorem range_32_40 : kallFrom (boundedSieve 434 1000 14 10) 512 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_32_36 range_36_40

private theorem range_40_42 : kallFrom (boundedSieve 434 1000 14 10) 640 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_640_656 block_656_672

private theorem range_42_44 : kallFrom (boundedSieve 434 1000 14 10) 672 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_672_688 block_688_704

private theorem range_40_44 : kallFrom (boundedSieve 434 1000 14 10) 640 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_40_42 range_42_44

private theorem range_44_46 : kallFrom (boundedSieve 434 1000 14 10) 704 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_704_720 block_720_736

private theorem range_46_48 : kallFrom (boundedSieve 434 1000 14 10) 736 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_736_752 block_752_768

private theorem range_44_48 : kallFrom (boundedSieve 434 1000 14 10) 704 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_44_46 range_46_48

private theorem range_40_48 : kallFrom (boundedSieve 434 1000 14 10) 640 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_40_44 range_44_48

private theorem range_32_48 : kallFrom (boundedSieve 434 1000 14 10) 512 256 = true :=
  kallFrom_append (l1 := 128) (l2 := 128) range_32_40 range_40_48

private theorem range_48_50 : kallFrom (boundedSieve 434 1000 14 10) 768 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_768_784 block_784_800

private theorem range_50_52 : kallFrom (boundedSieve 434 1000 14 10) 800 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_800_816 block_816_832

private theorem range_48_52 : kallFrom (boundedSieve 434 1000 14 10) 768 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_48_50 range_50_52

private theorem range_52_54 : kallFrom (boundedSieve 434 1000 14 10) 832 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_832_848 block_848_864

private theorem range_54_56 : kallFrom (boundedSieve 434 1000 14 10) 864 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_864_880 block_880_896

private theorem range_52_56 : kallFrom (boundedSieve 434 1000 14 10) 832 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_52_54 range_54_56

private theorem range_48_56 : kallFrom (boundedSieve 434 1000 14 10) 768 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_48_52 range_52_56

private theorem range_56_58 : kallFrom (boundedSieve 434 1000 14 10) 896 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_896_912 block_912_928

private theorem range_58_60 : kallFrom (boundedSieve 434 1000 14 10) 928 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_928_944 block_944_960

private theorem range_56_60 : kallFrom (boundedSieve 434 1000 14 10) 896 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_56_58 range_58_60

private theorem range_60_62 : kallFrom (boundedSieve 434 1000 14 10) 960 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_960_976 block_976_992

private theorem range_62_64 : kallFrom (boundedSieve 434 1000 14 10) 992 32 = true :=
  kallFrom_append (l1 := 16) (l2 := 16) block_992_1008 block_1008_1024

private theorem range_60_64 : kallFrom (boundedSieve 434 1000 14 10) 960 64 = true :=
  kallFrom_append (l1 := 32) (l2 := 32) range_60_62 range_62_64

private theorem range_56_64 : kallFrom (boundedSieve 434 1000 14 10) 896 128 = true :=
  kallFrom_append (l1 := 64) (l2 := 64) range_56_60 range_60_64

private theorem range_48_64 : kallFrom (boundedSieve 434 1000 14 10) 768 256 = true :=
  kallFrom_append (l1 := 128) (l2 := 128) range_48_56 range_56_64

private theorem range_32_64 : kallFrom (boundedSieve 434 1000 14 10) 512 512 = true :=
  kallFrom_append (l1 := 256) (l2 := 256) range_32_48 range_48_64

private theorem range_0_64 : kallFrom (boundedSieve 434 1000 14 10) 0 1024 = true :=
  kallFrom_append (l1 := 512) (l2 := 512) range_0_32 range_32_64

theorem boundedDescentReplay : kallFrom (boundedSieve 434 1000 14 10) 0 1024 = true := range_0_64

end Collatz.Certificate
