/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0331

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem singleton_128 : kallFrom (boundedSieve 434 1000 14 10) 128 1 = true :=
  kallFrom_single class_10_128

private theorem singleton_129 : kallFrom (boundedSieve 434 1000 14 10) 129 1 = true :=
  kallFrom_single class_10_129

private theorem range_128_130 : kallFrom (boundedSieve 434 1000 14 10) 128 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_128 singleton_129

private theorem singleton_130 : kallFrom (boundedSieve 434 1000 14 10) 130 1 = true :=
  kallFrom_single class_10_130

private theorem singleton_131 : kallFrom (boundedSieve 434 1000 14 10) 131 1 = true :=
  kallFrom_single class_10_131

private theorem range_130_132 : kallFrom (boundedSieve 434 1000 14 10) 130 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_130 singleton_131

private theorem range_128_132 : kallFrom (boundedSieve 434 1000 14 10) 128 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_128_130 range_130_132

private theorem singleton_132 : kallFrom (boundedSieve 434 1000 14 10) 132 1 = true :=
  kallFrom_single class_10_132

private theorem singleton_133 : kallFrom (boundedSieve 434 1000 14 10) 133 1 = true :=
  kallFrom_single class_10_133

private theorem range_132_134 : kallFrom (boundedSieve 434 1000 14 10) 132 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_132 singleton_133

private theorem singleton_134 : kallFrom (boundedSieve 434 1000 14 10) 134 1 = true :=
  kallFrom_single class_10_134

private theorem singleton_135 : kallFrom (boundedSieve 434 1000 14 10) 135 1 = true :=
  kallFrom_single class_10_135

private theorem range_134_136 : kallFrom (boundedSieve 434 1000 14 10) 134 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_134 singleton_135

private theorem range_132_136 : kallFrom (boundedSieve 434 1000 14 10) 132 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_132_134 range_134_136

private theorem range_128_136 : kallFrom (boundedSieve 434 1000 14 10) 128 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_128_132 range_132_136

private theorem singleton_136 : kallFrom (boundedSieve 434 1000 14 10) 136 1 = true :=
  kallFrom_single class_10_136

private theorem singleton_137 : kallFrom (boundedSieve 434 1000 14 10) 137 1 = true :=
  kallFrom_single class_10_137

private theorem range_136_138 : kallFrom (boundedSieve 434 1000 14 10) 136 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_136 singleton_137

private theorem singleton_138 : kallFrom (boundedSieve 434 1000 14 10) 138 1 = true :=
  kallFrom_single class_10_138

private theorem singleton_139 : kallFrom (boundedSieve 434 1000 14 10) 139 1 = true :=
  kallFrom_single class_10_139

private theorem range_138_140 : kallFrom (boundedSieve 434 1000 14 10) 138 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_138 singleton_139

private theorem range_136_140 : kallFrom (boundedSieve 434 1000 14 10) 136 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_136_138 range_138_140

private theorem singleton_140 : kallFrom (boundedSieve 434 1000 14 10) 140 1 = true :=
  kallFrom_single class_10_140

private theorem singleton_141 : kallFrom (boundedSieve 434 1000 14 10) 141 1 = true :=
  kallFrom_single class_10_141

private theorem range_140_142 : kallFrom (boundedSieve 434 1000 14 10) 140 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_140 singleton_141

private theorem singleton_142 : kallFrom (boundedSieve 434 1000 14 10) 142 1 = true :=
  kallFrom_single class_10_142

private theorem singleton_143 : kallFrom (boundedSieve 434 1000 14 10) 143 1 = true :=
  kallFrom_single class_10_143

private theorem range_142_144 : kallFrom (boundedSieve 434 1000 14 10) 142 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_142 singleton_143

private theorem range_140_144 : kallFrom (boundedSieve 434 1000 14 10) 140 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_140_142 range_142_144

private theorem range_136_144 : kallFrom (boundedSieve 434 1000 14 10) 136 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_136_140 range_140_144

private theorem range_128_144 : kallFrom (boundedSieve 434 1000 14 10) 128 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_128_136 range_136_144

theorem block_128_144 : kallFrom (boundedSieve 434 1000 14 10) 128 16 = true := range_128_144

end Collatz.Certificate
