/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.BoundedSieve

/-! # Bounded descent for selected residue classes -/

public section

namespace Collatz.Certificate

theorem class_16_64703 :
    boundedSieve 434 1000 8 16 64703 = true := by decide +kernel

theorem class_10_192 :
    boundedSieve 434 1000 14 10 192 = true := by decide +kernel

theorem class_10_193 :
    boundedSieve 434 1000 14 10 193 = true := by decide +kernel

theorem class_10_194 :
    boundedSieve 434 1000 14 10 194 = true := by decide +kernel

theorem class_10_195 :
    boundedSieve 434 1000 14 10 195 = true := by decide +kernel

theorem class_10_196 :
    boundedSieve 434 1000 14 10 196 = true := by decide +kernel

theorem class_10_197 :
    boundedSieve 434 1000 14 10 197 = true := by decide +kernel

theorem class_10_198 :
    boundedSieve 434 1000 14 10 198 = true := by decide +kernel

theorem class_10_199 :
    boundedSieve 434 1000 14 10 199 = true := by decide +kernel

theorem class_10_200 :
    boundedSieve 434 1000 14 10 200 = true := by decide +kernel

theorem class_10_201 :
    boundedSieve 434 1000 14 10 201 = true := by decide +kernel

theorem class_10_202 :
    boundedSieve 434 1000 14 10 202 = true := by decide +kernel

theorem class_10_203 :
    boundedSieve 434 1000 14 10 203 = true := by decide +kernel

theorem class_10_204 :
    boundedSieve 434 1000 14 10 204 = true := by decide +kernel

theorem class_10_205 :
    boundedSieve 434 1000 14 10 205 = true := by decide +kernel

theorem class_10_206 :
    boundedSieve 434 1000 14 10 206 = true := by decide +kernel

theorem class_13_207 :
    boundedSieve 434 1000 11 13 207 = true := by decide +kernel

theorem class_17_4303 :
    boundedSieve 434 1000 7 17 4303 = true := by decide +kernel

end Collatz.Certificate
