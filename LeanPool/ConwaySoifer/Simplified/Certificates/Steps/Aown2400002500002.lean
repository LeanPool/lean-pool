/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

import LeanPool.ConwaySoifer.Certificates.FanCertificate

public import LeanPool.ConwaySoifer.Simplified.Certificates.Checkpoints.Aown240000250000
import LeanPool.ConwaySoifer.Simplified.Certificates.ArithmeticChecks.Aown2400002500002
public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Aown2400002500002

/-!
# Aown 240000 250000 2

Kernel-checked forced assignments and closed-interval exclusions.
-/

/-
Adapted from https://github.com/AnanasClassic/conway-soifer-n3-lean
at b71b1d22b6f7ebb0f0173fc70a66075f44c86ce6 (public release: 11 September 2026).
The original MIT grant is retained below; the Lean Pool adaptation is released under Apache 2.0.

MIT License

Copyright (c) 2026 Vladislav Kuznetsov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

@[expose] public section

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Aown240000250000.model0

-- Generated checkpoints are proposals; all acceptance proofs are checked by the kernel.

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Aown240000250000

theorem excluded16_0 : ExcludedOn (model16.B 0 ++ [step16.q]) 9000000000000 (model16.caps 0)
    (model16.ord 0) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 11) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_0

theorem excluded16_1 : ExcludedOn (model16.B 1 ++ [step16.q]) 9000000000000 (model16.caps 1)
    (model16.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.pair 1 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_1

theorem excluded16_3 : ExcludedOn (model16.B 3 ++ [step16.q]) 9000000000000 (model16.caps 3)
    (model16.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_3

theorem excluded16_4 : ExcludedOn (model16.B 4 ++ [step16.q]) 9000000000000 (model16.caps 4)
    (model16.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_4

theorem excluded16_5 : ExcludedOn (model16.B 5 ++ [step16.q]) 9000000000000 (model16.caps 5)
    (model16.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_5

theorem excluded16_6 : ExcludedOn (model16.B 6 ++ [step16.q]) 9000000000000 (model16.caps 6)
    (model16.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_6

private theorem excluded16_7CheckLeftLeft :
    ExclusionHint.check
      (model16.B 7 ++ [step16.q])
      9000000000000
      (model16.caps 7)
      (model16.ord 7)
      12
      (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4, 0, 2)) (some
      (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))
      (0) (1) (400) = true := by
  certify_fan

private theorem excluded16_7CheckLeftRight :
    ExclusionHint.check
      (model16.B 7 ++ [step16.q])
      9000000000000
      (model16.caps 7)
      (model16.ord 7)
      12
      (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [6840000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4,
      0, 2)) (some (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4,
      1, 2)) (.next ([-6840000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1,
      2)))))))))))))))
      (1) (2) (400) = true := by
  certify_fan

private theorem excluded16_7CheckLeft :
    ExclusionHint.check
      (model16.B 7 ++ [step16.q])
      9000000000000
      (model16.caps 7)
      (model16.ord 7)
      12
      (.split (0) (1) (2) (400) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4, 0, 2)) (some
      (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [6840000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4,
      0, 2)) (some (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4,
      1, 2)) (.next ([-6840000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1,
      2))))))))))))))))
      (0) (1) (200) = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide)
      excluded16_7CheckLeftLeft excluded16_7CheckLeftRight

private theorem excluded16_7CheckRight :
    ExclusionHint.check
      (model16.B 7 ++ [step16.q])
      9000000000000
      (model16.caps 7)
      (model16.ord 7)
      12
      (.witnessedFan (.next ([3270000000000], [4080000000000]) (some (2, 0, 1))
      (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [3570000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0],
      [5190000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4080000000000],
      [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000, 9000000000000],
      [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000,
      -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6840000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-5190000000000,
      9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal
      (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))))
      (1) (2) (200) = true := by
  certify_fan

private theorem excluded16_7Check :
    ExclusionHint.check
      (model16.B 7 ++ [step16.q])
      9000000000000
      (model16.caps 7)
      (model16.ord 7)
      12
      (.split (0) (1) (2) (200) (.split (0) (1) (2) (400) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4, 0, 2)) (some
      (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [6840000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4,
      0, 2)) (some (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4,
      1, 2)) (.next ([-6840000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1,
      2)))))))))))))))) (.witnessedFan (.next ([3270000000000], [4080000000000]) (some (2, 0, 1))
      (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [3570000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0],
      [5190000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4080000000000],
      [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000, 9000000000000],
      [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000,
      -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6840000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-5190000000000,
      9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal
      (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))))))
      0 1 100 = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide)
      excluded16_7CheckLeft excluded16_7CheckRight

theorem excluded16_7 : ExcludedOn (model16.B 7 ++ [step16.q]) 9000000000000 (model16.caps 7)
    (model16.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.split (0) (1) (2) (200) (.split (0) (1) (2) (400) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4, 0, 2)) (some
      (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next
      ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next
      ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4,
      1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2))))))))))))) (.witnessedFan
      (.next ([3270000000000], [4080000000000]) (some (2, 0, 1)) (some (4, 0, 2)) (.next
      ([2160000000000, 9000000000000], [3570000000000, -9000000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000, 9000000000000]) (some (4, 0,
      2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [6840000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0], [5190000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0], [6840000000000, -9000000000000]) (some (4,
      0, 2)) (some (4, 0, 2)) (.next ([-4080000000000], [7350000000000]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-3570000000000, 9000000000000], [5730000000000, 0]) (some (4, 0, 2)) (some (4,
      0, 2)) (.next ([-2160000000000, -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4,
      1, 2)) (.next ([-6840000000000, 9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4,
      1, 2)) (.next ([-5190000000000, 9000000000000], [6840000000000, -9000000000000]) (some (4, 1,
      2)) (some (4, 1, 2)) (.terminal (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1,
      2)))))))))))))))) (.witnessedFan (.next ([3270000000000], [4080000000000]) (some (2, 0, 1))
      (some (4, 0, 2)) (.next ([2160000000000, 9000000000000], [3570000000000, -9000000000000])
      (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1110000000000, -9000000000000], [2160000000000,
      9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([2160000000000, 9000000000000],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([1650000000000, 0],
      [5190000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([0, 0],
      [6840000000000, -9000000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-4080000000000],
      [7350000000000]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-3570000000000, 9000000000000],
      [5730000000000, 0]) (some (4, 0, 2)) (some (4, 0, 2)) (.next ([-2160000000000,
      -9000000000000], [3270000000000]) (some (4, 0, 2)) (some (4, 1, 2)) (.next ([-6840000000000,
      9000000000000], [9000000000000, 0]) (some (4, 1, 2)) (some (4, 1, 2)) (.next ([-5190000000000,
      9000000000000], [6840000000000, -9000000000000]) (some (4, 1, 2)) (some (4, 1, 2)) (.terminal
      (some (0, 1, 2)) (some (0, 1, 2)) (some (0, 1, 2)))))))))))))))) (den := 9000000000000) (fuel
      := 12) (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact excluded16_7Check

theorem excluded16_8 : ExcludedOn (model16.B 8 ++ [step16.q]) 9000000000000 (model16.caps 8)
    (model16.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_8

theorem excluded16_9 : ExcludedOn (model16.B 9 ++ [step16.q]) 9000000000000 (model16.caps 9)
    (model16.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair16_9

theorem checked16 : StepValid model16 9000000000000 step16 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded16_0
    · exact excluded16_1
    · exact (hj rfl).elim
    · exact excluded16_3
    · exact excluded16_4
    · exact excluded16_5
    · exact excluded16_6
    · exact excluded16_7
    · exact excluded16_8
    · exact excluded16_9
theorem next16 : model16.insert step16 = model17 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints16 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded17_0 : ExcludedOn (model17.B 0 ++ [step17.q]) 9000000000000 (model17.caps 0)
    (model17.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness17Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness17Owner0
  certify_fan

theorem excluded17_1 : ExcludedOn (model17.B 1 ++ [step17.q]) 9000000000000 (model17.caps 1)
    (model17.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness17Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness17Owner1
  certify_fan

theorem excluded17_3 : ExcludedOn (model17.B 3 ++ [step17.q]) 9000000000000 (model17.caps 3)
    (model17.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_3

theorem excluded17_4 : ExcludedOn (model17.B 4 ++ [step17.q]) 9000000000000 (model17.caps 4)
    (model17.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_4

theorem excluded17_5 : ExcludedOn (model17.B 5 ++ [step17.q]) 9000000000000 (model17.caps 5)
    (model17.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_5

theorem excluded17_6 : ExcludedOn (model17.B 6 ++ [step17.q]) 9000000000000 (model17.caps 6)
    (model17.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_6

theorem excluded17_7 : ExcludedOn (model17.B 7 ++ [step17.q]) 9000000000000 (model17.caps 7)
    (model17.ord 7) 0 1 100 := by
  refine exclude_checkpoint orientationWitness17Owner7 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness17Owner7
  certify_fan

theorem excluded17_8 : ExcludedOn (model17.B 8 ++ [step17.q]) 9000000000000 (model17.caps 8)
    (model17.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_8

theorem excluded17_9 : ExcludedOn (model17.B 9 ++ [step17.q]) 9000000000000 (model17.caps 9)
    (model17.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair17_9

theorem checked17 : StepValid model17 9000000000000 step17 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded17_0
    · exact excluded17_1
    · exact (hj rfl).elim
    · exact excluded17_3
    · exact excluded17_4
    · exact excluded17_5
    · exact excluded17_6
    · exact excluded17_7
    · exact excluded17_8
    · exact excluded17_9
theorem next17 : model17.insert step17 = model18 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints17 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded18_0 : ExcludedOn (model18.B 0 ++ [step18.q]) 9000000000000 (model18.caps 0)
    (model18.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness18Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness18Owner0
  certify_fan

theorem excluded18_1 : ExcludedOn (model18.B 1 ++ [step18.q]) 9000000000000 (model18.caps 1)
    (model18.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness18Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness18Owner1
  certify_fan

theorem excluded18_3 : ExcludedOn (model18.B 3 ++ [step18.q]) 9000000000000 (model18.caps 3)
    (model18.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_3

theorem excluded18_4 : ExcludedOn (model18.B 4 ++ [step18.q]) 9000000000000 (model18.caps 4)
    (model18.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_4

theorem excluded18_5 : ExcludedOn (model18.B 5 ++ [step18.q]) 9000000000000 (model18.caps 5)
    (model18.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_5

theorem excluded18_6 : ExcludedOn (model18.B 6 ++ [step18.q]) 9000000000000 (model18.caps 6)
    (model18.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_6

theorem excluded18_7 : ExcludedOn (model18.B 7 ++ [step18.q]) 9000000000000 (model18.caps 7)
    (model18.ord 7) 0 1 100 := by
  refine exclude_checkpoint orientationWitness18Owner7 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness18Owner7
  certify_fan

theorem excluded18_8 : ExcludedOn (model18.B 8 ++ [step18.q]) 9000000000000 (model18.caps 8)
    (model18.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_8

theorem excluded18_9 : ExcludedOn (model18.B 9 ++ [step18.q]) 9000000000000 (model18.caps 9)
    (model18.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair18_9

theorem checked18 : StepValid model18 9000000000000 step18 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded18_0
    · exact excluded18_1
    · exact (hj rfl).elim
    · exact excluded18_3
    · exact excluded18_4
    · exact excluded18_5
    · exact excluded18_6
    · exact excluded18_7
    · exact excluded18_8
    · exact excluded18_9
theorem next18 : model18.insert step18 = model19 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints18 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded19_0 : ExcludedOn (model19.B 0 ++ [step19.q]) 9000000000000 (model19.caps 0)
    (model19.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness19Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness19Owner0
  certify_fan

theorem excluded19_1 : ExcludedOn (model19.B 1 ++ [step19.q]) 9000000000000 (model19.caps 1)
    (model19.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness19Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness19Owner1
  certify_fan

theorem excluded19_3 : ExcludedOn (model19.B 3 ++ [step19.q]) 9000000000000 (model19.caps 3)
    (model19.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_3

theorem excluded19_4 : ExcludedOn (model19.B 4 ++ [step19.q]) 9000000000000 (model19.caps 4)
    (model19.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_4

theorem excluded19_5 : ExcludedOn (model19.B 5 ++ [step19.q]) 9000000000000 (model19.caps 5)
    (model19.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_5

theorem excluded19_6 : ExcludedOn (model19.B 6 ++ [step19.q]) 9000000000000 (model19.caps 6)
    (model19.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_6

theorem excluded19_7 : ExcludedOn (model19.B 7 ++ [step19.q]) 9000000000000 (model19.caps 7)
    (model19.ord 7) 0 1 100 := by
  refine exclude_checkpoint orientationWitness19Owner7 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness19Owner7
  certify_fan

theorem excluded19_8 : ExcludedOn (model19.B 8 ++ [step19.q]) 9000000000000 (model19.caps 8)
    (model19.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_8

theorem excluded19_9 : ExcludedOn (model19.B 9 ++ [step19.q]) 9000000000000 (model19.caps 9)
    (model19.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair19_9

theorem checked19 : StepValid model19 9000000000000 step19 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded19_0
    · exact excluded19_1
    · exact (hj rfl).elim
    · exact excluded19_3
    · exact excluded19_4
    · exact excluded19_5
    · exact excluded19_6
    · exact excluded19_7
    · exact excluded19_8
    · exact excluded19_9
theorem next19 : model19.insert step19 = model20 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints19 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded20_0 : ExcludedOn (model20.B 0 ++ [step20.q]) 9000000000000 (model20.caps 0)
    (model20.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness20Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness20Owner0
  certify_fan

theorem excluded20_2 : ExcludedOn (model20.B 2 ++ [step20.q]) 9000000000000 (model20.caps 2)
    (model20.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_2

theorem excluded20_3 : ExcludedOn (model20.B 3 ++ [step20.q]) 9000000000000 (model20.caps 3)
    (model20.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_3

theorem excluded20_4 : ExcludedOn (model20.B 4 ++ [step20.q]) 9000000000000 (model20.caps 4)
    (model20.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_4

theorem excluded20_5 : ExcludedOn (model20.B 5 ++ [step20.q]) 9000000000000 (model20.caps 5)
    (model20.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_5

theorem excluded20_6 : ExcludedOn (model20.B 6 ++ [step20.q]) 9000000000000 (model20.caps 6)
    (model20.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_6

theorem excluded20_7 : ExcludedOn (model20.B 7 ++ [step20.q]) 9000000000000 (model20.caps 7)
    (model20.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_7

theorem excluded20_8 : ExcludedOn (model20.B 8 ++ [step20.q]) 9000000000000 (model20.caps 8)
    (model20.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_8

theorem excluded20_9 : ExcludedOn (model20.B 9 ++ [step20.q]) 9000000000000 (model20.caps 9)
    (model20.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair20_9

theorem checked20 : StepValid model20 9000000000000 step20 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded20_0
    · exact (hj rfl).elim
    · exact excluded20_2
    · exact excluded20_3
    · exact excluded20_4
    · exact excluded20_5
    · exact excluded20_6
    · exact excluded20_7
    · exact excluded20_8
    · exact excluded20_9
theorem next20 : model20.insert step20 = model21 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints20 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded21_0 : ExcludedOn (model21.B 0 ++ [step21.q]) 9000000000000 (model21.caps 0)
    (model21.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness21Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness21Owner0
  certify_fan

theorem excluded21_1 : ExcludedOn (model21.B 1 ++ [step21.q]) 9000000000000 (model21.caps 1)
    (model21.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness21Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness21Owner1
  certify_fan

theorem excluded21_2 : ExcludedOn (model21.B 2 ++ [step21.q]) 9000000000000 (model21.caps 2)
    (model21.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_2

theorem excluded21_3 : ExcludedOn (model21.B 3 ++ [step21.q]) 9000000000000 (model21.caps 3)
    (model21.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_3

theorem excluded21_4 : ExcludedOn (model21.B 4 ++ [step21.q]) 9000000000000 (model21.caps 4)
    (model21.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_4

theorem excluded21_5 : ExcludedOn (model21.B 5 ++ [step21.q]) 9000000000000 (model21.caps 5)
    (model21.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_5

theorem excluded21_7 : ExcludedOn (model21.B 7 ++ [step21.q]) 9000000000000 (model21.caps 7)
    (model21.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_7

theorem excluded21_8 : ExcludedOn (model21.B 8 ++ [step21.q]) 9000000000000 (model21.caps 8)
    (model21.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_8

theorem excluded21_9 : ExcludedOn (model21.B 9 ++ [step21.q]) 9000000000000 (model21.caps 9)
    (model21.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair21_9

theorem checked21 : StepValid model21 9000000000000 step21 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded21_0
    · exact excluded21_1
    · exact excluded21_2
    · exact excluded21_3
    · exact excluded21_4
    · exact excluded21_5
    · exact (hj rfl).elim
    · exact excluded21_7
    · exact excluded21_8
    · exact excluded21_9
theorem next21 : model21.insert step21 = model22 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints21 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded22_0 : ExcludedOn (model22.B 0 ++ [step22.q]) 9000000000000 (model22.caps 0)
    (model22.ord 0) 0 1 100 := by
  refine exclude_checkpoint orientationWitness22Owner0 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness22Owner0
  certify_fan

private theorem excluded22_1CheckLeft :
    ExclusionHint.check
      (model22.B 1 ++ [step22.q])
      9000000000000
      (model22.caps 1)
      (model22.ord 1)
      12
      (.witnessedFan (.next ([1440000000000,
      0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0], [2160000000000,
      9000000000000]) none none (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) none none (.next ([1560000000000], [1815000000000]) (some (3, 4, 3)) (some (3,
      4, 3)) (.next ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) (some (3, 4,
      3)) (some (3, 4, 3)) (.next ([720000000000, 9000000000000], [1815000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000, 9000000000000])
      (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-1815000000000], [3375000000000])
      (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000, 9000000000000], [4815000000000, 0])
      (some (1, 4, 3)) (some (4, 4, 3)) (.next ([-1815000000000], [2535000000000, 9000000000000])
      (some (4, 4, 3)) none (.terminal none none none)))))))))))))))
      (0) (164) (22500) = true := by
  certify_fan

private theorem excluded22_1CheckRight :
    ExclusionHint.check
      (model22.B 1 ++ [step22.q])
      9000000000000
      (model22.caps 1)
      (model22.ord 1)
      12
      (.witnessedFan (.next
      ([1440000000000, 0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2655000000000, -9000000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next ([1560000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([720000000000, 9000000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([1815000000000], [4440000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000,
      9000000000000]) (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000],
      [4320000000000, 18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000,
      9000000000000], [4815000000000, 0]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [3375000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [2535000000000, 9000000000000]) (some (1, 4, 3)) none (.next
      ([-4440000000000], [6255000000000]) none none (.terminal none none none)))))))))))))))))
      (164) (225) (22500) = true := by
  certify_fan

private theorem excluded22_1Check :
    ExclusionHint.check
      (model22.B 1 ++ [step22.q])
      9000000000000
      (model22.caps 1)
      (model22.ord 1)
      12
      (.split (0) (164) (225) (22500) (.witnessedFan (.next ([1440000000000,
      0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0], [2160000000000,
      9000000000000]) none none (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) none none (.next ([1560000000000], [1815000000000]) (some (3, 4, 3)) (some (3,
      4, 3)) (.next ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) (some (3, 4,
      3)) (some (3, 4, 3)) (.next ([720000000000, 9000000000000], [1815000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000, 9000000000000])
      (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-1815000000000], [3375000000000])
      (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000, 9000000000000], [4815000000000, 0])
      (some (1, 4, 3)) (some (4, 4, 3)) (.next ([-1815000000000], [2535000000000, 9000000000000])
      (some (4, 4, 3)) none (.terminal none none none))))))))))))))) (.witnessedFan (.next
      ([1440000000000, 0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2655000000000, -9000000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next ([1560000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([720000000000, 9000000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([1815000000000], [4440000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000,
      9000000000000]) (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000],
      [4320000000000, 18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000,
      9000000000000], [4815000000000, 0]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [3375000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [2535000000000, 9000000000000]) (some (1, 4, 3)) none (.next
      ([-4440000000000], [6255000000000]) none none (.terminal none none none))))))))))))))))))
      0 1 100 = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide)
      excluded22_1CheckLeft excluded22_1CheckRight

theorem excluded22_1 : ExcludedOn (model22.B 1 ++ [step22.q]) 9000000000000 (model22.caps 1)
    (model22.ord 1) 0 1 100 := by
  refine exclude_checkpoint (.split (0) (164) (225) (22500) (.witnessedFan (.next ([1440000000000,
      0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0], [2160000000000,
      9000000000000]) none none (.next ([2160000000000, 9000000000000], [2160000000000,
      9000000000000]) none none (.next ([1560000000000], [1815000000000]) (some (3, 4, 3)) (some (3,
      4, 3)) (.next ([2160000000000, 9000000000000], [2655000000000, -9000000000000]) (some (3, 4,
      3)) (some (3, 4, 3)) (.next ([720000000000, 9000000000000], [1815000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4, 3)) (some (0, 4,
      3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000]) (some (0, 4, 3))
      (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000, 9000000000000])
      (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000], [4320000000000,
      18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-1815000000000], [3375000000000])
      (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000, 9000000000000], [4815000000000, 0])
      (some (1, 4, 3)) (some (4, 4, 3)) (.next ([-1815000000000], [2535000000000, 9000000000000])
      (some (4, 4, 3)) none (.terminal none none none))))))))))))))) (.witnessedFan (.next
      ([1440000000000, 0], [345000000000, 9000000000000]) none none (.next ([3000000000000, 0],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2160000000000, 9000000000000]) none none (.next ([2160000000000, 9000000000000],
      [2655000000000, -9000000000000]) (some (3, 4, 3)) (some (3, 4, 3)) (.next ([1560000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([720000000000, 9000000000000],
      [1815000000000]) (some (0, 4, 3)) (some (0, 4, 3)) (.next ([1815000000000], [4440000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([0], [6975000000000, 9000000000000]) (some (0, 4,
      3)) (some (0, 4, 3)) (.next ([-345000000000, -9000000000000], [1785000000000, 9000000000000])
      (some (0, 4, 3)) (some (0, 4, 3)) (.next ([-2160000000000, -9000000000000], [5160000000000,
      9000000000000]) (some (0, 4, 3)) (some (1, 4, 3)) (.next ([-2160000000000, -9000000000000],
      [4320000000000, 18000000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next ([-2655000000000,
      9000000000000], [4815000000000, 0]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [3375000000000]) (some (1, 4, 3)) (some (1, 4, 3)) (.next
      ([-1815000000000], [2535000000000, 9000000000000]) (some (1, 4, 3)) none (.next
      ([-4440000000000], [6255000000000]) none none (.terminal none none none)))))))))))))))))) (den
      := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1 100
      (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact excluded22_1Check

theorem excluded22_2 : ExcludedOn (model22.B 2 ++ [step22.q]) 9000000000000 (model22.caps 2)
    (model22.ord 2) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 5) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_2

theorem excluded22_3 : ExcludedOn (model22.B 3 ++ [step22.q]) 9000000000000 (model22.caps 3)
    (model22.ord 3) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_3

theorem excluded22_4 : ExcludedOn (model22.B 4 ++ [step22.q]) 9000000000000 (model22.caps 4)
    (model22.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_4

theorem excluded22_5 : ExcludedOn (model22.B 5 ++ [step22.q]) 9000000000000 (model22.caps 5)
    (model22.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_5

theorem excluded22_7 : ExcludedOn (model22.B 7 ++ [step22.q]) 9000000000000 (model22.caps 7)
    (model22.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_7

theorem excluded22_8 : ExcludedOn (model22.B 8 ++ [step22.q]) 9000000000000 (model22.caps 8)
    (model22.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_8

theorem excluded22_9 : ExcludedOn (model22.B 9 ++ [step22.q]) 9000000000000 (model22.caps 9)
    (model22.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair22_9

theorem checked22 : StepValid model22 9000000000000 step22 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact excluded22_0
    · exact excluded22_1
    · exact excluded22_2
    · exact excluded22_3
    · exact excluded22_4
    · exact excluded22_5
    · exact (hj rfl).elim
    · exact excluded22_7
    · exact excluded22_8
    · exact excluded22_9
theorem next22 : model22.insert step22 = model23 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints22 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

theorem excluded23_1 : ExcludedOn (model23.B 1 ++ [step23.q]) 9000000000000 (model23.caps 1)
    (model23.ord 1) 0 1 100 := by
  refine exclude_checkpoint orientationWitness23Owner1 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness23Owner1
  certify_fan

theorem excluded23_2 : ExcludedOn (model23.B 2 ++ [step23.q]) 9000000000000 (model23.caps 2)
    (model23.ord 2) 0 1 100 := by
  refine exclude_checkpoint orientationWitness23Owner2 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness23Owner2
  certify_fan

theorem excluded23_3 : ExcludedOn (model23.B 3 ++ [step23.q]) 9000000000000 (model23.caps 3)
    (model23.ord 3) 0 1 100 := by
  refine exclude_checkpoint orientationWitness23Owner3 (den := 9000000000000) (fuel := 12)
    (by as_aux_lemma => decide) 0 1 100 (by as_aux_lemma => decide) ?_
  delta orientationWitness23Owner3
  certify_fan

theorem excluded23_4 : ExcludedOn (model23.B 4 ++ [step23.q]) 9000000000000 (model23.caps 4)
    (model23.ord 4) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_4

theorem excluded23_5 : ExcludedOn (model23.B 5 ++ [step23.q]) 9000000000000 (model23.caps 5)
    (model23.ord 5) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_5

theorem excluded23_6 : ExcludedOn (model23.B 6 ++ [step23.q]) 9000000000000 (model23.caps 6)
    (model23.ord 6) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_6

theorem excluded23_7 : ExcludedOn (model23.B 7 ++ [step23.q]) 9000000000000 (model23.caps 7)
    (model23.ord 7) 0 1 100 := by
  refine exclude_checkpoint (.pair 2 4) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_7

theorem excluded23_8 : ExcludedOn (model23.B 8 ++ [step23.q]) 9000000000000 (model23.caps 8)
    (model23.ord 8) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_8

theorem excluded23_9 : ExcludedOn (model23.B 9 ++ [step23.q]) 9000000000000 (model23.caps 9)
    (model23.ord 9) 0 1 100 := by
  refine exclude_checkpoint (.pair 0 3) (den := 9000000000000) (fuel := 12)
      (by as_aux_lemma => decide) 0 1
      100 (by as_aux_lemma => decide) ?_
  as_aux_lemma => exact checkedPair23_9

theorem checked23 : StepValid model23 9000000000000 step23 0 1 100 := by
  apply step_checkpoint (fuel := 12)
  · as_aux_lemma => decide
  · as_aux_lemma => decide
  · as_aux_lemma => rfl
  · intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact excluded23_1
    · exact excluded23_2
    · exact excluded23_3
    · exact excluded23_4
    · exact excluded23_5
    · exact excluded23_6
    · exact excluded23_7
    · exact excluded23_8
    · exact excluded23_9
theorem next23 : model23.insert step23 = model24 := by
  apply Model.ext_fields
  · intro j
    fin_cases j <;> (as_aux_lemma => exact checkedPoints23 _)
  all_goals intro j; fin_cases j <;> (as_aux_lemma => rfl)

end Aown240000250000
end ConwaySoifer.Simplified.Certificates
