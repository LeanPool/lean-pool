/-
Copyright (c) 2026 Vladislav Kuznetsov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Kuznetsov
-/
module

public import LeanPool.ConwaySoifer.Simplified.Certificates.FanData.Sint2000002100006
import LeanPool.ConwaySoifer.Certificates.FanCertificate

/-! Kernel-checked fan certificates for Sint2000002100006Part6. -/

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

public section

prepare_fan_cache ConwaySoifer.Simplified.Certificates.Sint200000210000.model0

namespace ConwaySoifer.Simplified.Certificates
open ConwaySoifer.Certificates
namespace Sint200000210000

theorem checkedWitnessForExcluded53_3 :
    ExclusionHint.check
      (model53.B 3 ++ [step53.q])
      9000000000000
      (model53.caps 3)
      (model53.ord 3)
      12
      (.pair 0 5)
      0
      1
      100 = true := by
  decide +kernel

theorem checkedWitnessForExcluded53_4 :
    ExclusionHint.check
      (model53.B 4 ++ [step53.q])
      9000000000000
      (model53.caps 4)
      (model53.ord 4)
      12
      (.pair 0 5)
      0
      1
      100 = true := by
  decide +kernel

theorem checkedWitnessForExcluded53_5 :
    ExclusionHint.check
      (model53.B 5 ++ [step53.q])
      9000000000000
      (model53.caps 5)
      (model53.ord 5)
      12
      (.witnessedFan (.next ([7200000000000, -9000000000000], [75000000000,
      9000000000000]) (some (5, 0, 2)) (some (5, 1, 2)) fan53Owner5Part0))
      0
      1
      100 = true := by
  certify_fan

theorem checkedWitnessForExcluded53_7 :
    ExclusionHint.check
      (model53.B 7 ++ [step53.q])
      9000000000000
      (model53.caps 7)
      (model53.ord 7)
      12
      (.pair 0 3)
      0
      1
      100 = true := by
  decide +kernel

theorem checkedWitnessForExcluded53_8 :
    ExclusionHint.check
      (model53.B 8 ++ [step53.q])
      9000000000000
      (model53.caps 8)
      (model53.ord 8)
      12
      (.pair 0 3)
      0
      1
      100 = true := by
  decide +kernel

theorem checkedWitnessForExcluded53_9 :
    ExclusionHint.check
      (model53.B 9 ++ [step53.q])
      9000000000000
      (model53.caps 9)
      (model53.ord 9)
      12
      (.pair 0 3)
      0
      1
      100 = true := by
  decide +kernel

theorem checkedWitnessForExcluded54_1 :
    ExclusionHint.check
      (model54.B 1 ++ [step54.q])
      9000000000000
      (model54.caps 1)
      (model54.ord 1)
      12
      (.witnessedFan (.next ([3900000000000, 0], [300000000000,
      9000000000000]) none none (.next ([4725000000000], [1875000000000]) (some (5, 2, 3)) (some (5,
      2, 3)) (.next ([3990000000000, 0], [1800000000000, 9000000000000]) (some (5, 2, 3)) (some (5,
      2, 3)) fan54Owner1Part0))))
      0
      1
      100 = true := by
  certify_fan

private theorem checkedFan54Owner2Left :
    ExclusionHint.check (model54.B 2 ++ [step54.q]) 9000000000000
      (model54.caps 2) (model54.ord 2) 12
    (.witnessedFan (.next ([450000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([3825000000000], [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([1800000000000],
      [450000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next ([7200000000000, -9000000000000],
      [1800000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([6750000000000,
      -9000000000000], [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([2925000000000,
      -9000000000000], [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([1875000000000], [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000,
      -9000000000000], [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      0], [1800000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      -9000000000000], [450000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-4200000000000, -9000000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3)))))))))))))))))))))
      0 25 5600 = true := by
  certify_fan

private theorem checkedFan54Owner2Middle :
    ExclusionHint.check (model54.B 2 ++ [step54.q]) 9000000000000
      (model54.caps 2) (model54.ord 2) 12
    (.witnessedFan (.next
      ([3825000000000], [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([450000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next
      ([1800000000000], [450000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([7200000000000,
      -9000000000000], [1800000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([6750000000000, -9000000000000], [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([2925000000000, -9000000000000], [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([1875000000000], [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000,
      -9000000000000], [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      0], [1800000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([0, -9000000000000],
      [450000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-4200000000000, -9000000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3)))))))))))))))))))))
      75 140 16800 = true := by
  certify_fan

private theorem checkedFan54Owner2Right :
    ExclusionHint.check (model54.B 2 ++ [step54.q]) 9000000000000
      (model54.caps 2) (model54.ord 2) 12
    (.witnessedFan (.next ([4275000000000, 0],
      [-75000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([3825000000000],
      [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([450000000000, -9000000000000], [0,
      9000000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next ([1800000000000], [450000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([7200000000000, -9000000000000], [1800000000000,
      9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([6750000000000, -9000000000000],
      [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([2925000000000, -9000000000000],
      [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([1875000000000],
      [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0, 0], [1800000000000,
      9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000, -9000000000000],
      [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([0, -9000000000000],
      [450000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3)))))))))))))))))))))
      140 168 16800 = true := by
  certify_fan

theorem checkedWitnessForExcluded54_2 :
    ExclusionHint.check
      (model54.B 2 ++ [step54.q])
      9000000000000
      (model54.caps 2)
      (model54.ord 2)
      12
      (.split (0) (25) (56) (5600) (.witnessedFan (.next ([450000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next
      ([3825000000000], [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([1800000000000],
      [450000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next ([7200000000000, -9000000000000],
      [1800000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([6750000000000,
      -9000000000000], [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([2925000000000,
      -9000000000000], [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([1875000000000], [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000,
      -9000000000000], [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      0], [1800000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      -9000000000000], [450000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-4200000000000, -9000000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3))))))))))))))))))))) (.split (75) (140) (168) (16800) (.witnessedFan (.next
      ([3825000000000], [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([450000000000,
      -9000000000000], [0, 9000000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next
      ([1800000000000], [450000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([7200000000000,
      -9000000000000], [1800000000000, 9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([6750000000000, -9000000000000], [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([2925000000000, -9000000000000], [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next
      ([1875000000000], [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000,
      -9000000000000], [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0,
      0], [1800000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([0, -9000000000000],
      [450000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-4200000000000, -9000000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3))))))))))))))))))))) (.witnessedFan (.next ([4275000000000, 0],
      [-75000000000, 9000000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([3825000000000],
      [375000000000]) (some (0, 1, 2)) (some (0, 1, 2)) (.next ([450000000000, -9000000000000], [0,
      9000000000000]) (some (0, 1, 2)) (some (0, 4, 2)) (.next ([1800000000000], [450000000000])
      (some (0, 4, 2)) (some (0, 4, 2)) (.next ([7200000000000, -9000000000000], [1800000000000,
      9000000000000]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([6750000000000, -9000000000000],
      [2250000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([2925000000000, -9000000000000],
      [1875000000000, 0]) (some (0, 4, 2)) (some (0, 4, 2)) (.next ([1875000000000],
      [2400000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([0, 0], [1800000000000,
      9000000000000]) (some (0, 2, 2)) (some (0, 2, 2)) (.next ([75000000000, -9000000000000],
      [4200000000000, 9000000000000]) (some (0, 2, 2)) (some (0, 2, 3)) (.next ([-375000000000],
      [4200000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([0, -9000000000000],
      [450000000000]) (some (0, 2, 3)) (some (0, 2, 3)) (.next ([-450000000000], [2250000000000])
      (some (0, 2, 3)) (some (1, 2, 3)) (.next ([-1800000000000, -9000000000000], [9000000000000,
      0]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2250000000000, 0], [9000000000000,
      -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-1875000000000, 0],
      [4800000000000, -9000000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.next ([-2400000000000],
      [4275000000000]) (some (1, 2, 3)) (some (1, 2, 3)) (.terminal (some (1, 2, 3)) (some (1, 2,
      0)) (some (1, 2, 3)))))))))))))))))))))))
      0
      1
      100 = true := by
  as_aux_lemma =>
    exact split_check_of_checks (by decide) (by decide) (by decide) checkedFan54Owner2Left
      (split_check_of_checks (by decide) (by decide) (by decide)
        checkedFan54Owner2Middle checkedFan54Owner2Right)

end Sint200000210000
end ConwaySoifer.Simplified.Certificates
