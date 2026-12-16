/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- Certificate assembly proofs were split into smaller lemmas.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.LeafSound
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c100
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c101
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c102
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c103
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c104
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c105
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c106
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c200
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c201
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c202
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c203
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c204
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c205
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c300
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c301
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c302
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c303
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c304
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c305
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M6c306

/-!
# Pair certificate glue: Stage B cell 6 (`QStab.Sec9.cell 6`)

The upstream generator was `scratch/cb1b/gen.py`. The theorems `good_M6c1`, `good_M6c2` and
`good_M6c3` establish positivity on the three root boxes. Private lemmas assemble the kernel-
checked subtrees using `checkTree_sound` and `good_of_halves`.
-/

@[expose] public section

namespace QStab.Cert.Pair

private theorem subtree_M6c1_0016_0073 :
    Good (evB1 (cqB 6)) (((rootB12 6).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c1_0016)
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0017)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0018)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0019)
                (subtreeSound _ _ Data.M6c1_0020))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0021)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0022)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0023)
                (subtreeSound _ _ Data.M6c1_0024)))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0025)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0026)
                (subtreeSound _ _ Data.M6c1_0027))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0028)
                (subtreeSound _ _ Data.M6c1_0029))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0030)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0031)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0032)
                  (subtreeSound _ _ Data.M6c1_0033)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0034)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0035)
                  (subtreeSound _ _ Data.M6c1_0036))))))))
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c1_0037)
        (good_of_halves (a := 0) rfl
          (subtreeSound _ _ Data.M6c1_0038)
          (subtreeSound _ _ Data.M6c1_0039)))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0040)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0041)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0042)
                  (subtreeSound _ _ Data.M6c1_0043)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0044)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0045)
                  (subtreeSound _ _ Data.M6c1_0046)))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0047)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0048)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0049)
                  (subtreeSound _ _ Data.M6c1_0050)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0051)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0052)
                  (good_of_halves (a := 1) rfl
                    (subtreeSound _ _ Data.M6c1_0053)
                    (subtreeSound _ _ Data.M6c1_0054)))))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0055)
              (subtreeSound _ _ Data.M6c1_0056))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0057)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0058)
                  (good_of_halves (a := 1) rfl
                    (subtreeSound _ _ Data.M6c1_0059)
                    (subtreeSound _ _ Data.M6c1_0060))))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0061)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0062)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c1_0063)
                    (subtreeSound _ _ Data.M6c1_0064))))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0065)
              (subtreeSound _ _ Data.M6c1_0066))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0067)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c1_0068)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c1_0069)
                    (subtreeSound _ _ Data.M6c1_0070))))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0071)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0072)
                  (subtreeSound _ _ Data.M6c1_0073))))))))

private theorem subtree_M6c1_0000_0073 :
    Good (evB1 (cqB 6)) ((rootB12 6).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c1_0000)
        (good_of_halves (a := 0) rfl
          (subtreeSound _ _ Data.M6c1_0001)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0002)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0003)
              (subtreeSound _ _ Data.M6c1_0004)))))
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c1_0005)
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0006)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0007)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0008)
                (subtreeSound _ _ Data.M6c1_0009))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0010)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0011)
                (subtreeSound _ _ Data.M6c1_0012))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0013)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0014)
                  (subtreeSound _ _ Data.M6c1_0015))))))))
    subtree_M6c1_0016_0073

private theorem subtree_M6c1_0077_0127 :
    Good (evB1 (cqB 6)) (((((rootB12 6).upper 0).lower 0).lower 0).upper 1) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0077)
          (subtreeSound _ _ Data.M6c1_0078))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0079)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0080)
                (subtreeSound _ _ Data.M6c1_0081))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0082)
                (subtreeSound _ _ Data.M6c1_0083))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0084)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0085)
                (subtreeSound _ _ Data.M6c1_0086))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0087)
                (subtreeSound _ _ Data.M6c1_0088))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0089)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0090)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0091)
                (subtreeSound _ _ Data.M6c1_0092))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0093)
                (subtreeSound _ _ Data.M6c1_0094)))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0095)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0096)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0097)
                (subtreeSound _ _ Data.M6c1_0098))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0099)
                (subtreeSound _ _ Data.M6c1_0100)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0101)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0102)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0103)
                (subtreeSound _ _ Data.M6c1_0104))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0105)
                (subtreeSound _ _ Data.M6c1_0106)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0107)
            (subtreeSound _ _ Data.M6c1_0108))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0109)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0110)
                (subtreeSound _ _ Data.M6c1_0111))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0112)
                (subtreeSound _ _ Data.M6c1_0113))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0114)
            (subtreeSound _ _ Data.M6c1_0115))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0116)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0117)
                (subtreeSound _ _ Data.M6c1_0118))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0119)
                (subtreeSound _ _ Data.M6c1_0120)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0121)
            (subtreeSound _ _ Data.M6c1_0122))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0123)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0124)
                (subtreeSound _ _ Data.M6c1_0125))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0126)
                (subtreeSound _ _ Data.M6c1_0127)))))))

private theorem subtree_M6c1_0074_0127 :
    Good (evB1 (cqB 6)) ((((rootB12 6).upper 0).lower 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c1_0074)
      (good_of_halves (a := 0) rfl
        (subtreeSound _ _ Data.M6c1_0075)
        (subtreeSound _ _ Data.M6c1_0076)))
    subtree_M6c1_0077_0127

private theorem subtree_M6c1_0165_0203 :
    Good (evB1 (cqB 6)) ((((((rootB12 6).upper 0).lower 0).upper 0).upper 1).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0165)
          (subtreeSound _ _ Data.M6c1_0166))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0167)
            (subtreeSound _ _ Data.M6c1_0168))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0169)
              (subtreeSound _ _ Data.M6c1_0170))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0171)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0172)
                (subtreeSound _ _ Data.M6c1_0173))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0174)
          (subtreeSound _ _ Data.M6c1_0175))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0176)
            (subtreeSound _ _ Data.M6c1_0177))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0178)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0179)
                (subtreeSound _ _ Data.M6c1_0180)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0181)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0182)
                (subtreeSound _ _ Data.M6c1_0183)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0184)
          (subtreeSound _ _ Data.M6c1_0185))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0186)
            (subtreeSound _ _ Data.M6c1_0187))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0188)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0189)
                (subtreeSound _ _ Data.M6c1_0190)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0191)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0192)
                (subtreeSound _ _ Data.M6c1_0193))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0194)
          (subtreeSound _ _ Data.M6c1_0195))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0196)
            (subtreeSound _ _ Data.M6c1_0197))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0198)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0199)
                (subtreeSound _ _ Data.M6c1_0200)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0201)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0202)
                (subtreeSound _ _ Data.M6c1_0203)))))))

private theorem subtree_M6c1_0134_0203 :
    Good (evB1 (cqB 6)) (((((rootB12 6).upper 0).lower 0).upper 0).upper 1) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0134)
            (subtreeSound _ _ Data.M6c1_0135))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0136)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0137)
                (subtreeSound _ _ Data.M6c1_0138))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0139)
                (subtreeSound _ _ Data.M6c1_0140)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0141)
            (subtreeSound _ _ Data.M6c1_0142))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0143)
              (subtreeSound _ _ Data.M6c1_0144))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0145)
                (subtreeSound _ _ Data.M6c1_0146))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0147)
                (subtreeSound _ _ Data.M6c1_0148))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0149)
            (subtreeSound _ _ Data.M6c1_0150))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0151)
              (subtreeSound _ _ Data.M6c1_0152))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0153)
                (subtreeSound _ _ Data.M6c1_0154))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0155)
                (subtreeSound _ _ Data.M6c1_0156)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0157)
            (subtreeSound _ _ Data.M6c1_0158))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0159)
              (subtreeSound _ _ Data.M6c1_0160))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0161)
                (subtreeSound _ _ Data.M6c1_0162))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0163)
                (subtreeSound _ _ Data.M6c1_0164)))))))
    subtree_M6c1_0165_0203

private theorem subtree_M6c1_0128_0203 :
    Good (evB1 (cqB 6)) ((((rootB12 6).upper 0).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c1_0128)
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0129)
          (subtreeSound _ _ Data.M6c1_0130))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0131)
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c1_0132)
            (subtreeSound _ _ Data.M6c1_0133)))))
    subtree_M6c1_0134_0203

private theorem subtree_M6c1_0074_0203 :
    Good (evB1 (cqB 6)) (((rootB12 6).upper 0).lower 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0074_0127
    subtree_M6c1_0128_0203

private theorem subtree_M6c1_0215_0258 :
    Good (evB1 (cqB 6)) ((((((rootB12 6).upper 0).upper 0).lower 0).upper 1).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0215)
          (subtreeSound _ _ Data.M6c1_0216))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0217)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0218)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0219)
                (subtreeSound _ _ Data.M6c1_0220))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0221)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0222)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0223)
                (subtreeSound _ _ Data.M6c1_0224))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0225)
            (subtreeSound _ _ Data.M6c1_0226))
          (subtreeSound _ _ Data.M6c1_0227))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0228)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0229)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0230)
                (subtreeSound _ _ Data.M6c1_0231))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0232)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0233)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0234)
                (subtreeSound _ _ Data.M6c1_0235)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c1_0236)
            (subtreeSound _ _ Data.M6c1_0237))
          (subtreeSound _ _ Data.M6c1_0238))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0239)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0240)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0241)
                (subtreeSound _ _ Data.M6c1_0242))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0243)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0244)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0245)
                (subtreeSound _ _ Data.M6c1_0246))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c1_0247)
            (subtreeSound _ _ Data.M6c1_0248))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0249)
            (subtreeSound _ _ Data.M6c1_0250)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0251)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0252)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0253)
                (subtreeSound _ _ Data.M6c1_0254))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0255)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0256)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0257)
                (subtreeSound _ _ Data.M6c1_0258)))))))

private theorem subtree_M6c1_0259_0307 :
    Good (evB1 (cqB 6)) ((((((rootB12 6).upper 0).upper 0).lower 0).upper 1).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0259)
            (subtreeSound _ _ Data.M6c1_0260))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0261)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0262)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0263)
                (subtreeSound _ _ Data.M6c1_0264)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0265)
            (subtreeSound _ _ Data.M6c1_0266))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0267)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0268)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0269)
                (subtreeSound _ _ Data.M6c1_0270))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0271)
            (subtreeSound _ _ Data.M6c1_0272))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0273)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0274)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0275)
                (subtreeSound _ _ Data.M6c1_0276)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0277)
            (subtreeSound _ _ Data.M6c1_0278))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0279)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0280)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0281)
                (subtreeSound _ _ Data.M6c1_0282)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0283)
            (subtreeSound _ _ Data.M6c1_0284))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0285)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0286)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0287)
                (subtreeSound _ _ Data.M6c1_0288)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0289)
            (subtreeSound _ _ Data.M6c1_0290))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0291)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0292)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0293)
                (subtreeSound _ _ Data.M6c1_0294))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0295)
            (subtreeSound _ _ Data.M6c1_0296))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0297)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0298)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0299)
                (subtreeSound _ _ Data.M6c1_0300)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0301)
            (subtreeSound _ _ Data.M6c1_0302))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0303)
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0304)
                (subtreeSound _ _ Data.M6c1_0305))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0306)
                (subtreeSound _ _ Data.M6c1_0307)))))))

private theorem subtree_M6c1_0215_0307 :
    Good (evB1 (cqB 6)) (((((rootB12 6).upper 0).upper 0).lower 0).upper 1) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0215_0258
    subtree_M6c1_0259_0307

private theorem subtree_M6c1_0204_0307 :
    Good (evB1 (cqB 6)) ((((rootB12 6).upper 0).upper 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c1_0204)
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c1_0205)
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c1_0206)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0207)
              (subtreeSound _ _ Data.M6c1_0208))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0209)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0210)
              (subtreeSound _ _ Data.M6c1_0211)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0212)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0213)
              (subtreeSound _ _ Data.M6c1_0214))))))
    subtree_M6c1_0215_0307

private theorem subtree_M6c1_0332_0393 :
    Good (evB1 (cqB 6)) ((((((rootB12 6).upper 0).upper 0).upper 0).upper 1).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0332)
            (subtreeSound _ _ Data.M6c1_0333))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0334)
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0335)
                (subtreeSound _ _ Data.M6c1_0336))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0337)
                (subtreeSound _ _ Data.M6c1_0338)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0339)
            (subtreeSound _ _ Data.M6c1_0340))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0341)
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0342)
                (subtreeSound _ _ Data.M6c1_0343))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0344)
                (subtreeSound _ _ Data.M6c1_0345))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0346)
            (subtreeSound _ _ Data.M6c1_0347))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0348)
              (subtreeSound _ _ Data.M6c1_0349))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0350)
                (subtreeSound _ _ Data.M6c1_0351))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0352)
                (subtreeSound _ _ Data.M6c1_0353)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0354)
            (subtreeSound _ _ Data.M6c1_0355))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0356)
              (subtreeSound _ _ Data.M6c1_0357))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0358)
                (subtreeSound _ _ Data.M6c1_0359))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0360)
                (subtreeSound _ _ Data.M6c1_0361)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0362)
            (subtreeSound _ _ Data.M6c1_0363))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0364)
              (subtreeSound _ _ Data.M6c1_0365))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0366)
                (subtreeSound _ _ Data.M6c1_0367))
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0368)
                (subtreeSound _ _ Data.M6c1_0369)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0370)
            (subtreeSound _ _ Data.M6c1_0371))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0372)
              (subtreeSound _ _ Data.M6c1_0373))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0374)
                (subtreeSound _ _ Data.M6c1_0375))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0376)
                (subtreeSound _ _ Data.M6c1_0377))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0378)
            (subtreeSound _ _ Data.M6c1_0379))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0380)
              (subtreeSound _ _ Data.M6c1_0381))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0382)
                (subtreeSound _ _ Data.M6c1_0383))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0384)
                (subtreeSound _ _ Data.M6c1_0385)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0386)
            (subtreeSound _ _ Data.M6c1_0387))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0388)
              (subtreeSound _ _ Data.M6c1_0389))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0390)
                (subtreeSound _ _ Data.M6c1_0391))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0392)
                (subtreeSound _ _ Data.M6c1_0393)))))))

private theorem subtree_M6c1_0394_0461 :
    Good (evB1 (cqB 6)) ((((((rootB12 6).upper 0).upper 0).upper 0).upper 1).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0394)
            (subtreeSound _ _ Data.M6c1_0395))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0396)
              (subtreeSound _ _ Data.M6c1_0397))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0398)
                (subtreeSound _ _ Data.M6c1_0399))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0400)
                (subtreeSound _ _ Data.M6c1_0401)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0402)
            (subtreeSound _ _ Data.M6c1_0403))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0404)
              (subtreeSound _ _ Data.M6c1_0405))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0406)
                (subtreeSound _ _ Data.M6c1_0407))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0408)
                (subtreeSound _ _ Data.M6c1_0409))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0410)
            (subtreeSound _ _ Data.M6c1_0411))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0412)
              (subtreeSound _ _ Data.M6c1_0413))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0414)
                (subtreeSound _ _ Data.M6c1_0415))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0416)
                (subtreeSound _ _ Data.M6c1_0417)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0418)
            (subtreeSound _ _ Data.M6c1_0419))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0420)
              (subtreeSound _ _ Data.M6c1_0421))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0422)
                (subtreeSound _ _ Data.M6c1_0423))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0424)
                (subtreeSound _ _ Data.M6c1_0425)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0426)
            (subtreeSound _ _ Data.M6c1_0427))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0428)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0429)
                (subtreeSound _ _ Data.M6c1_0430)))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0431)
                (subtreeSound _ _ Data.M6c1_0432))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0433)
                (subtreeSound _ _ Data.M6c1_0434)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0435)
            (subtreeSound _ _ Data.M6c1_0436))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0437)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0438)
                (subtreeSound _ _ Data.M6c1_0439)))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0440)
                (subtreeSound _ _ Data.M6c1_0441))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0442)
                (subtreeSound _ _ Data.M6c1_0443))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0444)
            (subtreeSound _ _ Data.M6c1_0445))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0446)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0447)
                (subtreeSound _ _ Data.M6c1_0448)))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0449)
                (subtreeSound _ _ Data.M6c1_0450))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0451)
                (subtreeSound _ _ Data.M6c1_0452)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0453)
            (subtreeSound _ _ Data.M6c1_0454))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c1_0455)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0456)
                (subtreeSound _ _ Data.M6c1_0457)))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c1_0458)
                (subtreeSound _ _ Data.M6c1_0459))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0460)
                (subtreeSound _ _ Data.M6c1_0461)))))))

private theorem subtree_M6c1_0332_0461 :
    Good (evB1 (cqB 6)) (((((rootB12 6).upper 0).upper 0).upper 0).upper 1) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0332_0393
    subtree_M6c1_0394_0461

private theorem subtree_M6c1_0308_0461 :
    Good (evB1 (cqB 6)) ((((rootB12 6).upper 0).upper 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB1 (cqB 6))
  exact good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c1_0308)
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0309)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c1_0310)
              (subtreeSound _ _ Data.M6c1_0311)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0312)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0313)
                (subtreeSound _ _ Data.M6c1_0314))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0315)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0316)
                  (subtreeSound _ _ Data.M6c1_0317))))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0318)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0319)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0320)
                  (subtreeSound _ _ Data.M6c1_0321)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0322)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0323)
                  (subtreeSound _ _ Data.M6c1_0324)))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c1_0325)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0326)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0327)
                  (subtreeSound _ _ Data.M6c1_0328)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c1_0329)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c1_0330)
                  (subtreeSound _ _ Data.M6c1_0331))))))))
    subtree_M6c1_0332_0461

private theorem subtree_M6c1_0204_0461 :
    Good (evB1 (cqB 6)) (((rootB12 6).upper 0).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0204_0307
    subtree_M6c1_0308_0461

private theorem subtree_M6c1_0074_0461 :
    Good (evB1 (cqB 6)) ((rootB12 6).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0074_0203
    subtree_M6c1_0204_0461

theorem good_M6c1 :
    Good (evB1 (cqB 6)) (rootB12 6) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c1_0000_0073
    subtree_M6c1_0074_0461

private theorem subtree_M6c2_0031_0096 :
    Good (evB2 (cqB 6)) (((rootB12 6).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0031)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0032)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0033)
                (subtreeSound _ _ Data.M6c2_0034))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0035)
                (subtreeSound _ _ Data.M6c2_0036)))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0037)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0038)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0039)
                (subtreeSound _ _ Data.M6c2_0040))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0041)
                (subtreeSound _ _ Data.M6c2_0042))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0043)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0044)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0045)
                (subtreeSound _ _ Data.M6c2_0046))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0047)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0048)
                  (subtreeSound _ _ Data.M6c2_0049))))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0050)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0051)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0052)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0053)
                  (subtreeSound _ _ Data.M6c2_0054))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0055)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0056)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0057)
                  (subtreeSound _ _ Data.M6c2_0058))))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0059)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0060)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0061)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0062)
                  (subtreeSound _ _ Data.M6c2_0063))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0064)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0065)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0066)
                  (subtreeSound _ _ Data.M6c2_0067))))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0068)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0069)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0070)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0071)
                  (subtreeSound _ _ Data.M6c2_0072))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0073)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0074)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0075)
                  (subtreeSound _ _ Data.M6c2_0076)))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0077)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0078)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0079)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0080)
                  (subtreeSound _ _ Data.M6c2_0081))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0082)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0083)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0084)
                  (subtreeSound _ _ Data.M6c2_0085))))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0086)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0087)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0088)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0089)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0090)
                    (subtreeSound _ _ Data.M6c2_0091)))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0092)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0093)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0094)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0095)
                    (subtreeSound _ _ Data.M6c2_0096)))))))))

private theorem subtree_M6c2_0000_0096 :
    Good (evB2 (cqB 6)) ((rootB12 6).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0000)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0001)
              (subtreeSound _ _ Data.M6c2_0002)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0003)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0004)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0005)
                (subtreeSound _ _ Data.M6c2_0006)))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0007)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0008)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0009)
                (subtreeSound _ _ Data.M6c2_0010))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0011)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0012)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0013)
                (subtreeSound _ _ Data.M6c2_0014))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0015)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0016)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0017)
                (subtreeSound _ _ Data.M6c2_0018))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0019)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0020)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0021)
                (subtreeSound _ _ Data.M6c2_0022)))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0023)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0024)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0025)
                (subtreeSound _ _ Data.M6c2_0026))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0027)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0028)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0029)
                (subtreeSound _ _ Data.M6c2_0030)))))))
    subtree_M6c2_0031_0096

private theorem subtree_M6c2_0097_0142 :
    Good (evB2 (cqB 6)) ((((rootB12 6).upper 0).lower 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0097)
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0098)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0099)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0100)
                (subtreeSound _ _ Data.M6c2_0101))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0102)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0103)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0104)
                (subtreeSound _ _ Data.M6c2_0105))))))
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0106)
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0107)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0108)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0109)
                  (subtreeSound _ _ Data.M6c2_0110))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0111)
                  (subtreeSound _ _ Data.M6c2_0112)))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0113)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0114)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0115)
                  (subtreeSound _ _ Data.M6c2_0116))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0117)
                  (subtreeSound _ _ Data.M6c2_0118))))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0119)
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0120)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0121)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0122)
                  (subtreeSound _ _ Data.M6c2_0123))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0124)
                  (subtreeSound _ _ Data.M6c2_0125))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0126)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0127)
                  (subtreeSound _ _ Data.M6c2_0128))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0129)
                  (subtreeSound _ _ Data.M6c2_0130)))))))
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0131)
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0132)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0133)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0134)
                  (subtreeSound _ _ Data.M6c2_0135))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0136)
                  (subtreeSound _ _ Data.M6c2_0137))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0138)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0139)
                  (subtreeSound _ _ Data.M6c2_0140))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0141)
                  (subtreeSound _ _ Data.M6c2_0142))))))))

private theorem subtree_M6c2_0143_0197 :
    Good (evB2 (cqB 6)) ((((rootB12 6).upper 0).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0143)
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0144)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0145)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0146)
                  (subtreeSound _ _ Data.M6c2_0147))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0148)
                  (subtreeSound _ _ Data.M6c2_0149))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0150)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0151)
                  (subtreeSound _ _ Data.M6c2_0152))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0153)
                  (subtreeSound _ _ Data.M6c2_0154)))))))
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0155)
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0156)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0157)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0158)
                  (subtreeSound _ _ Data.M6c2_0159))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0160)
                  (subtreeSound _ _ Data.M6c2_0161))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0162)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0163)
                  (subtreeSound _ _ Data.M6c2_0164))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0165)
                  (subtreeSound _ _ Data.M6c2_0166))))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0167)
          (subtreeSound _ _ Data.M6c2_0168))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0169)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0170)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0171)
                  (subtreeSound _ _ Data.M6c2_0172))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0173)
                  (subtreeSound _ _ Data.M6c2_0174))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0175)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0176)
                  (subtreeSound _ _ Data.M6c2_0177))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0178)
                  (good_of_halves (a := 1) rfl
                    (subtreeSound _ _ Data.M6c2_0179)
                    (subtreeSound _ _ Data.M6c2_0180))))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0181)
          (subtreeSound _ _ Data.M6c2_0182))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0183)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0184)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0185)
                  (good_of_halves (a := 1) rfl
                    (subtreeSound _ _ Data.M6c2_0186)
                    (subtreeSound _ _ Data.M6c2_0187)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0188)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0189)
                    (subtreeSound _ _ Data.M6c2_0190)))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0191)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0192)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0193)
                    (subtreeSound _ _ Data.M6c2_0194)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0195)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0196)
                    (subtreeSound _ _ Data.M6c2_0197)))))))))

private theorem subtree_M6c2_0097_0197 :
    Good (evB2 (cqB 6)) (((rootB12 6).upper 0).lower 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c2_0097_0142
    subtree_M6c2_0143_0197

private theorem subtree_M6c2_0234_0273 :
    Good (evB2 (cqB 6)) (((((rootB12 6).upper 0).upper 0).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0234)
        (subtreeSound _ _ Data.M6c2_0235))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0236)
          (subtreeSound _ _ Data.M6c2_0237))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0238)
              (subtreeSound _ _ Data.M6c2_0239))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0240)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0241)
                  (subtreeSound _ _ Data.M6c2_0242)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0243)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0244)
                  (subtreeSound _ _ Data.M6c2_0245)))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0246)
              (subtreeSound _ _ Data.M6c2_0247))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0248)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0249)
                  (subtreeSound _ _ Data.M6c2_0250)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0251)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0252)
                  (subtreeSound _ _ Data.M6c2_0253))))))))
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0254)
        (subtreeSound _ _ Data.M6c2_0255))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0256)
          (subtreeSound _ _ Data.M6c2_0257))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0258)
              (subtreeSound _ _ Data.M6c2_0259))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0260)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0261)
                  (subtreeSound _ _ Data.M6c2_0262)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0263)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0264)
                  (subtreeSound _ _ Data.M6c2_0265)))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0266)
              (subtreeSound _ _ Data.M6c2_0267))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0268)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0269)
                  (subtreeSound _ _ Data.M6c2_0270)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0271)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0272)
                  (subtreeSound _ _ Data.M6c2_0273))))))))

private theorem subtree_M6c2_0198_0273 :
    Good (evB2 (cqB 6)) ((((rootB12 6).upper 0).upper 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0198)
          (subtreeSound _ _ Data.M6c2_0199))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0200)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0201)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0202)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0203)
                    (subtreeSound _ _ Data.M6c2_0204)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0205)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0206)
                    (subtreeSound _ _ Data.M6c2_0207)))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0208)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0209)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0210)
                    (subtreeSound _ _ Data.M6c2_0211)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0212)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0213)
                    (subtreeSound _ _ Data.M6c2_0214))))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0215)
          (subtreeSound _ _ Data.M6c2_0216))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c2_0217)
            (subtreeSound _ _ Data.M6c2_0218))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0219)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0220)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0221)
                    (subtreeSound _ _ Data.M6c2_0222)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0223)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0224)
                    (subtreeSound _ _ Data.M6c2_0225)))))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0226)
                (subtreeSound _ _ Data.M6c2_0227))
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0228)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0229)
                    (subtreeSound _ _ Data.M6c2_0230)))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0231)
                  (good_of_halves (a := 0) rfl
                    (subtreeSound _ _ Data.M6c2_0232)
                    (subtreeSound _ _ Data.M6c2_0233)))))))))
    subtree_M6c2_0234_0273

private theorem subtree_M6c2_0274_0320 :
    Good (evB2 (cqB 6)) (((((rootB12 6).upper 0).upper 0).upper 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0274)
        (subtreeSound _ _ Data.M6c2_0275))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0276)
          (subtreeSound _ _ Data.M6c2_0277))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0278)
              (subtreeSound _ _ Data.M6c2_0279))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0280)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0281)
                  (subtreeSound _ _ Data.M6c2_0282)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0283)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0284)
                  (subtreeSound _ _ Data.M6c2_0285)))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0286)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c2_0287)
                (subtreeSound _ _ Data.M6c2_0288)))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0289)
                  (subtreeSound _ _ Data.M6c2_0290))
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M6c2_0291)
                  (subtreeSound _ _ Data.M6c2_0292)))
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0293)
                  (subtreeSound _ _ Data.M6c2_0294))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0295)
                  (subtreeSound _ _ Data.M6c2_0296))))))))
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0297)
        (subtreeSound _ _ Data.M6c2_0298))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c2_0299)
          (subtreeSound _ _ Data.M6c2_0300))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0301)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0302)
                  (subtreeSound _ _ Data.M6c2_0303))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0304)
                  (subtreeSound _ _ Data.M6c2_0305))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0306)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0307)
                  (subtreeSound _ _ Data.M6c2_0308))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0309)
                  (subtreeSound _ _ Data.M6c2_0310)))))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0311)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0312)
                  (subtreeSound _ _ Data.M6c2_0313))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0314)
                  (subtreeSound _ _ Data.M6c2_0315))))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0316)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0317)
                  (subtreeSound _ _ Data.M6c2_0318))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M6c2_0319)
                  (subtreeSound _ _ Data.M6c2_0320))))))))

private theorem subtree_M6c2_0324_0377 :
    Good (evB2 (cqB 6)) ((((((rootB12 6).upper 0).upper 0).upper 0).upper 0).upper 1) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0324)
        (good_of_halves (a := 0) rfl
          (subtreeSound _ _ Data.M6c2_0325)
          (subtreeSound _ _ Data.M6c2_0326)))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0327)
              (subtreeSound _ _ Data.M6c2_0328))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0329)
                (subtreeSound _ _ Data.M6c2_0330))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0331)
                (subtreeSound _ _ Data.M6c2_0332))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0333)
              (subtreeSound _ _ Data.M6c2_0334))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0335)
                (subtreeSound _ _ Data.M6c2_0336))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0337)
                (subtreeSound _ _ Data.M6c2_0338)))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0339)
              (subtreeSound _ _ Data.M6c2_0340))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0341)
                (subtreeSound _ _ Data.M6c2_0342))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0343)
                (subtreeSound _ _ Data.M6c2_0344))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0345)
              (subtreeSound _ _ Data.M6c2_0346))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0347)
                (subtreeSound _ _ Data.M6c2_0348))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0349)
                (subtreeSound _ _ Data.M6c2_0350)))))))
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c2_0351)
        (good_of_halves (a := 0) rfl
          (subtreeSound _ _ Data.M6c2_0352)
          (subtreeSound _ _ Data.M6c2_0353)))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0354)
              (subtreeSound _ _ Data.M6c2_0355))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0356)
                (subtreeSound _ _ Data.M6c2_0357))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0358)
                (subtreeSound _ _ Data.M6c2_0359))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0360)
              (subtreeSound _ _ Data.M6c2_0361))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0362)
                (subtreeSound _ _ Data.M6c2_0363))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0364)
                (subtreeSound _ _ Data.M6c2_0365)))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0366)
              (subtreeSound _ _ Data.M6c2_0367))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0368)
                (subtreeSound _ _ Data.M6c2_0369))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0370)
                (subtreeSound _ _ Data.M6c2_0371))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c2_0372)
              (subtreeSound _ _ Data.M6c2_0373))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0374)
                (subtreeSound _ _ Data.M6c2_0375))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c2_0376)
                (subtreeSound _ _ Data.M6c2_0377)))))))

private theorem subtree_M6c2_0321_0377 :
    Good (evB2 (cqB 6)) (((((rootB12 6).upper 0).upper 0).upper 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 6))
  exact good_of_halves (a := 1) rfl
    (good_of_halves (a := 1) rfl
      (subtreeSound _ _ Data.M6c2_0321)
      (good_of_halves (a := 0) rfl
        (subtreeSound _ _ Data.M6c2_0322)
        (subtreeSound _ _ Data.M6c2_0323)))
    subtree_M6c2_0324_0377

private theorem subtree_M6c2_0274_0377 :
    Good (evB2 (cqB 6)) ((((rootB12 6).upper 0).upper 0).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c2_0274_0320
    subtree_M6c2_0321_0377

private theorem subtree_M6c2_0198_0377 :
    Good (evB2 (cqB 6)) (((rootB12 6).upper 0).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c2_0198_0273
    subtree_M6c2_0274_0377

private theorem subtree_M6c2_0097_0377 :
    Good (evB2 (cqB 6)) ((rootB12 6).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c2_0097_0197
    subtree_M6c2_0198_0377

theorem good_M6c2 :
    Good (evB2 (cqB 6)) (rootB12 6) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c2_0000_0096
    subtree_M6c2_0097_0377

private theorem subtree_M6c3_0026_0088 :
    Good (evB3 (cqB 6)) (((rootB3 6).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0026)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0027)
              (subtreeSound _ _ Data.M6c3_0028)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0029)
              (subtreeSound _ _ Data.M6c3_0030))
            (subtreeSound _ _ Data.M6c3_0031)))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0032)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0033)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c3_0034)
                (subtreeSound _ _ Data.M6c3_0035))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0036)
              (subtreeSound _ _ Data.M6c3_0037))
            (subtreeSound _ _ Data.M6c3_0038))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0039)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0040)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M6c3_0041)
                (subtreeSound _ _ Data.M6c3_0042))))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0043)
              (subtreeSound _ _ Data.M6c3_0044))
            (subtreeSound _ _ Data.M6c3_0045)))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0046)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0047)
              (subtreeSound _ _ Data.M6c3_0048)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0049)
              (subtreeSound _ _ Data.M6c3_0050))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0051)
              (subtreeSound _ _ Data.M6c3_0052))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0053)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0054)
                (subtreeSound _ _ Data.M6c3_0055))
              (subtreeSound _ _ Data.M6c3_0056)))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0057)
              (subtreeSound _ _ Data.M6c3_0058))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0059)
                (subtreeSound _ _ Data.M6c3_0060))
              (subtreeSound _ _ Data.M6c3_0061))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0062)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0063)
              (subtreeSound _ _ Data.M6c3_0064)))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0065)
                (subtreeSound _ _ Data.M6c3_0066))
              (subtreeSound _ _ Data.M6c3_0067))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0068)
                (subtreeSound _ _ Data.M6c3_0069))
              (subtreeSound _ _ Data.M6c3_0070)))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0071)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0072)
              (subtreeSound _ _ Data.M6c3_0073)))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0074)
                (subtreeSound _ _ Data.M6c3_0075))
              (subtreeSound _ _ Data.M6c3_0076))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0077)
                (subtreeSound _ _ Data.M6c3_0078))
              (subtreeSound _ _ Data.M6c3_0079))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0080)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0081)
              (subtreeSound _ _ Data.M6c3_0082)))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0083)
                (subtreeSound _ _ Data.M6c3_0084))
              (subtreeSound _ _ Data.M6c3_0085))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0086)
                (subtreeSound _ _ Data.M6c3_0087))
              (subtreeSound _ _ Data.M6c3_0088))))))

private theorem subtree_M6c3_0000_0088 :
    Good (evB3 (cqB 6)) ((rootB3 6).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0000)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0001)
              (subtreeSound _ _ Data.M6c3_0002)))
          (subtreeSound _ _ Data.M6c3_0003))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0004)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0005)
              (subtreeSound _ _ Data.M6c3_0006)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0007)
            (subtreeSound _ _ Data.M6c3_0008))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0009)
              (subtreeSound _ _ Data.M6c3_0010))
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0011)
              (subtreeSound _ _ Data.M6c3_0012)))
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c3_0013)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0014)
              (subtreeSound _ _ Data.M6c3_0015))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0016)
              (subtreeSound _ _ Data.M6c3_0017))
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0018)
                (subtreeSound _ _ Data.M6c3_0019))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0020)
                (subtreeSound _ _ Data.M6c3_0021))))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0022)
              (subtreeSound _ _ Data.M6c3_0023))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0024)
              (subtreeSound _ _ Data.M6c3_0025))))))
    subtree_M6c3_0026_0088

private theorem subtree_M6c3_0089_0131 :
    Good (evB3 (cqB 6)) ((((rootB3 6).upper 0).lower 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0089)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0090)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0091)
              (subtreeSound _ _ Data.M6c3_0092))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0093)
              (subtreeSound _ _ Data.M6c3_0094))
            (subtreeSound _ _ Data.M6c3_0095))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0096)
              (subtreeSound _ _ Data.M6c3_0097))
            (subtreeSound _ _ Data.M6c3_0098))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0099)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0100)
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0101)
              (subtreeSound _ _ Data.M6c3_0102))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0103)
              (subtreeSound _ _ Data.M6c3_0104))
            (subtreeSound _ _ Data.M6c3_0105))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0106)
              (subtreeSound _ _ Data.M6c3_0107))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0108)
              (subtreeSound _ _ Data.M6c3_0109))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0110)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0111)
            (subtreeSound _ _ Data.M6c3_0112)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0113)
              (subtreeSound _ _ Data.M6c3_0114))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0115)
              (subtreeSound _ _ Data.M6c3_0116)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0117)
              (subtreeSound _ _ Data.M6c3_0118))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0119)
              (subtreeSound _ _ Data.M6c3_0120)))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0121)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0122)
            (subtreeSound _ _ Data.M6c3_0123)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0124)
              (subtreeSound _ _ Data.M6c3_0125))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0126)
              (subtreeSound _ _ Data.M6c3_0127)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0128)
              (subtreeSound _ _ Data.M6c3_0129))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0130)
              (subtreeSound _ _ Data.M6c3_0131))))))

private theorem subtree_M6c3_0132_0175 :
    Good (evB3 (cqB 6)) ((((rootB3 6).upper 0).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0132)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0133)
            (subtreeSound _ _ Data.M6c3_0134)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0135)
              (subtreeSound _ _ Data.M6c3_0136))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0137)
              (subtreeSound _ _ Data.M6c3_0138)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0139)
              (subtreeSound _ _ Data.M6c3_0140))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0141)
              (subtreeSound _ _ Data.M6c3_0142)))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0143)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0144)
            (subtreeSound _ _ Data.M6c3_0145)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0146)
              (subtreeSound _ _ Data.M6c3_0147))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0148)
              (subtreeSound _ _ Data.M6c3_0149)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0150)
              (subtreeSound _ _ Data.M6c3_0151))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0152)
              (subtreeSound _ _ Data.M6c3_0153))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0154)
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c3_0155)
            (subtreeSound _ _ Data.M6c3_0156)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0157)
              (subtreeSound _ _ Data.M6c3_0158))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0159)
              (subtreeSound _ _ Data.M6c3_0160)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0161)
              (subtreeSound _ _ Data.M6c3_0162))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0163)
              (subtreeSound _ _ Data.M6c3_0164)))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0165)
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c3_0166)
            (subtreeSound _ _ Data.M6c3_0167)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0168)
              (subtreeSound _ _ Data.M6c3_0169))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0170)
              (subtreeSound _ _ Data.M6c3_0171)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0172)
              (subtreeSound _ _ Data.M6c3_0173))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0174)
              (subtreeSound _ _ Data.M6c3_0175))))))

private theorem subtree_M6c3_0089_0175 :
    Good (evB3 (cqB 6)) (((rootB3 6).upper 0).lower 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c3_0089_0131
    subtree_M6c3_0132_0175

private theorem subtree_M6c3_0176_0216 :
    Good (evB3 (cqB 6)) ((((rootB3 6).upper 0).upper 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0176)
          (good_of_halves (a := 0) rfl
            (subtreeSound _ _ Data.M6c3_0177)
            (subtreeSound _ _ Data.M6c3_0178)))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0179)
              (subtreeSound _ _ Data.M6c3_0180))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0181)
              (subtreeSound _ _ Data.M6c3_0182)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0183)
              (subtreeSound _ _ Data.M6c3_0184))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0185)
              (subtreeSound _ _ Data.M6c3_0186)))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0187)
          (subtreeSound _ _ Data.M6c3_0188))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0189)
              (subtreeSound _ _ Data.M6c3_0190))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0191)
              (subtreeSound _ _ Data.M6c3_0192)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0193)
              (subtreeSound _ _ Data.M6c3_0194))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0195)
              (subtreeSound _ _ Data.M6c3_0196))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0197)
          (subtreeSound _ _ Data.M6c3_0198))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0199)
              (subtreeSound _ _ Data.M6c3_0200))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0201)
              (subtreeSound _ _ Data.M6c3_0202)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0203)
              (subtreeSound _ _ Data.M6c3_0204))
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0205)
              (subtreeSound _ _ Data.M6c3_0206)))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0207)
          (subtreeSound _ _ Data.M6c3_0208))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0209)
              (subtreeSound _ _ Data.M6c3_0210))
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0211)
              (subtreeSound _ _ Data.M6c3_0212)))
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0213)
              (subtreeSound _ _ Data.M6c3_0214))
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0215)
              (subtreeSound _ _ Data.M6c3_0216))))))

private theorem subtree_M6c3_0217_0261 :
    Good (evB3 (cqB 6)) ((((rootB3 6).upper 0).upper 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB3 (cqB 6))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0217)
          (subtreeSound _ _ Data.M6c3_0218))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M6c3_0219)
              (subtreeSound _ _ Data.M6c3_0220))
            (good_of_halves (a := 0) rfl
              (subtreeSound _ _ Data.M6c3_0221)
              (subtreeSound _ _ Data.M6c3_0222)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0223)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0224)
                (subtreeSound _ _ Data.M6c3_0225))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0226)
                (subtreeSound _ _ Data.M6c3_0227))))))
      (good_of_halves (a := 1) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M6c3_0228)
          (subtreeSound _ _ Data.M6c3_0229))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0230)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0231)
                (subtreeSound _ _ Data.M6c3_0232))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0233)
                (subtreeSound _ _ Data.M6c3_0234))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0235)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0236)
                (subtreeSound _ _ Data.M6c3_0237))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0238)
                (subtreeSound _ _ Data.M6c3_0239)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c3_0240)
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0241)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0242)
                (subtreeSound _ _ Data.M6c3_0243))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0244)
                (subtreeSound _ _ Data.M6c3_0245))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0246)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0247)
                (subtreeSound _ _ Data.M6c3_0248))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0249)
                (subtreeSound _ _ Data.M6c3_0250))))))
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M6c3_0251)
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0252)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0253)
                (subtreeSound _ _ Data.M6c3_0254))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0255)
                (subtreeSound _ _ Data.M6c3_0256))))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M6c3_0257)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0258)
                (subtreeSound _ _ Data.M6c3_0259))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M6c3_0260)
                (subtreeSound _ _ Data.M6c3_0261)))))))

private theorem subtree_M6c3_0176_0261 :
    Good (evB3 (cqB 6)) (((rootB3 6).upper 0).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c3_0176_0216
    subtree_M6c3_0217_0261

private theorem subtree_M6c3_0089_0261 :
    Good (evB3 (cqB 6)) ((rootB3 6).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c3_0089_0175
    subtree_M6c3_0176_0261

theorem good_M6c3 :
    Good (evB3 (cqB 6)) (rootB3 6) := by
  exact good_of_halves (a := 0) rfl
    subtree_M6c3_0000_0088
    subtree_M6c3_0089_0261

end QStab.Cert.Pair
