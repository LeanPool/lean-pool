/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.
-- Certificate assembly proofs were split into smaller lemmas.

module

public import LeanPool.YuHalfStability.QStab.Cert.Pair.LeafSound
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c100
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c101
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c102
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c200
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c201
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c202
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c203
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c300
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c301
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Data.M2c302

/-!
# Pair certificate glue: Stage B cell 2 (`QStab.Sec9.cell 2`)

The upstream generator was `scratch/cb1b/gen.py`. The theorems `good_M2c1`, `good_M2c2` and
`good_M2c3` establish positivity on the three root boxes. Private lemmas assemble the kernel-
checked subtrees using `checkTree_sound` and `good_of_halves`.
-/

@[expose] public section

namespace QStab.Cert.Pair

theorem good_M2c1 : Good (evB1 (cqB 2)) (rootB12 2) := by
  have S := checkTree_sound (param_evB1 (cqB 2))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves
    (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0000) (S _ _ Data.M2c1_0001))
      (good_of_halves
    (a := 1) rfl (S _ _ Data.M2c1_0002) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0003) (S _ _
    Data.M2c1_0004)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0005)
    (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0006) (S _ _ Data.M2c1_0007))) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0008) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0009) (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0010) (S _ _ Data.M2c1_0011)))))) (good_of_halves (a := 0) rfl (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0012) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
      (good_of_halves (a := 1)
    rfl (S _ _ Data.M2c1_0013) (S _ _ Data.M2c1_0014)) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0015) (S
    _ _ Data.M2c1_0016))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0017) (S
    _ _ Data.M2c1_0018)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0019) (good_of_halves (a :=
      1) rfl (S _
    _ Data.M2c1_0020) (S _ _ Data.M2c1_0021)))))) (good_of_halves (a := 1) rfl (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0022) (S _ _ Data.M2c1_0023)) (good_of_halves (a := 0) rfl (good_of_halves (a :=
      0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0024) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0025) (S
    _ _ Data.M2c1_0026))) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0027) (good_of_halves (a :=
      1) rfl (S
    _ _ Data.M2c1_0028) (S _ _ Data.M2c1_0029)))) (good_of_halves (a := 0) rfl (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0030) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0031) (S _ _ Data.M2c1_0032)))
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0033) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0034) (S
    _ _ Data.M2c1_0035)))))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
      (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0036) (good_of_halves (a := 0) rfl (S _ _
    Data.M2c1_0037) (S _ _ Data.M2c1_0038))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0)
      rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0039) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0040) (S
    _ _ Data.M2c1_0041))) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0042) (good_of_halves (a :=
      1) rfl (S
    _ _ Data.M2c1_0043) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0044) (S _ _
      Data.M2c1_0045)))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0046)
      (good_of_halves (a := 0)
    rfl (S _ _ Data.M2c1_0047) (S _ _ Data.M2c1_0048))) (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1)
    rfl (S _ _ Data.M2c1_0049) (S _ _ Data.M2c1_0050)) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c1_0051) (S
    _ _ Data.M2c1_0052)))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0053)
    (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0054) (S _ _ Data.M2c1_0055))) (good_of_halves (a
      := 0) rfl
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M2c1_0056) (S _ _ Data.M2c1_0057)) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0058) (S
      _ _
    Data.M2c1_0059))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0060) (S _ _
    Data.M2c1_0061)) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0062) (S _ _ Data.M2c1_0063))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M2c1_0064) (S _ _ Data.M2c1_0065)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
      rfl (S _ _
    Data.M2c1_0066) (S _ _ Data.M2c1_0067)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0068) (S
      _ _
    Data.M2c1_0069)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0070)
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0071) (S _ _ Data.M2c1_0072))) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0073) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0074) (S _ _
      Data.M2c1_0075))))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M2c1_0076) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0077) (S _ _
    Data.M2c1_0078)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0079) (good_of_halves (a := 0)
      rfl (S _ _
    Data.M2c1_0080) (S _ _ Data.M2c1_0081))))) (good_of_halves (a := 0) rfl (good_of_halves (a :=
      0) rfl
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0082)
      (good_of_halves (a := 1)
    rfl (S _ _ Data.M2c1_0083) (S _ _ Data.M2c1_0084))) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0085)
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0086) (S _ _ Data.M2c1_0087)))) (good_of_halves
      (a := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0088) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0089) (S
    _ _ Data.M2c1_0090))) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0091) (good_of_halves (a :=
      1) rfl (S
    _ _ Data.M2c1_0092) (S _ _ Data.M2c1_0093))))) (good_of_halves (a := 0) rfl (good_of_halves (a
      := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0094) (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0095)
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0096) (S _ _ Data.M2c1_0097)))) (good_of_halves
      (a := 1) rfl
    (S _ _ Data.M2c1_0098) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0099) (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0100) (S _ _ Data.M2c1_0101))))) (good_of_halves (a := 0) rfl (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0102) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0103) (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0104) (S _ _ Data.M2c1_0105)))) (good_of_halves (a := 1) rfl (good_of_halves (a
      := 1) rfl (S
    _ _ Data.M2c1_0106) (S _ _ Data.M2c1_0107)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0108)
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0109) (S _ _ Data.M2c1_0110))))))))
      (good_of_halves (a := 1)
    rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0111) (good_of_halves (a := 0) rfl
      (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0112) (S _ _ Data.M2c1_0113))
      (good_of_halves (a :=
    1) rfl (S _ _ Data.M2c1_0114) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0115) (S _ _
    Data.M2c1_0116)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0117)
    (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0118) (S _ _ Data.M2c1_0119))) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0120) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0121) (S _ _
      Data.M2c1_0122))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
      (good_of_halves (a
    := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0123) (S _ _ Data.M2c1_0124))
      (good_of_halves (a
    := 1) rfl (S _ _ Data.M2c1_0125) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0126) (S _ _
    Data.M2c1_0127)))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0128) (S _ _
    Data.M2c1_0129)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0130) (good_of_halves (a := 0)
      rfl (S _ _
    Data.M2c1_0131) (S _ _ Data.M2c1_0132))))) (good_of_halves (a := 0) rfl (good_of_halves (a :=
      1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0133) (S _ _ Data.M2c1_0134)) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0135) (good_of_halves (a := 0) rfl (S _ _ Data.M2c1_0136) (S _ _
      Data.M2c1_0137))))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0138) (S _ _
      Data.M2c1_0139))
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0140) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c1_0141) (S
    _ _ Data.M2c1_0142)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
      (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0143) (S _ _ Data.M2c1_0144))
      (good_of_halves (a :=
    1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0145) (S _ _ Data.M2c1_0146))
      (good_of_halves (a :=
    0) rfl (S _ _ Data.M2c1_0147) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0148) (S _ _
    Data.M2c1_0149))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0150) (S _
    _ Data.M2c1_0151)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0152) (S _ _
    Data.M2c1_0153)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0154) (S _ _
    Data.M2c1_0155)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0156) (S _ _ Data.M2c1_0157))))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M2c1_0158) (S _ _ Data.M2c1_0159)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
      rfl (S _ _
    Data.M2c1_0160) (S _ _ Data.M2c1_0161)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1)
      rfl (S _ _
    Data.M2c1_0162) (S _ _ Data.M2c1_0163)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0164) (S
      _ _
    Data.M2c1_0165))))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0166) (S _
    _ Data.M2c1_0167)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c1_0168)
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0169) (S _ _ Data.M2c1_0170))) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c1_0171) (good_of_halves (a := 1) rfl (S _ _ Data.M2c1_0172) (S _ _
    Data.M2c1_0173))))))))))))

private theorem subtree_M2c2_0000_0042 :
    Good (evB2 (cqB 2)) (((rootB12 2).lower 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 2))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0000)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0001)
              (subtreeSound _ _ Data.M2c2_0002))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0003)
              (subtreeSound _ _ Data.M2c2_0004))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0005)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0006)
              (subtreeSound _ _ Data.M2c2_0007))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0008)
              (subtreeSound _ _ Data.M2c2_0009)))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0010)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0011)
              (subtreeSound _ _ Data.M2c2_0012))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0013)
              (subtreeSound _ _ Data.M2c2_0014))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0015)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0016)
              (subtreeSound _ _ Data.M2c2_0017))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0018)
              (subtreeSound _ _ Data.M2c2_0019))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0020)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0021)
              (subtreeSound _ _ Data.M2c2_0022))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0023)
              (subtreeSound _ _ Data.M2c2_0024))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0025)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0026)
              (subtreeSound _ _ Data.M2c2_0027)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0028)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0029)
              (subtreeSound _ _ Data.M2c2_0030)))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0031)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0032)
              (subtreeSound _ _ Data.M2c2_0033)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0034)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0035)
              (subtreeSound _ _ Data.M2c2_0036))))
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0037)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0038)
              (subtreeSound _ _ Data.M2c2_0039)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0040)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0041)
              (subtreeSound _ _ Data.M2c2_0042))))))

private theorem subtree_M2c2_0043_0086 :
    Good (evB2 (cqB 2)) (((rootB12 2).lower 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 2))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 0) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0043)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0044)
              (subtreeSound _ _ Data.M2c2_0045)))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0046)
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0047)
              (subtreeSound _ _ Data.M2c2_0048))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0049)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0050)
              (subtreeSound _ _ Data.M2c2_0051))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0052)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0053)
                (subtreeSound _ _ Data.M2c2_0054))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0055)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0056)
              (subtreeSound _ _ Data.M2c2_0057))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0058)
              (subtreeSound _ _ Data.M2c2_0059))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0060)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0061)
              (subtreeSound _ _ Data.M2c2_0062))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0063)
              (subtreeSound _ _ Data.M2c2_0064))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0065)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0066)
              (subtreeSound _ _ Data.M2c2_0067))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0068)
              (subtreeSound _ _ Data.M2c2_0069))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0070)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0071)
              (subtreeSound _ _ Data.M2c2_0072))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0073)
              (subtreeSound _ _ Data.M2c2_0074)))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0075)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0076)
              (subtreeSound _ _ Data.M2c2_0077))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0078)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0079)
                (subtreeSound _ _ Data.M2c2_0080)))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0081)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0082)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0083)
                (subtreeSound _ _ Data.M2c2_0084)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0085)
              (subtreeSound _ _ Data.M2c2_0086))))))

private theorem subtree_M2c2_0000_0086 :
    Good (evB2 (cqB 2)) ((rootB12 2).lower 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M2c2_0000_0042
    subtree_M2c2_0043_0086

private theorem subtree_M2c2_0087_0138 :
    Good (evB2 (cqB 2)) (((rootB12 2).upper 0).lower 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 2))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0087)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0088)
              (subtreeSound _ _ Data.M2c2_0089))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0090)
              (subtreeSound _ _ Data.M2c2_0091))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0092)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0093)
              (subtreeSound _ _ Data.M2c2_0094))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0095)
              (subtreeSound _ _ Data.M2c2_0096)))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0097)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0098)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0099)
                (subtreeSound _ _ Data.M2c2_0100)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0101)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0102)
                (subtreeSound _ _ Data.M2c2_0103)))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0104)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0105)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0106)
                (subtreeSound _ _ Data.M2c2_0107)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0108)
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0109)
                (subtreeSound _ _ Data.M2c2_0110)))))))
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0111)
            (subtreeSound _ _ Data.M2c2_0112))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0113)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0114)
                (subtreeSound _ _ Data.M2c2_0115))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0116)
                (subtreeSound _ _ Data.M2c2_0117)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0118)
            (subtreeSound _ _ Data.M2c2_0119))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0120)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0121)
                (subtreeSound _ _ Data.M2c2_0122))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0123)
                (subtreeSound _ _ Data.M2c2_0124))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0125)
            (subtreeSound _ _ Data.M2c2_0126))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0127)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0128)
                (subtreeSound _ _ Data.M2c2_0129))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0130)
                (subtreeSound _ _ Data.M2c2_0131)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0132)
            (subtreeSound _ _ Data.M2c2_0133))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0134)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0135)
                (subtreeSound _ _ Data.M2c2_0136))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0137)
                (subtreeSound _ _ Data.M2c2_0138)))))))

private theorem subtree_M2c2_0170_0212 :
    Good (evB2 (cqB 2)) ((((rootB12 2).upper 0).upper 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 2))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M2c2_0170)
        (subtreeSound _ _ Data.M2c2_0171))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0172)
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0173)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M2c2_0174)
                (subtreeSound _ _ Data.M2c2_0175)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0176)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M2c2_0177)
                (subtreeSound _ _ Data.M2c2_0178)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0179)
            (subtreeSound _ _ Data.M2c2_0180))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0181)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M2c2_0182)
                (subtreeSound _ _ Data.M2c2_0183)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0184)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M2c2_0185)
                (subtreeSound _ _ Data.M2c2_0186)))))))
    (good_of_halves (a := 1) rfl
      (good_of_halves (a := 1) rfl
        (subtreeSound _ _ Data.M2c2_0187)
        (subtreeSound _ _ Data.M2c2_0188))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0189)
            (subtreeSound _ _ Data.M2c2_0190))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0191)
              (good_of_halves (a := 0) rfl
                (subtreeSound _ _ Data.M2c2_0192)
                (subtreeSound _ _ Data.M2c2_0193)))
            (good_of_halves (a := 1) rfl
              (subtreeSound _ _ Data.M2c2_0194)
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0195)
                  (subtreeSound _ _ Data.M2c2_0196))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0197)
                  (subtreeSound _ _ Data.M2c2_0198))))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0199)
            (subtreeSound _ _ Data.M2c2_0200))
          (good_of_halves (a := 0) rfl
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0201)
                (subtreeSound _ _ Data.M2c2_0202))
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0203)
                  (subtreeSound _ _ Data.M2c2_0204))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0205)
                  (subtreeSound _ _ Data.M2c2_0206))))
            (good_of_halves (a := 1) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0207)
                (subtreeSound _ _ Data.M2c2_0208))
              (good_of_halves (a := 0) rfl
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0209)
                  (subtreeSound _ _ Data.M2c2_0210))
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0211)
                  (subtreeSound _ _ Data.M2c2_0212))))))))

private theorem subtree_M2c2_0139_0212 :
    Good (evB2 (cqB 2)) (((rootB12 2).upper 0).upper 0) := by
  have subtreeSound := checkTree_sound (param_evB2 (cqB 2))
  exact good_of_halves (a := 0) rfl
    (good_of_halves (a := 0) rfl
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0139)
            (subtreeSound _ _ Data.M2c2_0140))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0141)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0142)
                (subtreeSound _ _ Data.M2c2_0143))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0144)
                (subtreeSound _ _ Data.M2c2_0145)))))
        (good_of_halves (a := 1) rfl
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0146)
            (subtreeSound _ _ Data.M2c2_0147))
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0148)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0149)
                (subtreeSound _ _ Data.M2c2_0150))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0151)
                (good_of_halves (a := 1) rfl
                  (subtreeSound _ _ Data.M2c2_0152)
                  (subtreeSound _ _ Data.M2c2_0153)))))))
      (good_of_halves (a := 0) rfl
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0154)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0155)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0156)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M2c2_0157)
                  (subtreeSound _ _ Data.M2c2_0158)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0159)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M2c2_0160)
                  (subtreeSound _ _ Data.M2c2_0161))))))
        (good_of_halves (a := 1) rfl
          (subtreeSound _ _ Data.M2c2_0162)
          (good_of_halves (a := 1) rfl
            (subtreeSound _ _ Data.M2c2_0163)
            (good_of_halves (a := 0) rfl
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0164)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M2c2_0165)
                  (subtreeSound _ _ Data.M2c2_0166)))
              (good_of_halves (a := 1) rfl
                (subtreeSound _ _ Data.M2c2_0167)
                (good_of_halves (a := 0) rfl
                  (subtreeSound _ _ Data.M2c2_0168)
                  (subtreeSound _ _ Data.M2c2_0169))))))))
    subtree_M2c2_0170_0212

private theorem subtree_M2c2_0087_0212 :
    Good (evB2 (cqB 2)) ((rootB12 2).upper 0) := by
  exact good_of_halves (a := 0) rfl
    subtree_M2c2_0087_0138
    subtree_M2c2_0139_0212

theorem good_M2c2 :
    Good (evB2 (cqB 2)) (rootB12 2) := by
  exact good_of_halves (a := 0) rfl
    subtree_M2c2_0000_0086
    subtree_M2c2_0087_0212

theorem good_M2c3 : Good (evB3 (cqB 2)) (rootB3 2) := by
  have S := checkTree_sound (param_evB3 (cqB 2))
  exact (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
    (good_of_halves
    (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0000)
    (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0001) (S _ _ Data.M2c3_0002))) (good_of_halves (a
      := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0003) (S _ _ Data.M2c3_0004)) (good_of_halves (a
      := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0005) (S _ _ Data.M2c3_0006)) (S _ _
      Data.M2c3_0007)))) (S _
    _ Data.M2c3_0008)) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
      := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0009) (S _ _ Data.M2c3_0010)) (good_of_halves (a
      := 1) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0011) (S _ _ Data.M2c3_0012)) (S _ _
      Data.M2c3_0013))) (S _
    _ Data.M2c3_0014)) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c3_0015) (S _ _ Data.M2c3_0016)) (good_of_halves (a := 1) rfl (good_of_halves (a
      := 0) rfl
    (S _ _ Data.M2c3_0017) (S _ _ Data.M2c3_0018)) (S _ _ Data.M2c3_0019))) (S _ _
      Data.M2c3_0020))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
      (good_of_halves (a
    := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0021) (S _ _ Data.M2c3_0022))
      (good_of_halves (a
    := 0) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0023) (S _ _ Data.M2c3_0024))
      (good_of_halves (a
    := 1) rfl (S _ _ Data.M2c3_0025) (S _ _ Data.M2c3_0026)))) (good_of_halves (a := 0) rfl (S _ _
    Data.M2c3_0027) (S _ _ Data.M2c3_0028))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
      rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0029) (S _ _ Data.M2c3_0030)) (good_of_halves (a
      := 0) rfl
    (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0031) (S _ _ Data.M2c3_0032)) (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c3_0033) (S _ _ Data.M2c3_0034)))) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c3_0035) (S _
    _ Data.M2c3_0036)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves
      (a := 1)
    rfl (S _ _ Data.M2c3_0037) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (S _ _
    Data.M2c3_0038) (S _ _ Data.M2c3_0039)) (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0040) (S
      _ _
    Data.M2c3_0041)))) (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0042) (S _ _ Data.M2c3_0043)))
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0044)
      (good_of_halves (a := 0)
    rfl (S _ _ Data.M2c3_0045) (S _ _ Data.M2c3_0046))) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c3_0047) (S
    _ _ Data.M2c3_0048)))))) (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl
      (good_of_halves (a :=
    0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0049)
      (good_of_halves (a
    := 0) rfl (S _ _ Data.M2c3_0050) (S _ _ Data.M2c3_0051))) (good_of_halves (a := 0) rfl (S _ _
    Data.M2c3_0052) (S _ _ Data.M2c3_0053))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
      rfl (S _ _
    Data.M2c3_0054) (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0055) (S _ _ Data.M2c3_0056)))
    (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0057) (S _ _ Data.M2c3_0058)))) (good_of_halves
      (a := 0) rfl
    (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _ Data.M2c3_0059)
      (good_of_halves (a := 0)
    rfl (S _ _ Data.M2c3_0060) (S _ _ Data.M2c3_0061))) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c3_0062) (S
    _ _ Data.M2c3_0063))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c3_0064) (S
    _ _ Data.M2c3_0065)) (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0066) (S _ _
      Data.M2c3_0067)))))
    (good_of_halves (a := 0) rfl (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl
      (good_of_halves (a
    := 1) rfl (S _ _ Data.M2c3_0068) (S _ _ Data.M2c3_0069)) (good_of_halves (a := 0) rfl (S _ _
    Data.M2c3_0070) (S _ _ Data.M2c3_0071))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1)
      rfl (S _ _
    Data.M2c3_0072) (S _ _ Data.M2c3_0073)) (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0074) (S
      _ _
    Data.M2c3_0075)))) (good_of_halves (a := 0) rfl (good_of_halves (a := 1) rfl (good_of_halves (a
      := 1) rfl
    (S _ _ Data.M2c3_0076) (S _ _ Data.M2c3_0077)) (good_of_halves (a := 0) rfl (S _ _
      Data.M2c3_0078) (S _ _
    Data.M2c3_0079))) (good_of_halves (a := 1) rfl (good_of_halves (a := 1) rfl (S _ _
      Data.M2c3_0080) (S _ _
    Data.M2c3_0081)) (good_of_halves (a := 0) rfl (S _ _ Data.M2c3_0082) (S _ _
      Data.M2c3_0083)))))))

end QStab.Cert.Pair
