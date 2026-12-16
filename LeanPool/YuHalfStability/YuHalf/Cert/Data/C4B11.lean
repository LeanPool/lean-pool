/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4StripBounds
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11P00
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11P01
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11P02
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11P03
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11P04

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4StripBounds

theorem checkC4_B11_holds : C4BandHolds bandC4B11 where
  seg0 := ⟨⟨segment0Strip0LowerBound, (C4Cover.tree _ c4_B11_sub_1)⟩, ⟨⟨segment0Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_3) (C4Cover.tree _ c4_B11_sub_4)) (C4Cover.tree _ c4_B11_sub_5)) (C4Cover.tree _ c4_B11_sub_6)) (C4Cover.tree _ c4_B11_sub_7)) (C4Cover.tree _ c4_B11_sub_8)) (C4Cover.tree _ c4_B11_sub_9)) (C4Cover.tree _ c4_B11_sub_10)) (C4Cover.tree _ c4_B11_sub_11))⟩, ⟨⟨segment0Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_13) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_14) (C4Cover.tree _ c4_B11_sub_15))) (C4Cover.tree _ c4_B11_sub_16)) (C4Cover.tree _ c4_B11_sub_17)) (C4Cover.tree _ c4_B11_sub_18)) (C4Cover.tree _ c4_B11_sub_19)) (C4Cover.tree _ c4_B11_sub_20)) (C4Cover.tree _ c4_B11_sub_21)) (C4Cover.tree _ c4_B11_sub_22))⟩, ⟨⟨segment0Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_24) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_25) (C4Cover.tree _ c4_B11_sub_26))) (C4Cover.tree _ c4_B11_sub_27)) (C4Cover.tree _ c4_B11_sub_28)) (C4Cover.tree _ c4_B11_sub_29)) (C4Cover.tree _ c4_B11_sub_30)) (C4Cover.tree _ c4_B11_sub_31)) (C4Cover.tree _ c4_B11_sub_32)) (C4Cover.tree _ c4_B11_sub_33))⟩, ⟨⟨segment0Strip4LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B11_sub_35) (C4Cover.tree _ c4_B11_sub_36)) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_37) (C4Cover.tree _ c4_B11_sub_38))) (C4Cover.tree _ c4_B11_sub_39)) (C4Cover.tree _ c4_B11_sub_40)) (C4Cover.tree _ c4_B11_sub_41)) (C4Cover.tree _ c4_B11_sub_42)) (C4Cover.tree _ c4_B11_sub_43)) (C4Cover.tree _ c4_B11_sub_44)) (C4Cover.tree _ c4_B11_sub_45))⟩, trivial⟩⟩⟩⟩⟩
  seg1 := ⟨⟨segment1Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B11_sub_47) (C4Cover.tree _ c4_B11_sub_48)) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_49) (C4Cover.tree _ c4_B11_sub_50))) (C4Cover.tree _ c4_B11_sub_51)) (C4Cover.tree _ c4_B11_sub_52)) (C4Cover.tree _ c4_B11_sub_53)) (C4Cover.tree _ c4_B11_sub_54)) (C4Cover.tree _ c4_B11_sub_55)) (C4Cover.tree _ c4_B11_sub_56)) (C4Cover.tree _ c4_B11_sub_57))⟩, ⟨⟨segment1Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B11_sub_59) (C4Cover.tree _ c4_B11_sub_60)) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_61) (C4Cover.tree _ c4_B11_sub_62))) (C4Cover.tree _ c4_B11_sub_63)) (C4Cover.tree _ c4_B11_sub_64)) (C4Cover.tree _ c4_B11_sub_65)) (C4Cover.tree _ c4_B11_sub_66)) (C4Cover.tree _ c4_B11_sub_67)) (C4Cover.tree _ c4_B11_sub_68)) (C4Cover.tree _ c4_B11_sub_69))⟩, ⟨⟨segment1Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_71) (C4Cover.tree _ c4_B11_sub_72)) (C4Cover.tree _ c4_B11_sub_73)) (C4Cover.tree _ c4_B11_sub_74)) (C4Cover.tree _ c4_B11_sub_75)) (C4Cover.tree _ c4_B11_sub_76)) (C4Cover.tree _ c4_B11_sub_77)) (C4Cover.tree _ c4_B11_sub_78)) (C4Cover.tree _ c4_B11_sub_79))⟩, ⟨⟨segment1Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_81) (C4Cover.tree _ c4_B11_sub_82)) (C4Cover.tree _ c4_B11_sub_83)) (C4Cover.tree _ c4_B11_sub_84)) (C4Cover.tree _ c4_B11_sub_85)) (C4Cover.tree _ c4_B11_sub_86)) (C4Cover.tree _ c4_B11_sub_87)) (C4Cover.tree _ c4_B11_sub_88)) (C4Cover.tree _ c4_B11_sub_89))⟩, trivial⟩⟩⟩⟩
  seg2 := ⟨⟨segment2Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B11_sub_91) (C4Cover.tree _ c4_B11_sub_92)) (C4Cover.tree _ c4_B11_sub_93)) (C4Cover.tree _ c4_B11_sub_94)) (C4Cover.tree _ c4_B11_sub_95)) (C4Cover.tree _ c4_B11_sub_96)) (C4Cover.tree _ c4_B11_sub_97)) (C4Cover.tree _ c4_B11_sub_98)) (C4Cover.tree _ c4_B11_sub_99))⟩, ⟨⟨segment2Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B11_sub_101) (C4Cover.tree _ c4_B11_sub_102)) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_103) (C4Cover.tree _ c4_B11_sub_104))) (C4Cover.spC (C4Cover.tree _ c4_B11_sub_105) (C4Cover.tree _ c4_B11_sub_106))) (C4Cover.tree _ c4_B11_sub_107)) (C4Cover.tree _ c4_B11_sub_108)) (C4Cover.tree _ c4_B11_sub_109)) (C4Cover.tree _ c4_B11_sub_110)) (C4Cover.tree _ c4_B11_sub_111)) (C4Cover.tree _ c4_B11_sub_112))⟩, trivial⟩⟩

end YuHalf.Cert.Data
