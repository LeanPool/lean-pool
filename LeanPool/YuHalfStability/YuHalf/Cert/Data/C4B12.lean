/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4StripBounds
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12P00
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12P01
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12P02
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12P03
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12P04

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4StripBounds

theorem checkC4_B12_holds : C4BandHolds bandC4B12 where
  seg0 := ⟨⟨segment0Strip0LowerBound, (C4Cover.tree _ c4_B12_sub_1)⟩, ⟨⟨segment0Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_3) (C4Cover.tree _ c4_B12_sub_4)) (C4Cover.tree _ c4_B12_sub_5)) (C4Cover.tree _ c4_B12_sub_6)) (C4Cover.tree _ c4_B12_sub_7)) (C4Cover.tree _ c4_B12_sub_8)) (C4Cover.tree _ c4_B12_sub_9)) (C4Cover.tree _ c4_B12_sub_10)) (C4Cover.tree _ c4_B12_sub_11))⟩, ⟨⟨segment0Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_13) (C4Cover.tree _ c4_B12_sub_14)) (C4Cover.tree _ c4_B12_sub_15)) (C4Cover.tree _ c4_B12_sub_16)) (C4Cover.tree _ c4_B12_sub_17)) (C4Cover.tree _ c4_B12_sub_18)) (C4Cover.tree _ c4_B12_sub_19)) (C4Cover.tree _ c4_B12_sub_20)) (C4Cover.tree _ c4_B12_sub_21))⟩, ⟨⟨segment0Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_23) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_24) (C4Cover.tree _ c4_B12_sub_25))) (C4Cover.tree _ c4_B12_sub_26)) (C4Cover.tree _ c4_B12_sub_27)) (C4Cover.tree _ c4_B12_sub_28)) (C4Cover.tree _ c4_B12_sub_29)) (C4Cover.tree _ c4_B12_sub_30)) (C4Cover.tree _ c4_B12_sub_31)) (C4Cover.tree _ c4_B12_sub_32))⟩, ⟨⟨segment0Strip4LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B12_sub_34) (C4Cover.tree _ c4_B12_sub_35)) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_36) (C4Cover.tree _ c4_B12_sub_37))) (C4Cover.tree _ c4_B12_sub_38)) (C4Cover.tree _ c4_B12_sub_39)) (C4Cover.tree _ c4_B12_sub_40)) (C4Cover.tree _ c4_B12_sub_41)) (C4Cover.tree _ c4_B12_sub_42)) (C4Cover.tree _ c4_B12_sub_43)) (C4Cover.tree _ c4_B12_sub_44))⟩, trivial⟩⟩⟩⟩⟩
  seg1 := ⟨⟨segment1Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B12_sub_46) (C4Cover.tree _ c4_B12_sub_47)) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_48) (C4Cover.tree _ c4_B12_sub_49))) (C4Cover.tree _ c4_B12_sub_50)) (C4Cover.tree _ c4_B12_sub_51)) (C4Cover.tree _ c4_B12_sub_52)) (C4Cover.tree _ c4_B12_sub_53)) (C4Cover.tree _ c4_B12_sub_54)) (C4Cover.tree _ c4_B12_sub_55)) (C4Cover.tree _ c4_B12_sub_56))⟩, ⟨⟨segment1Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B12_sub_58) (C4Cover.tree _ c4_B12_sub_59)) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_60) (C4Cover.tree _ c4_B12_sub_61))) (C4Cover.tree _ c4_B12_sub_62)) (C4Cover.tree _ c4_B12_sub_63)) (C4Cover.tree _ c4_B12_sub_64)) (C4Cover.tree _ c4_B12_sub_65)) (C4Cover.tree _ c4_B12_sub_66)) (C4Cover.tree _ c4_B12_sub_67)) (C4Cover.tree _ c4_B12_sub_68))⟩, ⟨⟨segment1Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_70) (C4Cover.tree _ c4_B12_sub_71)) (C4Cover.tree _ c4_B12_sub_72)) (C4Cover.tree _ c4_B12_sub_73)) (C4Cover.tree _ c4_B12_sub_74)) (C4Cover.tree _ c4_B12_sub_75)) (C4Cover.tree _ c4_B12_sub_76)) (C4Cover.tree _ c4_B12_sub_77)) (C4Cover.tree _ c4_B12_sub_78))⟩, ⟨⟨segment1Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_80) (C4Cover.tree _ c4_B12_sub_81)) (C4Cover.tree _ c4_B12_sub_82)) (C4Cover.tree _ c4_B12_sub_83)) (C4Cover.tree _ c4_B12_sub_84)) (C4Cover.tree _ c4_B12_sub_85)) (C4Cover.tree _ c4_B12_sub_86)) (C4Cover.tree _ c4_B12_sub_87)) (C4Cover.tree _ c4_B12_sub_88))⟩, trivial⟩⟩⟩⟩
  seg2 := ⟨⟨segment2Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B12_sub_90) (C4Cover.tree _ c4_B12_sub_91)) (C4Cover.tree _ c4_B12_sub_92)) (C4Cover.tree _ c4_B12_sub_93)) (C4Cover.tree _ c4_B12_sub_94)) (C4Cover.tree _ c4_B12_sub_95)) (C4Cover.tree _ c4_B12_sub_96)) (C4Cover.tree _ c4_B12_sub_97)) (C4Cover.tree _ c4_B12_sub_98))⟩, ⟨⟨segment2Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B12_sub_100) (C4Cover.tree _ c4_B12_sub_101)) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_102) (C4Cover.tree _ c4_B12_sub_103))) (C4Cover.spC (C4Cover.tree _ c4_B12_sub_104) (C4Cover.tree _ c4_B12_sub_105))) (C4Cover.tree _ c4_B12_sub_106)) (C4Cover.tree _ c4_B12_sub_107)) (C4Cover.tree _ c4_B12_sub_108)) (C4Cover.tree _ c4_B12_sub_109)) (C4Cover.tree _ c4_B12_sub_110)) (C4Cover.tree _ c4_B12_sub_111))⟩, trivial⟩⟩

end YuHalf.Cert.Data
