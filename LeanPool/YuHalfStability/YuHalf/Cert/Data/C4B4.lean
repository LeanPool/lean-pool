/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4StripBounds
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P00
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P01
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P02
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P03
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P04
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4P05

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4StripBounds

theorem checkC4_B4_holds : C4BandHolds bandC4B4 where
  seg0 := ⟨⟨segment0Strip0LowerBound, (C4Cover.tree _ c4_B4_sub_1)⟩, ⟨⟨segment0Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B4_sub_3) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_4) (C4Cover.tree _ c4_B4_sub_5))) (C4Cover.tree _ c4_B4_sub_6)) (C4Cover.tree _ c4_B4_sub_7)) (C4Cover.tree _ c4_B4_sub_8)) (C4Cover.tree _ c4_B4_sub_9)) (C4Cover.tree _ c4_B4_sub_10)) (C4Cover.tree _ c4_B4_sub_11)) (C4Cover.tree _ c4_B4_sub_12))⟩, ⟨⟨segment0Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_14) (C4Cover.tree _ c4_B4_sub_15)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_16) (C4Cover.tree _ c4_B4_sub_17))) (C4Cover.tree _ c4_B4_sub_18)) (C4Cover.tree _ c4_B4_sub_19)) (C4Cover.tree _ c4_B4_sub_20)) (C4Cover.tree _ c4_B4_sub_21)) (C4Cover.tree _ c4_B4_sub_22)) (C4Cover.tree _ c4_B4_sub_23)) (C4Cover.tree _ c4_B4_sub_24))⟩, ⟨⟨segment0Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_26) (C4Cover.tree _ c4_B4_sub_27)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_28) (C4Cover.tree _ c4_B4_sub_29))) (C4Cover.tree _ c4_B4_sub_30)) (C4Cover.tree _ c4_B4_sub_31)) (C4Cover.tree _ c4_B4_sub_32)) (C4Cover.tree _ c4_B4_sub_33)) (C4Cover.tree _ c4_B4_sub_34)) (C4Cover.tree _ c4_B4_sub_35)) (C4Cover.tree _ c4_B4_sub_36))⟩, ⟨⟨segment0Strip4LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_38) (C4Cover.tree _ c4_B4_sub_39)) (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_40) (C4Cover.tree _ c4_B4_sub_41)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_42) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_43) (C4Cover.tree _ c4_B4_sub_44))))) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_45) (C4Cover.tree _ c4_B4_sub_46))) (C4Cover.tree _ c4_B4_sub_47)) (C4Cover.tree _ c4_B4_sub_48)) (C4Cover.tree _ c4_B4_sub_49)) (C4Cover.tree _ c4_B4_sub_50)) (C4Cover.tree _ c4_B4_sub_51)) (C4Cover.tree _ c4_B4_sub_52))⟩, trivial⟩⟩⟩⟩⟩
  seg1 := ⟨⟨segment1Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_54) (C4Cover.tree _ c4_B4_sub_55)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_56) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_57) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_58) (C4Cover.tree _ c4_B4_sub_59))))) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_60) (C4Cover.tree _ c4_B4_sub_61))) (C4Cover.tree _ c4_B4_sub_62)) (C4Cover.tree _ c4_B4_sub_63)) (C4Cover.tree _ c4_B4_sub_64)) (C4Cover.tree _ c4_B4_sub_65)) (C4Cover.tree _ c4_B4_sub_66)) (C4Cover.tree _ c4_B4_sub_67))⟩, ⟨⟨segment1Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_69) (C4Cover.tree _ c4_B4_sub_70)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_71) (C4Cover.tree _ c4_B4_sub_72))) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_73) (C4Cover.tree _ c4_B4_sub_74))) (C4Cover.tree _ c4_B4_sub_75)) (C4Cover.tree _ c4_B4_sub_76)) (C4Cover.tree _ c4_B4_sub_77)) (C4Cover.tree _ c4_B4_sub_78)) (C4Cover.tree _ c4_B4_sub_79)) (C4Cover.tree _ c4_B4_sub_80))⟩, ⟨⟨segment1Strip2LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B4_sub_82) (C4Cover.tree _ c4_B4_sub_83)) (C4Cover.tree _ c4_B4_sub_84)) (C4Cover.tree _ c4_B4_sub_85)) (C4Cover.tree _ c4_B4_sub_86)) (C4Cover.tree _ c4_B4_sub_87)) (C4Cover.tree _ c4_B4_sub_88)) (C4Cover.tree _ c4_B4_sub_89)) (C4Cover.tree _ c4_B4_sub_90))⟩, ⟨⟨segment1Strip3LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B4_sub_92) (C4Cover.tree _ c4_B4_sub_93)) (C4Cover.tree _ c4_B4_sub_94)) (C4Cover.tree _ c4_B4_sub_95)) (C4Cover.tree _ c4_B4_sub_96)) (C4Cover.tree _ c4_B4_sub_97)) (C4Cover.tree _ c4_B4_sub_98)) (C4Cover.tree _ c4_B4_sub_99)) (C4Cover.tree _ c4_B4_sub_100))⟩, trivial⟩⟩⟩⟩
  seg2 := ⟨⟨segment2Strip0LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.tree _ c4_B4_sub_102) (C4Cover.tree _ c4_B4_sub_103)) (C4Cover.tree _ c4_B4_sub_104)) (C4Cover.tree _ c4_B4_sub_105)) (C4Cover.tree _ c4_B4_sub_106)) (C4Cover.tree _ c4_B4_sub_107)) (C4Cover.tree _ c4_B4_sub_108)) (C4Cover.tree _ c4_B4_sub_109)) (C4Cover.tree _ c4_B4_sub_110))⟩, ⟨⟨segment2Strip1LowerBound, (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spT (C4Cover.spC (C4Cover.spC (C4Cover.tree _ c4_B4_sub_112) (C4Cover.tree _ c4_B4_sub_113)) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_114) (C4Cover.tree _ c4_B4_sub_115))) (C4Cover.spC (C4Cover.tree _ c4_B4_sub_116) (C4Cover.tree _ c4_B4_sub_117))) (C4Cover.tree _ c4_B4_sub_118)) (C4Cover.tree _ c4_B4_sub_119)) (C4Cover.tree _ c4_B4_sub_120)) (C4Cover.tree _ c4_B4_sub_121)) (C4Cover.tree _ c4_B4_sub_122)) (C4Cover.tree _ c4_B4_sub_123))⟩, trivial⟩⟩

end YuHalf.Cert.Data
