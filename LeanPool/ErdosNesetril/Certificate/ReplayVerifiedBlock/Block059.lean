/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingConnected
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block059Matrix

/-! Check gluing witnesses and assemble the verified table for block 059. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows000From000


end EN.Certificate.ReplayGluingRows.Block059.Rows000From000
end

/- EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows008From000


end EN.Certificate.ReplayGluingRows.Block059.Rows008From000
end
end

/- ENReplay.Batches.GluingBlock059.B0000 -/
section
/- ENReplay.Batches.GluingBlock059.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02526 v02696;v02539 v02751;v02717 v03\
    055;v02586 v02882;v02738 v03000;v02675 v02979;v10307 v11230 v13566 v14006;v10281 v11209 v1347\
    2 v13978;v10347 v11183 v13573 v13946;v10319 v11102 v13538 v13914;v10326 v11236 v13578 v14018;v\
    10340 v11149 v13491 v13867"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    "v01372/04123/02341 v02149/04312/03421;v01309/04132/02431 v02065/04321/04321;v01388/04132/0243\
    1 v02181/04321/04321;v02513/30124/12304 v02772/32401/34102;v02526/30124/12304 v02696/23410/430\
    12;v02539/12043/20143 v02751/23410/43012;v02717/04231/04231 v03055/14320/40321;v02586/04231/04\
    231 v02882/14320/40321;v02738/04231/04231 v03000/23410/43012;v02675/14320/40321 v02979/14320/4\
    0321;v10307/041523/024513 v11230/152304/402351 v13566/053412/045231 v14006/154203/403521;v1028\
    1/041523/024513 v11209/152403/402531 v13472/053412/045231 v13978/154302/405321;v10347/041523/0\
    24513 v11183/152304/402351 v13573/053412/045231 v13946/154203/403521;v10319/041523/024513 v111\
    02/152304/402351 v13538/154302/405321 v13914/154203/403521;v10326/041523/024513 v11236/152403/\
    402531 v13578/053412/045231 v14018/154302/405321;v10340/041523/024513 v11149/152403/402531 v13\
    491/154302/405321 v13867/154302/405321"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 16,
    0 ≤ j.val + 0 → treeProgramGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel


theorem Row000From000OK (j : Fin 16) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02662;v02539 v02675;v02641 v03034;v02565 v0\
    2861;v02675 v02958;v02662 v02958;v10314 v11209 v13526 v13978;v10281 v11203 v13465 v13972;v1033\
    3 v11176 v13538 v13939;v10319 v11095 v13533 v13907;v10340 v11223 v13545 v13999;v10326 v11142 v\
    13484 v13860"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";v01293/04123/02341 v02049/04312/03421;v01351/04123/02341 v02128/04312/03421;v02526/03142/0241\
    3 v02696/32401/34102;v02539/32401/34102 v02662/32401/34102;v02539/04231/04231 v02675/32401/341\
    02;v02641/04231/04231 v03034/14320/40321;v02565/04231/04231 v02861/14320/40321;v02675/04231/04\
    231 v02958/23410/43012;v02662/04231/04231 v02958/14320/40321;v10314/041523/024513 v11209/15230\
    4/402351 v13526/053412/045231 v13978/154203/403521;v10281/052413/042531 v11203/152304/402351 v\
    13465/053412/045231 v13972/154203/403521;v10333/052413/042531 v11176/152304/402351 v13538/0534\
    12/045231 v13939/154203/403521;v10319/052413/042531 v11095/152304/402351 v13533/053412/045231 \
    v13907/154203/403521;v10340/052413/042531 v11223/152304/402351 v13545/053412/045231 v13999/154\
    203/403521;v10326/052413/042531 v11142/152403/402531 v13484/154302/405321 v13860/154302/405321"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Tail : ∀ j : Fin 15, Row001From000Claim (indexAfter (n := 16) 1 j) := by
  decide +kernel

theorem Row001From000Check : ∀ j : Fin 16, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 16) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02539 v02675;v02526 v02738;v02751 v03076;v02607 v02903;v02751 v\
    02979;v02696 v03000;v10333 v11236 v13592 v14018;v10300 v11223 v13512 v13999;v10406 v11189 v135\
    92 v13958;v10366 v11108 v13559 v13926;v10380 v11250 v13611 v14045;v10392 v11163 v13512 v13888"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;v01430/04123/02341 v02260/04312/03421;v02539/21034/21034 v02751/32401/34102;v02539/40213/132\
    40 v02675/23410/43012;v02526/21034/21034 v02738/32401/34102;v02751/04231/04231 v03076/14320/40\
    321;v02607/04231/04231 v02903/14320/40321;v02751/14320/40321 v02979/23410/43012;v02696/14320/4\
    0321 v03000/14320/40321;v10333/041523/024513 v11236/152304/402351 v13592/053412/045231 v14018/\
    154203/403521;v10300/041523/024513 v11223/152403/402531 v13512/053412/045231 v13999/154302/405\
    321;v10406/041523/024513 v11189/152304/402351 v13592/154302/405321 v13958/154203/403521;v10366\
    /041523/024513 v11108/152304/402351 v13559/154302/405321 v13926/154203/403521;v10380/041523/02\
    4513 v11250/152304/402351 v13611/053412/045231 v14045/154203/403521;v10392/052413/042531 v1116\
    3/152403/402531 v13512/154302/405321 v13888/154302/405321"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Tail : ∀ j : Fin 14, Row002From000Claim (indexAfter (n := 16) 2 j) := by
  decide +kernel

theorem Row002From000Check : ∀ j : Fin 16, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 16) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01309 v02065;v01388 v02181;v02717 v03055;v02738 v03000;v02586 v02882;v02675 \
    v02979;v10307 v13566 v11230 v14006;v10347 v13573 v11183 v13946;v10281 v13472 v11209 v13978;v10\
    326 v13578 v11236 v14018;v10319 v13538 v11102 v13914;v10340 v13491 v11149 v13867"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;v01372/40123/12340 v02149/40312/13420;v01309/40132/12430 v02065/40321/14320;v01388/40132/12\
    430 v02181/40321/14320;v02717/40231/14230 v03055/41320/41320;v02738/40231/14230 v03000/32410/4\
    3102;v02586/40231/14230 v02882/41320/41320;v02675/41320/41320 v02979/41320/41320;v10307/401532\
    /125403 v13566/503421/154230 v11230/512340/512340 v14006/514230/513420;v10347/401532/125403 v1\
    3573/503421/154230 v11183/512340/512340 v13946/514230/513420;v10281/401532/125403 v13472/50342\
    1/154230 v11209/512430/512430 v13978/514320/514320;v10326/401532/125403 v13578/503421/154230 v\
    11236/512430/512430 v14018/514320/514320;v10319/401532/125403 v13538/514320/514320 v11102/5123\
    40/512340 v13914/514230/513420;v10340/401532/125403 v13491/514320/514320 v11149/512430/512430 \
    v13867/514320/514320"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Tail : ∀ j : Fin 13, Row003From000Claim (indexAfter (n := 16) 3 j) := by
  decide +kernel

theorem Row003From000Check : ∀ j : Fin 16, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 16) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows000From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01293 v02049;v01351 v02128;v02641 v03034;v02675 v02958;v02565 v02861;v02662 v02958;v1031\
    4 v13526 v11209 v13978;v10333 v13538 v11176 v13939;v10281 v13465 v11203 v13972;v10340 v13545 v\
    11223 v13999;v10319 v13533 v11095 v13907;v10326 v13484 v11142 v13860"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;v01293/40123/12340 v02049/40312/13420;v01351/40123/12340 v02128/40312/13420;v02641/40231/1\
    4230 v03034/41320/41320;v02675/40231/14230 v02958/32410/43102;v02565/40231/14230 v02861/41320/\
    41320;v02662/40231/14230 v02958/41320/41320;v10314/401532/125403 v13526/503421/154230 v11209/5\
    12340/512340 v13978/514230/513420;v10333/502431/152430 v13538/503421/154230 v11176/512340/5123\
    40 v13939/514230/513420;v10281/502431/152430 v13465/503421/154230 v11203/512340/512340 v13972/\
    514230/513420;v10340/502431/152430 v13545/503421/154230 v11223/512340/512340 v13999/514230/513\
    420;v10319/502431/152430 v13533/503421/154230 v11095/512340/512340 v13907/514230/513420;v10326\
    /502431/152430 v13484/514320/514320 v11142/512430/512430 v13860/514320/514320"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Tail : ∀ j : Fin 12, Row004From000Claim (indexAfter (n := 16) 4 j) := by
  decide +kernel

theorem Row004From000Check : ∀ j : Fin 16, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 16) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01430 v02260;v02751 v03076;v02751 v02979;v02607 v02903;v02696 v03000;v10333 v13592 v1123\
    6 v14018;v10406 v13592 v11189 v13958;v10300 v13512 v11223 v13999;v10380 v13611 v11250 v14045;v\
    10366 v13559 v11108 v13926;v10392 v13512 v11163 v13888"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;v01430/40123/12340 v02260/40312/13420;v02751/40231/14230 v03076/41320/41320;v02751/41320/\
    41320 v02979/32410/43102;v02607/40231/14230 v02903/41320/41320;v02696/41320/41320 v03000/41320\
    /41320;v10333/401532/125403 v13592/503421/154230 v11236/512340/512340 v14018/514230/513420;v10\
    406/401532/125403 v13592/514320/514320 v11189/512340/512340 v13958/514230/513420;v10300/401532\
    /125403 v13512/503421/154230 v11223/512430/512430 v13999/514320/514320;v10380/401532/125403 v1\
    3611/503421/154230 v11250/512340/512340 v14045/514230/513420;v10366/401532/125403 v13559/51432\
    0/514320 v11108/512340/512340 v13926/514230/513420;v10392/502431/152430 v13512/514320/514320 v\
    11163/512430/512430 v13888/514320/514320"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Tail : ∀ j : Fin 11, Row005From000Claim (indexAfter (n := 16) 5 j) := by
  decide +kernel

theorem Row005From000Check : ∀ j : Fin 16, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 16) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows000From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v03246 v03492;v14649 v14869 v14869 v15121;v146\
    59 v14862 v14844 v15095;v14659 v14844 v14862 v15095;v14666 v14812 v14876 v15114;v14666 v14876 \
    v14812 v15114;v14675 v14766 v14766 v15064"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;v03262/23401/34012 v03508/23401/34012;v03197/23410/43012 v03443/23410/43012;v03197/32410\
    /43102 v03443/32410/43102;v03246/23410/43012 v03492/23410/43012;v14649/031425/024135 v14869/25\
    4103/430521 v14869/524130/531420 v15121/345012/345012;v14659/031425/024135 v14862/254103/43052\
    1 v14844/524130/531420 v15095/435021/354102;v14659/301452/125034 v14844/254103/430521 v14862/5\
    24130/531420 v15095/345012/345012;v14666/031425/024135 v14812/254103/430521 v14876/435021/3541\
    02 v15114/345012/345012;v14666/210543/210543 v14876/345012/345012 v14812/524130/531420 v15114/\
    435021/354102;v14675/031425/024135 v14766/254103/430521 v14766/524130/531420 v15064/345012/345\
    012"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Tail : ∀ j : Fin 10, Row006From000Claim (indexAfter (n := 16) 6 j) := by
  decide +kernel

theorem Row006From000Check : ∀ j : Fin 16, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 16) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03163 v03409;v03176 v03422;v14654 v14773 v14819 v15009;v14659 v1475\
      9 v14794 v14995;v14670 v14745 v14805 v14981;v14666 v14752 v14812 v14988;v14675 v14766 v1\
      4801 v15002;v14666 v14741 v14752 v14974"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;v03147/23401/34012 v03393/23401/34012;v03163/23401/34012 v03409/23401/34012;v03176/2340\
    1/34012 v03422/23401/34012;v14654/042315/042315 v14773/345012/345012 v14819/435021/354102 v150\
    09/345012/345012;v14659/042315/042315 v14759/345012/345012 v14794/435021/354102 v14995/345012/\
    345012;v14670/042315/042315 v14745/345012/345012 v14805/435021/354102 v14981/345012/345012;v14\
    666/042315/042315 v14752/345012/345012 v14812/435021/354102 v14988/345012/345012;v14675/042315\
    /042315 v14766/345012/345012 v14801/435021/354102 v15002/345012/345012;v14666/254103/430521 v1\
    4741/345012/345012 v14752/524130/531420 v14974/345012/345012"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Tail : ∀ j : Fin 9, Row007From000Claim (indexAfter (n := 16) 7 j) := by
  decide +kernel

theorem Row007From000Check : ∀ j : Fin 16, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 16) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows008From000



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03176 v03422;v14654 v14819 v14773 v15009;v14670 v14805 v14745 v14981;v1\
    4659 v14794 v14759 v14995;v14675 v14801 v14766 v15002;v14666 v14812 v14752 v14988;v14666 v1475\
    2 v14741 v14974"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;v03147/32401/34102 v03393/32401/34102;v03176/32401/34102 v03422/32401/34102;v14654/301\
    452/125034 v14819/345012/345012 v14773/435021/354102 v15009/435021/354102;v14670/435021/35410\
    2 v14805/345012/345012 v14745/435021/354102 v14981/435021/354102;v14659/402351/152304 v14794/3\
    45012/345012 v14759/435021/354102 v14995/435021/354102;v14675/153204/403251 v14801/345012/3450\
    12 v14766/435021/354102 v15002/435021/354102;v14666/402351/152304 v14812/345012/345012 v14752/\
    435021/354102 v14988/435021/354102;v14666/435021/354102 v14752/254103/430521 v14741/435021/354\
    102 v14974/435021/354102"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Tail : ∀ j : Fin 8, Row008From000Claim (indexAfter (n := 16) 8 j) := by
  decide +kernel

theorem Row008From000Check : ∀ j : Fin 16, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 16) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03234 v03480;v14670 v14851 v14851 v15040;v14681 v14837 v14833 v15026;v14681 v14833 v\
    14837 v15026;v14659 v14794 v14844 v15033;v14659 v14844 v14794 v15033;v14670 v14745 v14745 v150\
    21"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;v03234/23401/34012 v03480/23401/34012;v14670/031425/024135 v14851/345012/345012 v1485\
    1/435021/354102 v15040/345012/345012;v14681/031425/024135 v14837/345012/345012 v14833/435021/3\
    54102 v15026/435021/354102;v14681/254103/430521 v14833/345012/345012 v14837/435021/354102 v150\
    26/345012/345012;v14659/120534/201453 v14794/254103/430521 v14844/435021/354102 v15033/345012/\
    345012;v14659/210543/210543 v14844/345012/345012 v14794/524130/531420 v15033/435021/354102;v14\
    670/254103/430521 v14745/254103/430521 v14745/524130/531420 v15021/345012/345012"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Tail : ∀ j : Fin 7, Row009From000Claim (indexAfter (n := 16) 9 j) := by
  decide +kernel

theorem Row009From000Check : ∀ j : Fin 16, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 16) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows008From000



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v41121 v41907 v42123 v42258 v42123 v42258 v43086 v43124 v41907 v46393 v42258 v46507 \
    v42258 v46507 v43124 v46883;v41122 v41908 v42110 v42254 v42124 v42259 v43085 v43121 v41912 v46\
    392 v42246 v46497 v42264 v46506 v43117 v46882;v41122 v41912 v42124 v42264 v42110 v42246 v4308\
    5 v43117 v41908 v46392 v42259 v46506 v42254 v46497 v43121 v46882;v41123 v41909 v42125 v42260 v\
    42094 v42229 v43074 v43101 v41910 v46385 v42262 v46502 v42261 v46489 v43125 v46877;v41123 v419\
    10 v42094 v42261 v42125 v42262 v43074 v43125 v41909 v46385 v42229 v46489 v42260 v46502 v43101 \
    v46877;v41124 v41913 v42117 v42263 v42117 v42247 v43081 v43111 v41913 v46378 v42247 v46480 v42\
    263 v46480 v43111 v46871"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;v41121/0413526/0253146 v41907/0412635/0235164 v42123/5124360/6124305 v42258/1520634/\
    3025614 v42123/5126043/4126503 v42258/1523406/5023416 v43086/2630415/3502461 v43124/2630415/35\
    02461 v41907/4016253/1246053 v46393/2651304/5304621 v42258/5124360/6124305 v46507/6253140/6413\
    520 v42258/5126043/4126503 v46507/2651304/5304621 v43124/6234051/4612350 v46883/2650314/350462\
    1;v41122/0412635/0235164 v41908/0521634/0325614 v42110/5124360/6124305 v42254/1520634/3025614 \
    v42124/1523406/5023416 v42259/1632405/5032461 v43085/6234150/6412350 v43121/2630514/3502641 v4\
    1912/4015362/1264035 v46392/6253140/6413520 v42246/5124360/6124305 v46497/6253140/6413520 v422\
    64/5126043/4126503 v46506/6254031/4615320 v43117/6234150/6412350 v46882/6253140/6413520;v41122\
    /4016253/1246053 v41912/0413526/0253146 v42124/5124360/6124305 v42264/1520634/3025614 v42110/1\
    523406/5023416 v42246/1523406/5023416 v43085/2631405/5302461 v43117/2631405/5302461 v41908/502\
    6143/1426503 v46392/2651304/5304621 v42259/6134250/6142350 v46506/2650413/3506421 v42254/51260\
    43/4126503 v46497/2651304/5304621 v43121/6235041/4612530 v46882/2651304/5304621;v41123/0413526\
    /0253146 v41909/0413526/0253146 v42125/1520634/3025614 v42260/1520634/3025614 v42094/1523406/5\
    023416 v42229/1523406/5023416 v43074/2631405/5302461 v43101/2631405/5302461 v41910/4016253/124\
    6053 v46385/2651304/5304621 v42262/5124360/6124305 v46502/2650413/3506421 v42261/5126043/41265\
    03 v46489/2651304/5304621 v43125/6235041/4612530 v46877/2651304/5304621;v41123/4015362/126403\
    5 v41910/0412635/0235164 v42094/5124360/6124305 v42261/1520634/3025614 v42125/5126043/4126503 \
    v42262/1523406/5023416 v43074/6234150/6412350 v43125/2630514/3502641 v41909/4015362/1264035 v4\
    6385/6253140/6413520 v42229/5124360/6124305 v46489/6253140/6413520 v42260/5126043/4126503 v465\
    02/6254031/4615320 v43101/6234150/6412350 v46877/6253140/6413520;v41124/0413526/0253146 v41913\
    /0413526/0253146 v42117/5124360/6124305 v42263/1520634/3025614 v42117/1523406/5023416 v42247/1\
    632405/5032461 v43081/2631504/5302641 v43111/2631504/5302641 v41913/4015362/1264035 v46378/265\
    1304/5304621 v42247/6134250/6142350 v46480/6253140/6413520 v42263/5126043/4126503 v46480/26513\
    04/5304621 v43111/6235140/6412530 v46871/2651403/5306421"

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Tail : ∀ j : Fin 6, Row010From000Claim (indexAfter (n := 16) 10 j) := by
  decide +kernel

theorem Row010From000Check : ∀ j : Fin 16, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 16) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v41126 v41908 v42115 v42254 v42115 v42254 v43083 v43120 v41923 v46389 v42252 v4649\
    4 v42252 v46494 v43115 v46880;v41131 v41910 v42129 v42262 v42109 v42245 v43084 v43116 v41910 v\
    46390 v42262 v46505 v42245 v46495 v43116 v46881;v41127 v41909 v42127 v42260 v42093 v42228 v430\
    73 v43100 v41921 v46383 v42273 v46501 v42249 v46487 v43118 v46876;v41130 v41913 v42100 v42263 \
    v42112 v42257 v43072 v43123 v41918 v46382 v42235 v46486 v42248 v46493 v43099 v46875;v41132 v41\
    910 v42122 v42261 v42114 v42245 v43080 v43110 v41922 v46377 v42250 v46477 v42251 v46478 v4310\
    8 v46870"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;v41126/0413526/0253146 v41908/0631524/0352641 v42115/5124360/6124305 v42254/1630524\
    /3052641 v42115/5126043/4126503 v42254/1632405/5032461 v43083/6234051/4612350 v43120/2630415/3\
    502461 v41923/5026143/1426503 v46389/6254031/4615320 v42252/5124360/6124305 v46494/6253140/641\
    3520 v42252/5126043/4126503 v46494/6254031/4615320 v43115/6234051/4612350 v46880/6253041/46135\
    20;v41131/0413526/0253146 v41910/0523416/0523416 v42129/5124360/6124305 v42262/1630524/305264\
    1 v42109/5126043/4126503 v42245/1523406/5023416 v43084/2631405/5302461 v43116/2631405/5302461 \
    v41910/5026143/1426503 v46390/2651304/5304621 v42262/6134250/6142350 v46505/6253140/6413520 v4\
    2245/5126043/4126503 v46495/2651304/5304621 v43116/6235041/4612530 v46881/2651304/5304621;v411\
    27/0413526/0253146 v41909/0523416/0523416 v42127/1520634/3025614 v42260/1630524/3052641 v42093\
    /1523406/5023416 v42228/1523406/5023416 v43073/2631405/5302461 v43100/2631405/5302461 v41921/5\
    026143/1426503 v46383/2651304/5304621 v42273/6134250/6142350 v46501/2650413/3506421 v42249/512\
    6043/4126503 v46487/2651304/5304621 v43118/6235041/4612530 v46876/2651304/5304621;v41130/04135\
    26/0253146 v41913/0523416/0523416 v42100/5124360/6124305 v42263/1630524/3052641 v42112/5126043\
    /4126503 v42257/1523406/5023416 v43072/6234150/6412350 v43123/2630415/3502461 v41918/4015362/1\
    264035 v46382/6253140/6413520 v42235/5124360/6124305 v46486/6253140/6413520 v42248/5126043/412\
    6503 v46493/6254031/4615320 v43099/6234150/6412350 v46875/6253140/6413520;v41132/0413526/02531\
    46 v41910/0632415/0532461 v42122/5124360/6124305 v42261/1630524/3052641 v42114/5126043/412650\
    3 v42245/1632405/5032461 v43080/6235140/6412530 v43110/2631504/5302641 v41922/6034251/1642350 \
    v46377/6253140/6413520 v42250/6134250/6142350 v46477/6253140/6413520 v42251/5126043/4126503 v4\
    6478/2651304/5304621 v43108/6235140/6412530 v46870/6254130/6415320"

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Tail : ∀ j : Fin 5, Row011From000Claim (indexAfter (n := 16) 11 j) := by
  decide +kernel

theorem Row011From000Check : ∀ j : Fin 16, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 16) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows008From000
end
end
end

/- ENReplay.Batches.GluingBlock059.B0001 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows008From000



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v41126 v41923 v42115 v42252 v42115 v42252 v43083 v43115 v41908 v46389 v42254 v4649\
    4 v42254 v46494 v43120 v46880;v41130 v41918 v42112 v42248 v42100 v42235 v43072 v43099 v41913 v\
    46382 v42257 v46493 v42263 v46486 v43123 v46875;v41127 v41921 v42093 v42249 v42127 v42273 v430\
    73 v43118 v41909 v46383 v42228 v46487 v42260 v46501 v43100 v46876;v41132 v41922 v42114 v42251 \
    v42122 v42250 v43080 v43108 v41910 v46377 v42245 v46478 v42261 v46477 v43110 v46870"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;v41126/4016253/1246053 v41923/0521634/0325614 v42115/1520634/3025614 v42252/152063\
    4/3025614 v42115/1523406/5023416 v42252/1523406/5023416 v43083/2630415/3502461 v43115/2630415/\
    3502461 v41908/6035142/1462530 v46389/2651304/5304621 v42254/6134250/6142350 v46494/2650413/35\
    06421 v42254/6135042/4162530 v46494/2651304/5304621 v43120/6234051/4612350 v46880/2650314/3504\
    621;v41130/4015362/1264035 v41918/0413526/0253146 v42112/1520634/3025614 v42248/1520634/302561\
    4 v42100/1523406/5023416 v42235/1523406/5023416 v43072/2631405/5302461 v43099/2631405/5302461 \
    v41913/5024361/1624305 v46382/2651304/5304621 v42257/5124360/6124305 v46493/2650413/3506421 v4\
    2263/6135042/4162530 v46486/2651304/5304621 v43123/6234051/4612350 v46875/2651304/5304621;v411\
    27/4015362/1264035 v41921/0521634/0325614 v42093/5124360/6124305 v42249/1520634/3025614 v42127\
    /5126043/4126503 v42273/1632405/5032461 v43073/6234150/6412350 v43118/2630514/3502641 v41909/5\
    024361/1624305 v46383/6253140/6413520 v42228/5124360/6124305 v46487/6253140/6413520 v42260/613\
    5042/4162530 v46501/6254031/4615320 v43100/6234150/6412350 v46876/6253140/6413520;v41132/40153\
    62/1264035 v41922/0632415/0532461 v42114/1520634/3025614 v42251/1520634/3025614 v42122/1523406\
    /5023416 v42250/1632405/5032461 v43080/2631504/5302641 v43108/2631504/5302641 v41910/6034251/1\
    642350 v46377/2651304/5304621 v42245/6134250/6142350 v46478/6253140/6413520 v42261/6135042/416\
    2530 v46477/2651304/5304621 v43110/6235140/6412530 v46870/2651403/5306421"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Tail : ∀ j : Fin 4, Row012From000Claim (indexAfter (n := 16) 12 j) := by
  decide +kernel

theorem Row012From000Check : ∀ j : Fin 16, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 16) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v41136 v41915 v42096 v42231 v42096 v42231 v43070 v43097 v41920 v46381 v42269 v464\
    85 v42269 v46485 v43127 v46874;v41137 v41916 v42097 v42232 v42131 v42267 v43075 v43102 v41916 \
    v46386 v42232 v46490 v42267 v46503 v43102 v46878;v41140 v41918 v42099 v42234 v42119 v42248 v43\
    071 v43098 v41922 v46376 v42251 v46481 v42271 v46476 v43113 v46869"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;v41136/0413526/0253146 v41915/0412635/0235164 v42096/1520634/3025614 v42231/15206\
    34/3025614 v42096/1523406/5023416 v42231/1523406/5023416 v43070/2630415/3502461 v43097/2630415\
    /3502461 v41920/4016253/1246053 v46381/2651304/5304621 v42269/5124360/6124305 v46485/2650413/3\
    506421 v42269/5126043/4126503 v46485/2651304/5304621 v43127/6234051/4612350 v46874/2650314/350\
    4621;v41137/0412635/0235164 v41916/0412635/0235164 v42097/5124360/6124305 v42232/1520634/30256\
    14 v42131/5126043/4126503 v42267/1523406/5023416 v43075/2630514/3502641 v43102/2630514/350264\
    1 v41916/4015362/1264035 v46386/2650413/3506421 v42232/5124360/6124305 v46490/6253140/6413520 \
    v42267/5126043/4126503 v46503/2651304/5304621 v43102/6234150/6412350 v46878/2650413/3506421;v4\
    1140/0412635/0235164 v41918/0521634/0325614 v42099/1520634/3025614 v42234/1520634/3025614 v421\
    19/1523406/5023416 v42248/1632405/5032461 v43071/2630514/3502641 v43098/2630514/3502641 v41922\
    /4015362/1264035 v46376/2651304/5304621 v42251/6134250/6142350 v46481/6253140/6413520 v42271/6\
    135042/4162530 v46476/2651304/5304621 v43113/6235140/6412530 v46869/2651403/5306421"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Tail : ∀ j : Fin 3, Row013From000Claim (indexAfter (n := 16) 13 j) := by
  decide +kernel

theorem Row013From000Check : ∀ j : Fin 16, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 16) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block059.Rows008From000



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v41136 v41920 v42096 v42269 v42096 v42269 v43070 v43127 v41915 v46381 v42231 v46\
    485 v42231 v46485 v43097 v46874;v41140 v41922 v42119 v42271 v42099 v42251 v43071 v43113 v4191\
    8 v46376 v42248 v46476 v42234 v46481 v43098 v46869"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;v41136/4016253/1246053 v41920/0412635/0235164 v42096/5124360/6124305 v42269/1520\
    634/3025614 v42096/5126043/4126503 v42269/1523406/5023416 v43070/6234051/4612350 v43127/263041\
    5/3502461 v41915/4016253/1246053 v46381/6254031/4615320 v42231/5124360/6124305 v46485/6253140/\
    6413520 v42231/5126043/4126503 v46485/6254031/4615320 v43097/6234051/4612350 v46874/6253041/46\
    13520;v41140/4016253/1246053 v41922/0413526/0253146 v42119/5124360/6124305 v42271/1630524/3052\
    641 v42099/5126043/4126503 v42251/1632405/5032461 v43071/6235041/4612530 v43113/2631504/530264\
    1 v41918/5026143/1426503 v46376/6253140/6413520 v42248/6134250/6142350 v46476/6253140/6413520 \
    v42234/5126043/4126503 v46481/2651304/5304621 v43098/6235041/4612530 v46869/6254130/6415320"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Tail : ∀ j : Fin 2, Row014From000Claim (indexAfter (n := 16) 14 j) := by
  decide +kernel

theorem Row014From000Check : ∀ j : Fin 16, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 16) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v41142 v41921 v42121 v42249 v42121 v42249 v43079 v43107 v41921 v46375 v42249 v4\
    6475 v42249 v46475 v43107 v46868"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × ReplayPermutation))
    := replayRowPerms%
    ";;;;;;;;;;;;;;;v41142/0413526/0253146 v41921/0631524/0352641 v42121/5124360/6124305 v42249/163\
    0524/3052641 v42121/5126043/4126503 v42249/1632405/5032461 v43079/2630415/3502461 v43107/26304\
    15/3502461 v41921/6035142/1462530 v46375/2651304/5304621 v42249/6134250/6142350 v46475/6253140\
    /6413520 v42249/6135042/4162530 v46475/2651304/5304621 v43107/6234051/4612350 v46868/2650314/3\
    504621"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 16) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 16) : Prop :=
    treeProgramGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Tail : ∀ j : Fin 1, Row015From000Claim (indexAfter (n := 16) 15 j) := by
  decide +kernel

theorem Row015From000Check : ∀ j : Fin 16, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 16) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeProgramGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block059.Rows008From000
end
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block059 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block059



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block059.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block059.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row015From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block059.Rows008From000.Row015From000OK j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block059.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block059.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block059.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block059.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block059
end
end
