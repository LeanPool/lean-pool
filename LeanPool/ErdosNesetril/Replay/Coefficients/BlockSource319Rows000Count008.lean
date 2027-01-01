/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.RunCollect
import LeanPool.ErdosNesetril.Replay.RankedCollect
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block319

/-! Expose the selected range of weighted rows from a verified gluing block. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource319Rows000Count008



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block319.termSlice
    0 8 (by decide)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-310879823489 -47 18014465156972616;96146\
    36592053 -51 18014465154875464;-6620192352801 -51 18014465152778753;20579348065927 -52 1801446\
    5150681608;587729050099 -52 18014465083572744;2498104994125 -52 18014465083572737;519334547671\
    5 -50 18014463009488968;49994390881071 -51 18014463005295105;45658967634841 -51 18014463003197\
    960;-310879823489 -47 18014430862246408;19703305700179 -49 18014430860149249;9614636592053 -5\
    1 18014430728028736;-6620192352801 -51 18014430725931584;2498104994125 -52 18014430725931528;1\
    4196929213461 -51 18014430725931521;587729050099 -52 18014430723834376;51981928079783 -52 1801\
    4430723834369;20579348065927 -52 18014430721737280;5193345476715 -50 18014426567279168;4999439\
    0881071 -51 18014426430964288;45658967634841 -51 18014426426769984;14196929213461 -51 18014413\
    543965192;51981928079783 -52 18014413543965185;19703305700179 -49 18014413541868096;-146664351\
    89949 -52 13510813916594305;-1686963738475 -50 13510813916594242;499950362007 -50 135108139165\
    94241;-24016831798115 -52 13510813914497104;-15819508689 -44 13510813914497096;-2364587355582\
    5 -51 13510805326659713;-19880919058249 -51 13510805326659650;-26390555993341 -51 135108053266\
    59649;-38860241712277 -50 13510805324562568;-49503119263493 -50 13510805324562512;-58893430633\
    803 -52 13510805324562504;37055407704853 -51 9007201402224658;46128416341497 -51 9007201402224\
    651;1915088521025 -50 9007201402224650;19217786301555 -52 9007201402224649"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource319Rows000Count008
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource319Rows008Count005



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block319.termSlice
    8 5 (by decide)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7925769663969 -50 18014533811437633;6347\
    018692409 -50 18014533803049480;1976895634421 -47 18014533803049473;13335912510375 -51 1801453\
    3800952384;-7925769663969 -50 18014465156973120;-310879823489 -47 18014465156972616;9614636592\
    053 -51 18014465154875464;1976895634421 -47 18014465152778816;-6620192352801 -51 1801446515277\
    8753;20579348065927 -52 18014465150681608;6347018692409 -50 18014465083572800;587729050099 -5\
    2 18014465083572744;2498104994125 -52 18014465083572737;13335912510375 -51 18014465081475648;-\
    310879823489 -47 18014430862246408;9614636592053 -51 18014430728028736;-6620192352801 -51 1801\
    4430725931584;2498104994125 -52 18014430725931528;587729050099 -52 18014430723834376;205793480\
    65927 -52 18014430721737280;-14666435189949 -52 13510813916594305;-1686963738475 -50 135108139\
    16594242;2085995393249 -51 13510813916594241;-24016831798115 -52 13510813914497104;75106195193\
    49 -51 13510813914497096;324019842371 -49 13510805326659649;2182528346193 -52 1351080532456250\
    4;-2743005177913 -51 9007201402224650;956839260269 -52 9007201402224649"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource319Rows008Count005
end
