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
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block102

/-! Expose the selected range of weighted rows from a verified gluing block. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource102Rows000Count008



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block102.termSlice
    0 8 (by decide)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-2753236296321 -51 18014533803049480;3775\
    6808120077 -52 18014533800952384;22390520109341 -52 18014465156972616;23140807725275 -52 18014\
    465154875464;24723177994353 -50 18014465152778753;19271542798827 -51 18014465150681608;-275323\
    6296321 -51 18014465083572800;6874419751867 -50 18014465083572744;500934422291 -48 18014465083\
    572737;37756808120077 -52 18014465081475648;14381539111831 -49 18014463009488968;1085323923890\
    77 -51 18014463005295105;5929748446169 -49 18014463003197960;22390520109341 -52 18014430862246\
    408;66139447665575 -51 18014430860149249;23140807725275 -52 18014430728028736;24723177994353 -\
    50 18014430725931584;500934422291 -48 18014430725931528;39541659595557 -50 18014430725931521;6\
    874419751867 -50 18014430723834376;72279548830429 -51 18014430723834369;19271542798827 -51 180\
    14430721737280;14381539111831 -49 18014426567279168;108532392389077 -51 18014426430964288;5929\
    748446169 -49 18014426426769984;39541659595557 -50 18014413543965192;72279548830429 -51 180144\
    13543965185;66139447665575 -51 18014413541868096;-4325941203385 -49 13510813916594305;-2138179\
    5305809 -52 13510813916594242;-2451843531755 -50 13510813916594241;-247827559055 -44 135108139\
    14497104;-1169647023585 -48 13510813914497096;-55855889540039 -50 13510805326659713;-577341023\
    19097 -50 13510805326659650;-21312457182083 -50 13510805326659649;-82918620550859 -51 13510805\
    324562568;-64196906230523 -50 13510805324562512;-24442991811711 -51 13510805324562504;57666183\
    612653 -51 9007201402224658;164556698148683 -52 9007201402224651;2629763077871 -48 90072014022\
    24650;10634266296415 -52 9007201402224649"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource102Rows000Count008
end

section
namespace EN.Certificate.ReplayResidualRows.BlockSource102Rows008Count004



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block102.termSlice
    8 4 (by decide)

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "4715554490617 -50 18014533811437633;-2753\
    236296321 -51 18014533803049480;49608040447303 -52 18014533803049473;4715554490617 -50 1801446\
    5156973120;22390520109341 -52 18014465156972616;23140807725275 -52 18014465154875464;496080404\
    47303 -52 18014465152778816;-2753236296321 -51 18014465083572800;6874419751867 -50 18014465083\
    572744;500934422291 -48 18014465083572737;22390520109341 -52 18014430862246408;23140807725275 \
    -52 18014430728028736;500934422291 -48 18014430725931528;6874419751867 -50 18014430723834376;-\
    4325941203385 -49 13510813916594305;-21381795305809 -52 13510813916594242;641237387703 -49 135\
    10813916594241;-527751601011 -49 13510813914497096;-953465460847 -48 13510805326659649;-156527\
    6736539 -50 13510805324562504;-947195928095 -51 9007201402224650;10078144809567 -52 9007201402\
    224649"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  exact RankedCollect.replayCollect_eq_of_rankedRows _ _ (by checked_rfl) (by checked_rfl)

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.BlockSource102Rows008Count004
end
