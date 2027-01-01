/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.RunCollect
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge
public import LeanPool.ErdosNesetril.Certificate.ReplayLoss.Objective

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.LossSource



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayLoss.allTerms

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-4 1 27035890031263744;-4 1 2703588788378\
    0096;-24 1 27034378001448960;-10 1 27034375853965312;-24 1 27034373706481664;-10 1 27034371558\
    998016;-16 1 27034360821579776;-16 1 27034356253982720;-10 1 27034214524256256;-16 1 270256506\
    23709184;-24 1 27025646328741888;-4 1 27025644181258240;-16 1 27025642033774592;-24 1 27025637\
    468274688;-4 1 27025635247390720;-10 1 27025437743906816;-24 1 27025422722007040;-8 1 27025354\
    002530304;-24 1 27023234427781120;-4 1 27023225839943680;-8 1 27023101281697792;-4 1 270221263\
    28315904;-8 1 22518443083300865;-1 1 22518443083300864;-4 1 22518395637338112;-16 1 2251839563\
    7334024;-4 1 22518395637334017;-3 1 22518395637334016;-8 1 22518122902716928;-8 1 225181229027\
    16417;-2 1 22518122902716416;2 1 18014533811437577;2 1 18014533811437570;1 1 18014533811437569;\
    1 1 18014533811437568;4 1 18014465156972672;8 1 18014465156972609;2 1 18014465156972608;4 1 1\
    8014465156972546;2 1 18014465156972545;4 1 18014465156972544;4 1 18014463009488961;4 1 1801446\
    3009488898;2 1 18014463009488897;2 1 18014463009488896;2 1 18014430862246912;4 1 1801443086224\
    6401;1 1 18014430862246400;4 1 18014430862245960;4 1 18014430862245904;2 1 18014430862245896;\
    2 1 18014430862245890;1 1 18014430862245889;4 1 18014430862245888;4 1 18014426567278720;8 1 18\
    014426567278664;2 1 18014426567278656;4 1 18014426567278594;2 1 18014426567278593;4 1 18014426\
    567278592;-5 -1 9007201402224640"

theorem rowsMatch : RunCollect.replayCollect (fun p q => replayPatternDescending q p) source =
    rows := by
  checked_eq

theorem checked : ReplayCoefficientsEq source rows :=
  RunCollect.replayCoefficientsEq_collect _ source rows rowsMatch

theorem keysMatch : ReplaySameKeys source rows :=
  RunCollect.replaySameKeys_collect _ source rows rowsMatch

end EN.Certificate.ReplayResidualRows.LossSource
end
