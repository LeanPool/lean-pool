/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedDegree.FirstHalf

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedWindow
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0008
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0012
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0016
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0020
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0024
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0028
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0032
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0036
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0040
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0044
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0048
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0052
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0056
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0060
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0064
public import LeanPool.ErdosNesetril.Replay.Batches.Support.B0068
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposedAtoms

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section
section
section
end
end

/- EN.Certificate.ReplayResidualRows.AssemblyComposedDegree -/
section
section
namespace EN.Certificate.ReplayResidualRows.AssemblyComposedDegree


universe u


theorem page000_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page000.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource00000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00240.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page000,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource00000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00240.source]


theorem page001_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 17 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page001.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 17 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource00256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00496.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page001,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource00256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00496.source]


theorem page002_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page002.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource00512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00752.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page002,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource00512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00752.source]


theorem page003_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 49 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page003.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 49 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource00768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource00992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01008.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page003,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource00768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource00992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01008.source]


theorem page004_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page004.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01264.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page004,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource01024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01264.source]


theorem page005_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 81 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page005.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 81 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01520.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page005,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource01280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01520.source]


theorem page006_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page006.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01776.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page006,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource01536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01776.source]


theorem page007_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 113 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page007.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 113 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource01792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource01984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02032.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page007,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource01792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource01984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02032.source]


theorem page008_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page008.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02288.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page008,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource02048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02288.source]


theorem page009_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 145 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page009.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 145 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02544.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page009,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource02304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02544.source]


theorem page010_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page010.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02800.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page010,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource02560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02800.source]


theorem page011_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 177 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page011.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 177 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource02816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource02992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03056.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page011,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource02816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource02992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03056.source]


theorem page012_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page012.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03312.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page012,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource03072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03312.source]


theorem page013_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 209 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page013.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 209 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03568.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page013,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource03328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03568.source]


theorem page014_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page014.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03824.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page014,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource03584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03824.source]


theorem page015_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 241 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page015.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 241 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource03840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource03984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04080.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page015,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource03840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource03984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04080.source]


theorem page016_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page016.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04336.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page016,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource04096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04336.source]


theorem page017_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 273 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page017.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 273 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04592.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page017,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource04352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04592.source]


theorem page018_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page018.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04848.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page018,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource04608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04848.source]


theorem page019_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 305 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page019.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 305 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource04864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource04992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05104.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page019,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource04864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource04992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05104.source]


theorem page020_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page020.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05360.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page020,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource05120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05360.source]


theorem page021_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 337 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page021.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 337 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05616.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page021,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource05376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05616.source]


theorem page022_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page022.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05872.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page022,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource05632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05872.source]


theorem page023_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 369 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page023.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 369 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource05888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource05984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06128.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page023,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource05888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource05984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06128.source]


theorem page024_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page024.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06384.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page024,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource06144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06384.source]


theorem page025_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 401 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page025.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 401 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06640.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page025,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource06400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06640.source]


theorem page026_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page026.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06896.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page026,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource06656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06896.source]


theorem page027_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 433 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page027.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 433 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource06912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource06992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07152.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page027,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource06912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource06992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07152.source]


theorem page028_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page028.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07408.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page028,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource07168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07408.source]


theorem page029_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 465 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page029.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 465 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07664.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page029,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource07424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07664.source]


theorem page030_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page030.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07920.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page030,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource07680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07920.source]


theorem page031_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 497 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page031.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 497 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource07936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource07984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08176.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page031,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource07936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource07984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08176.source]


theorem page032_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page032.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08432.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page032,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource08192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08432.source]


theorem page033_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 529 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page033.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 529 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08688.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page033,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource08448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08688.source]


theorem page034_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page034.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08944.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page034,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource08704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08944.source]


theorem page035_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 561 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page035.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 561 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource08960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource08992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09200.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page035,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource08960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource08992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09200.source]


theorem page036_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page036.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09456.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page036,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource09216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09456.source]


theorem page037_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 593 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page037.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 593 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09712.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page037,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource09472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09712.source]


theorem page038_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page038.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource09968.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page038,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource09728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource09968.source]


theorem page039_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 625 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page039.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 625 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource09984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10224.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page039,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource09984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10224.source]


theorem page040_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page040.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource10240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10480.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page040,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource10240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10480.source]


theorem page041_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 657 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page041.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 657 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource10496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10736.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page041,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource10496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10736.source]


theorem page042_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page042.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource10752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource10992.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page042,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource10752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource10992.source]


theorem page043_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 689 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page043.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 689 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11248.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page043,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource11008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11248.source]


theorem page044_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page044.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11504.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page044,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource11264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11504.source]


theorem page045_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 721 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page045.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 721 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11760.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page045,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource11520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11760.source]


theorem page046_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page046.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource11776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource11984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12016.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page046,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource11776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource11984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12016.source]


theorem page047_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 753 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page047.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 753 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12272.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page047,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource12032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12272.source]


theorem page048_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page048.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12528.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page048,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource12288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12528.source]


theorem page049_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 785 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page049.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 785 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12784.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page049,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource12544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12784.source]


theorem page050_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page050.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource12800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource12992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13040.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page050,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource12800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource12992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13040.source]


theorem page051_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 817 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page051.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 817 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13296.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page051,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource13056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13296.source]


theorem page052_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page052.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13552.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page052,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource13312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13552.source]


theorem page053_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 849 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page053.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 849 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13808.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page053,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource13568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13808.source]


theorem page054_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page054.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource13824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource13984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14064.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page054,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource13824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource13984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14064.source]


theorem page055_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 881 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page055.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 881 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14320.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page055,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource14080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14320.source]


theorem page056_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page056.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14368.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14576.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page056,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource14336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14368.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14576.source]


theorem page057_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 913 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page057.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 913 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14624.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14832.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page057,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource14592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14624.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14832.source]


theorem page058_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page058.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource14848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14880.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource14992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15088.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page058,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource14848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14880.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource14992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15088.source]


theorem page059_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 945 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page059.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 945 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15136.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15344.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page059,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource15104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15136.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15344.source]


theorem page060_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page060.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15392.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15600.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page060,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource15360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15392.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15600.source]


theorem page061_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 977 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page061.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 977 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15648.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15856.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page061,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource15616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15648.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15856.source]


theorem page062_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page062.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource15872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15904.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource15984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16112.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page062,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource15872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15904.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource15984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16112.source]


theorem page063_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1009 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page063.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1009 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16160.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16224.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16240.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16256.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16272.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16288.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16304.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16320.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16336.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16352.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16368.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page063,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource16128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16160.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16224.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16240.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16256.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16272.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16288.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16304.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16320.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16336.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16352.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16368.source]


theorem page064_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page064.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16384.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16400.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16416.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16432.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16448.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16464.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16480.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16496.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16512.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16528.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16544.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16560.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16576.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16592.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16608.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16624.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page064,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource16384.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16400.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16416.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16432.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16448.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16464.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16480.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16496.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16512.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16528.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16544.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16560.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16576.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16592.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16608.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16624.source]


theorem page065_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1041 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page065.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1041 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16640.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16656.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16672.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16688.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16704.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16720.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16736.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16752.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16768.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16784.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16800.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16816.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16832.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16848.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16864.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16880.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page065,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource16640.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16656.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16672.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16688.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16704.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16720.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16736.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16752.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16768.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16784.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16800.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16816.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16832.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16848.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16864.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16880.source]


theorem page066_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page066.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource16896.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16912.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16928.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16944.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16960.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16976.source,
      EN.Certificate.ReplayResidualRows.DegreeSource16992.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17008.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17024.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17040.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17056.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17072.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17088.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17104.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17120.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17136.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page066,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource16896.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16912.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16928.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16944.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16960.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16976.source,
    EN.Certificate.ReplayResidualRows.DegreeSource16992.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17008.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17024.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17040.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17056.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17072.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17088.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17104.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17120.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17136.source]


theorem page067_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1073 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page067.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1073 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17152.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17168.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17184.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17200.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17216.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17232.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17248.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17264.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17280.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17296.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17312.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17328.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17344.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17360.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17376.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17392.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page067,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource17152.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17168.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17184.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17200.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17216.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17232.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17248.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17264.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17280.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17296.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17312.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17328.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17344.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17360.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17376.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17392.source]


theorem page068_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page068.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17408.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17424.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17440.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17456.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17472.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17488.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17504.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17520.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17536.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17552.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17568.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17584.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17600.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17616.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17632.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17648.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page068,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource17408.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17424.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17440.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17456.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17472.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17488.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17504.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17520.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17536.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17552.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17568.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17584.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17600.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17616.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17632.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17648.source]


theorem page069_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1105 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page069.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1105 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17664.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17680.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17696.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17712.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17728.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17744.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17760.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17776.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17792.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17808.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17824.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17840.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17856.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17872.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17888.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17904.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page069,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource17664.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17680.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17696.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17712.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17728.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17744.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17760.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17776.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17792.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17808.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17824.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17840.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17856.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17872.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17888.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17904.source]


theorem page070_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 16 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page070.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 16 = [
      EN.Certificate.ReplayResidualRows.DegreeSource17920.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17936.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17952.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17968.source,
      EN.Certificate.ReplayResidualRows.DegreeSource17984.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18000.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18016.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18032.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18048.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18064.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18080.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18096.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18112.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18128.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18144.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18160.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page070,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource17920.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17936.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17952.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17968.source,
    EN.Certificate.ReplayResidualRows.DegreeSource17984.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18000.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18016.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18032.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18048.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18064.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18080.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18096.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18112.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18128.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18144.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18160.source]


theorem page071_source : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1137 4 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page071.flatMap (fun (q, rows)
    => scaleReplayTerms q rows) := by
  have hEntries : EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.windowEntries
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1137 4 = [
      EN.Certificate.ReplayResidualRows.DegreeSource18176.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18192.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18208.source,
      EN.Certificate.ReplayResidualRows.DegreeSource18224.source] := rfl
  unfold EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
  rw [hEntries] <;> simp only [EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.page071,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_append, EN.Certificate.ReplayResidualRows.DegreeSource18176.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18192.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18208.source,
    EN.Certificate.ReplayResidualRows.DegreeSource18224.source]

theorem group00Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 17 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 16 16, page000_source,
      page001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part000,
      List.flatMap_append]

theorem group00Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part001.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 49 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 16 16, page002_source,
      page003_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part001,
      List.flatMap_append]

theorem group00Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part002.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 81 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 16 16, page004_source,
      page005_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part002,
      List.flatMap_append]

theorem group00Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part003.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 113 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 16 16, page006_source,
      page007_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part003,
      List.flatMap_append]

theorem group00Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part004.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 145 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 16 16, page008_source,
      page009_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part004,
      List.flatMap_append]

theorem group00Part005_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part005.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 177 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 16 16, page010_source,
      page011_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part005,
      List.flatMap_append]

theorem group00Part006_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part006.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 209 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 16 16, page012_source,
      page013_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part006,
      List.flatMap_append]

theorem group00Part007_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part007.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 241 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 16 16, page014_source,
      page015_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part007,
      List.flatMap_append]

theorem group00Part008_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part008.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 273 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 16 16, page016_source,
      page017_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part008,
      List.flatMap_append]

theorem group00Part009_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part009.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 305 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 16 16, page018_source,
      page019_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part009,
      List.flatMap_append]

theorem group00Part010_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part010.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 337 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 16 16, page020_source,
      page021_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part010,
      List.flatMap_append]

theorem group00Part011_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part011.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 369 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 16 16, page022_source,
      page023_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part011,
      List.flatMap_append]

theorem group00Part012_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part012.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 401 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 16 16, page024_source,
      page025_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part012,
      List.flatMap_append]

theorem group00Part013_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part013.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 433 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 16 16, page026_source,
      page027_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part013,
      List.flatMap_append]

theorem group00Part014_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part014.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 465 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 16 16, page028_source,
      page029_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part014,
      List.flatMap_append]

theorem group00Part015_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part015.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 497 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 16 16, page030_source,
      page031_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part015,
      List.flatMap_append]

theorem group00Part016_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part016.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 529 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 16 16, page032_source,
      page033_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part016,
      List.flatMap_append]

theorem group00Part017_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part017.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 561 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 16 16, page034_source,
      page035_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part017,
      List.flatMap_append]

theorem group00Part018_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part018.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 593 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 16 16, page036_source,
      page037_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part018,
      List.flatMap_append]

theorem group00Part019_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part019.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 625 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 16 16, page038_source,
      page039_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part019,
      List.flatMap_append]

theorem group00Part020_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part020.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 657 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 16 16, page040_source,
      page041_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part020,
      List.flatMap_append]

theorem group00Part021_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part021.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 689 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 16 16, page042_source,
      page043_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part021,
      List.flatMap_append]

theorem group00Part022_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part022.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 721 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 16 16, page044_source,
      page045_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part022,
      List.flatMap_append]

theorem group00Part023_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part023.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 753 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 16 16, page046_source,
      page047_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part023,
      List.flatMap_append]

theorem group00Part024_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part024.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 785 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 16 16, page048_source,
      page049_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part024,
      List.flatMap_append]

theorem group00Part025_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part025.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 817 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 16 16, page050_source,
      page051_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part025,
      List.flatMap_append]

theorem group00Part026_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part026.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 849 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 16 16, page052_source,
      page053_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part026,
      List.flatMap_append]

theorem group00Part027_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part027.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 881 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 16 16, page054_source,
      page055_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part027,
      List.flatMap_append]

theorem group00Part028_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part028.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 913 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 16 16, page056_source,
      page057_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part028,
      List.flatMap_append]

theorem group00Part029_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part029.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 945 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 16 16, page058_source,
      page059_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part029,
      List.flatMap_append]

theorem group00Part030_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part030.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 977 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 16 16, page060_source,
      page061_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part030,
      List.flatMap_append]

theorem group00Part031_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part031.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1009 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 16 16, page062_source,
      page063_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part031,
      List.flatMap_append]

theorem group00Part032_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part032.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1041 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 16 16, page064_source,
      page065_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part032,
      List.flatMap_append]

theorem group00Part033_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part033.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1073 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 16 16, page066_source,
      page067_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part033,
      List.flatMap_append]

theorem group00Part034_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part034.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 32 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1105 16 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 16 16, page068_source,
      page069_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part034,
      List.flatMap_append]

theorem group00Part035_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 20 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part035.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 20 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 16 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1137 4 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 16 4, page070_source,
      page071_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group00Part035,
      List.flatMap_append]

theorem group01Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 33 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 32 32,
      group00Part000_source, group00Part001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part000,
      List.flatMap_append]

theorem group01Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part001.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 97 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 32 32,
      group00Part002_source, group00Part003_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part001,
      List.flatMap_append]

theorem group01Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part002.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 161 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 32 32,
      group00Part004_source, group00Part005_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part002,
      List.flatMap_append]

theorem group01Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part003.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 225 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 32 32,
      group00Part006_source, group00Part007_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part003,
      List.flatMap_append]

theorem group01Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part004.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 289 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 32 32,
      group00Part008_source, group00Part009_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part004,
      List.flatMap_append]

theorem group01Part005_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part005.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 353 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 32 32,
      group00Part010_source, group00Part011_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part005,
      List.flatMap_append]

theorem group01Part006_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part006.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 417 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 32 32,
      group00Part012_source, group00Part013_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part006,
      List.flatMap_append]

theorem group01Part007_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part007.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 481 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 32 32,
      group00Part014_source, group00Part015_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part007,
      List.flatMap_append]

theorem group01Part008_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part008.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 545 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 32 32,
      group00Part016_source, group00Part017_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part008,
      List.flatMap_append]

theorem group01Part009_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part009.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 609 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 32 32,
      group00Part018_source, group00Part019_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part009,
      List.flatMap_append]

theorem group01Part010_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part010.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 673 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 32 32,
      group00Part020_source, group00Part021_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part010,
      List.flatMap_append]

theorem group01Part011_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part011.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 737 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 32 32,
      group00Part022_source, group00Part023_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part011,
      List.flatMap_append]

theorem group01Part012_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part012.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 801 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 32 32,
      group00Part024_source, group00Part025_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part012,
      List.flatMap_append]

theorem group01Part013_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part013.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 865 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 32 32,
      group00Part026_source, group00Part027_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part013,
      List.flatMap_append]

theorem group01Part014_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part014.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 929 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 32 32,
      group00Part028_source, group00Part029_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part014,
      List.flatMap_append]

theorem group01Part015_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part015.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 993 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 32 32,
      group00Part030_source, group00Part031_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part015,
      List.flatMap_append]

theorem group01Part016_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part016.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 64 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1057 32 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 32 32,
      group00Part032_source, group00Part033_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part016,
      List.flatMap_append]

theorem group01Part017_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 52 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part017.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 52 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 32 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1121 20 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 32 20,
      group00Part034_source, group00Part035_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group01Part017,
      List.flatMap_append]

theorem group02Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 65 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 64 64,
      group01Part000_source, group01Part001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part000,
      List.flatMap_append]

theorem group02Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part001.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 193 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 64 64,
      group01Part002_source, group01Part003_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part001,
      List.flatMap_append]

theorem group02Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part002.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 321 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 64 64,
      group01Part004_source, group01Part005_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part002,
      List.flatMap_append]

theorem group02Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part003.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 449 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 64 64,
      group01Part006_source, group01Part007_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part003,
      List.flatMap_append]

theorem group02Part004_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part004.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 577 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 64 64,
      group01Part008_source, group01Part009_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part004,
      List.flatMap_append]

theorem group02Part005_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part005.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 705 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 64 64,
      group01Part010_source, group01Part011_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part005,
      List.flatMap_append]

theorem group02Part006_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part006.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 833 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 64 64,
      group01Part012_source, group01Part013_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part006,
      List.flatMap_append]

theorem group02Part007_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part007.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 128 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 961 64 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 64 64,
      group01Part014_source, group01Part015_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part007,
      List.flatMap_append]

theorem group02Part008_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 116 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part008.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 116 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 64 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1089 52 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 64 52,
      group01Part016_source, group01Part017_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group02Part008,
      List.flatMap_append]

theorem group03Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 128 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 129 128 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 128 128,
      group02Part000_source, group02Part001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part000,
      List.flatMap_append]

theorem group03Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part001.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 128 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 385 128 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 128 128,
      group02Part002_source, group02Part003_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part001,
      List.flatMap_append]

theorem group03Part002_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part002.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 128 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 641 128 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 128 128,
      group02Part004_source, group02Part005_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part002,
      List.flatMap_append]

theorem group03Part003_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part003.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 256 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 128 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 897 128 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 128 128,
      group02Part006_source, group02Part007_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group03Part003,
      List.flatMap_append]

theorem group04Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 512 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group04Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 512 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 256 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 257 256 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 256 256,
      group03Part000_source, group03Part001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group04Part000,
      List.flatMap_append]

theorem group04Part001_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 512 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group04Part001.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 512 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 256 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 769 256 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 256 256,
      group03Part002_source, group03Part003_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group04Part001,
      List.flatMap_append]

theorem group05Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1024 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group05Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1024 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 512 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 513 512 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 512 512,
      group04Part000_source, group04Part001_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group05Part000,
      List.flatMap_append]

theorem group06Part000_source :
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1140 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group06Part000.flatMap (fun (q,
    rows) => scaleReplayTerms q rows) := by
  rw [show EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1140 =
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1024 ++
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow
    EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1025 116 from
    EN.Certificate.ReplayResidualRows.AssemblyComposedWindow.sourceWindow_append
      EN.Certificate.ReplayResidualRows.AssemblyComposedAtoms.atom 1 1024 116,
      group05Part000_source, group02Part008_source,
      EN.Certificate.ReplayResidualRows.AssemblyComposedDegreeCore.group06Part000,
      List.flatMap_append]

end EN.Certificate.ReplayResidualRows.AssemblyComposedDegree
end
end
